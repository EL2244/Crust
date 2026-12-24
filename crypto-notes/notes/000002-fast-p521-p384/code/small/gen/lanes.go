package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"math/bits"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A program is straight code on four elements at a time, which wait in slots of the frame. A step multiplies, adds up
// the factors of later steps, or has a writer of its own. Each is written as a graph on the ranges of its own operands,
// and steps with the same instructions share a text.
type program struct {
	*laneField
	sums, products []*laneStep
	slotsAt        int            // in the frame
	asks           map[int]string // each product asks for four lines of code at R10: new places, by the product with which they begin
	// Fences keep the core's clock up (chapter 11).
	fence   int  // one behind every so many steps
	paced   bool // these are for PACED alone
	runs    int  // one behind every so many products, if R11 is not zero
	unpaced bool // none within products either: the program is too short to lower the clock
}

// A laneField has what differs from curve to curve, and the texts of all programs.
type laneField struct {
	*ifmaField
	group    *big.Int         // the order
	product  func(k int) span // a limb of a product
	steps    [11]int64        // the stairs for such limbs
	write    func(g *graph, kind string, in []element, raised bool) element
	masks    maskSet // K1 is secret in steps with writers of their own, and a set of lanes in others
	ownMasks maskSet // from K3 on, in steps with writers
	routines []func(*file)
	wideFrom int // where the constants of the routines begin
	wide     bool
	shapes   []string
	texts    []string
}

var ownMask = secret(0)

var lanes521 = &laneField{ifmaField: ifma521, group: elliptic.P521().Params().N, product: product521, steps: steps521(product521), masks: maskSet{ownMask},
	write: func(g *graph, kind string, in []element, raised bool) (c element) {
		o := offsets{lift: all(1024), seeds: true}
		if s := steps521(product521); raised {
			o.raise = [4][11]int64{s, s, s, s}
		}
		switch kind {
		case "mul", "mulless":
			c = times521(g, in[0], in[1], o)
		case "mul2":
			c = times521(g, slices.Concat(in[0], in[2]), slices.Concat(in[1], in[3]), o)
		default:
			c = square521(g, in[0], o)
		}
		for k := range c {
			if kind == "sqrless" {
				c[k] = g.sub(c[k], in[1][k])
			} else if kind == "mulless" {
				c[k] = g.sub(g.add(c[k], c[k]), in[2][k])
			}
		}
		return carry521(g, c, o)
	}}

func product521(k int) span { return span{0, 1<<width521(k) + 1<<15} }

var lanes384 = &laneField{ifmaField: ifma384, group: elliptic.P384().Params().N, product: func(int) span { return span{0, 35 << 43} }, masks: maskSet{ownMask, byteMask},
	ownMasks: maskSet{secret(1), secret(2), secret(3), secret(4), secret(5)},
	write: func(g *graph, kind string, in []element, _ bool) element {
		o := offsets{widest: map[string]int64{"mul": 8<<48 - 1, "lessmul": 8<<48 - 1, "mul2": 8<<48 - 1, "sqr": 4<<48 - 1, "sqrless": 4<<48 - 1}[kind]}
		switch kind {
		case "mul":
			return times384(g, in[0], in[1], o)
		case "mul2":
			return times384(g, slices.Concat(in[0], in[2]), slices.Concat(in[1], in[3]), o)
		case "lessmul":
			o.less = &in[2]
			return times384(g, in[0], in[1], o)
		case "sqrless":
			o.less = &in[1]
		}
		return times384(g, in[0], in[0], o)
	}}

// wide521 has eight lanes, for Zen 5, where the handler loads the code ahead.
var wide521 = &laneField{ifmaField: ifma521, group: lanes521.group, product: product521, steps: lanes521.steps, masks: lanes521.masks,
	write: lanes521.write, wide: true}

func (p *laneField) lanes() int     { return 4 << oneIf(p.wide) }
func (p *laneField) vector() int    { return 8 * p.lanes() } // in bytes
func (p *laneField) slotBytes() int { return p.vector() * p.limbs() }

// A waiting is four elements in a slot, or at a place of the frame, with the ranges of their limbs. A product is raised by
// the stairs if it first serves as a second factor; until then it is open.
type waiting struct {
	by           *laneStep
	limbs        []span
	raised, open bool
	stairs       bool // made to be a second factor
	place        int  // in bytes; run chooses it if it is nothing
	readBy       int
	after        *waiting // whose place it takes
	stays        bool     // keeps its slot for those
}

// A sum adds small multiples of such elements. Their lanes may be taken in another order, and count in some lanes only.
type sum []multiple4
type multiple4 struct {
	*waiting
	times int64
	lanes [4]int64
	mask  int
}

var inOrder, otherHalf = [4]int64{0, 1, 2, 3}, [4]int64{4, 5, 6, 7} // of eight lanes, each half moves alike

func (a sum) and(b sum) sum  { return slices.Concat(a, b) }
func (a sum) less(b sum) sum { return a.and(b.by(-1)) }
func (a sum) changed(f func(t *multiple4)) sum {
	a = slices.Clone(a)
	for i := range a {
		f(&a[i])
	}
	return a
}
func (a sum) by(n int64) sum    { return a.changed(func(t *multiple4) { t.times *= n }) }
func (a sum) only(mask int) sum { return a.changed(func(t *multiple4) { t.mask &= mask }) }
func (a sum) from(lanes ...int64) sum {
	return a.changed(func(t *multiple4) {
		require(t.lanes == inOrder && t.mask == allLanes, "lanes are moved once, and first")
		t.lanes = [4]int64(lanes)
	})
}
func (a sum) lane(l int64) sum { return a.from(l, l, l, l) }

// unity is a term without an element.
func unity() sum { return sum{{nil, 1, inOrder, allLanes}} }

func (a sum) bare() bool {
	return len(a) == 1 && a[0].times == 1 && a[0].lanes == inOrder && a[0].mask == allLanes
}

// A laneStep makes a product (sqr in[0]², sqrless in[0]² − in[1], mul in[0]·in[1], lessmul in[0]·in[1] − in[2], mulless
// 2·in[0]·in[1] − in[2], mul2 in[0]·in[1] + in[2]·in[3]); or the sums, in the forms named; or what own writes, once point
// has set further registers.
type laneStep struct {
	*laneField
	kind    string
	in, out []*waiting
	sums    []sum
	forms   []int
	point   func(f *file)
	own     func(f *file, g *graph)
	spreads bool // reads single words, so that its text is for these places alone (x86.go)
	part    int  // and leaves, of a look-up
	leaves  []int
	local   map[*waiting]element // what own has in registers
	made    element              // the product, while it is written
	after   []*waiting           // read by own at their places
	more    maskSet              // set by own
}

// A sum is made to be a first factor, a second one, or carried.
const firstFactor, secondFactor, carriedSum = 0, 1, 2

// gives adds a result. given is an element that no step makes.
func (s *laneStep) gives(r func(k int) span) sum {
	x := s.given(nothing, r)
	x[0].by, s.out = s, append(s.out, x[0].waiting)
	return x
}
func (p *laneField) given(place int, r func(k int) span) sum {
	x := &waiting{place: place}
	for k := range p.limbs() {
		x.limbs = append(x.limbs, r(k))
	}
	return sum{{x, 1, inOrder, allLanes}}
}

// raise puts the stairs on an open product.
func (p *laneField) raise(x *waiting) {
	if x.open {
		for k, z := range zero521(p.steps) {
			x.limbs[k] = plus(x.limbs[k], span{z, z})
		}
		x.raised = true
	}
}

// hold makes a sum, once. Two sums of the same elements share a step.
func (m *program) hold(a sum, form int) *waiting {
	var in []*waiting
	for _, t := range a {
		t.open = false
		if !slices.Contains(in, t.waiting) {
			in = append(in, t.waiting)
		}
	}
	var s *laneStep
	for _, t := range m.sums {
		for i := range t.sums {
			if slices.Equal(t.sums[i], a) && (t.forms[i] == form || m.stairs == nil && t.forms[i]+form == 1) {
				return t.out[i]
			}
		}
		if len(t.sums) == 1 && len(t.in) == len(in) && !slices.ContainsFunc(in, func(x *waiting) bool { return !slices.Contains(t.in, x) }) {
			s = t
		}
	}
	if s == nil {
		s = &laneStep{laneField: m.laneField, kind: "sums", in: in}
		m.sums = append(m.sums, s)
	}
	s.sums, s.forms = append(s.sums, a), append(s.forms, form)
	e := s.added(newGraph(), len(s.sums)-1)
	return s.gives(func(k int) span { return widest(e[k].ranges) })[0].waiting
}

// both makes two sums in one step.
func (m *program) both(a, b sum) (sum, sum) {
	s := &laneStep{laneField: m.laneField, kind: "sums", sums: []sum{a, b}, forms: []int{firstFactor, secondFactor}}
	for _, t := range a.and(b) {
		if t.waiting != nil && !slices.Contains(s.in, t.waiting) {
			t.open, s.in = false, append(s.in, t.waiting)
		}
	}
	held := func(i int) sum {
		e := s.added(newGraph(), i)
		return s.gives(func(k int) span { return widest(e[k].ranges) })
	}
	return held(0), held(1)
}

func widest(r ranges) span {
	return span{min(r[0].lo, r[1].lo, r[2].lo, r[3].lo), max(r[0].hi, r[1].hi, r[2].hi, r[3].hi)}
}

// multiply takes a factor as it is if it can, and else makes a sum. A second factor needs the stairs on P-521, which an
// open product gets for nothing; so two factors change places if that saves a sum. A first factor is without them.
func (m *program) multiply(kind string, in ...sum) sum {
	s := &laneStep{laneField: m.laneField, kind: kind, in: make([]*waiting, len(in))}
	second := func(i int) bool { return i%2 == 1 && kind[0] == 'm' }
	serves := func(a sum, i int) bool {
		if second(i) && m.stairs != nil {
			return a.bare() && (a[0].raised || a[0].open || a[0].stairs)
		}
		return a.bare() && !((a[0].raised || a[0].stairs) && i%2 == 0)
	}
	for i := 0; second(i+1) && i+1 < len(in); i += 2 {
		if oneIf(serves(in[i+1], i))+oneIf(serves(in[i], i+1)) > oneIf(serves(in[i], i))+oneIf(serves(in[i+1], i+1)) {
			in[i], in[i+1] = in[i+1], in[i]
		}
	}
	for _, made := range []bool{false, true} { // raises come before sums, which take them off
		for i, a := range in {
			if s.in[i] != nil {
				continue
			} else if made {
				s.in[i] = m.hold(a, oneIf(second(i)))
			} else if serves(a, i) {
				if s.in[i] = a[0].waiting; second(i) {
					m.raise(s.in[i])
				}
				s.in[i].open = false
			}
		}
	}
	result := s.gives(m.product)
	m.products = append(m.products, s)
	s.graph(newGraph()) // checks the ranges
	result[0].open = m.stairs != nil
	return result
}

func (m *program) mul(a, b sum) sum { return m.multiply("mul", a, b) }
func (m *program) sqr(a sum) sum    { return m.multiply("sqr", a) }

// beside makes a sum of a product and its operands in the step of the product, which P-384 can.
func (m *program) beside(product, a sum) sum {
	s := product[0].by
	require(slices.Contains(m.products, s) && s.sums == nil, "a product takes one sum")
	if m.stairs != nil || slices.ContainsFunc(a, func(t multiple4) bool { return t.waiting == nil || t.by != s && !slices.Contains(s.in, t.waiting) }) {
		return a
	}
	s.sums, s.forms = []sum{a}, []int{firstFactor}
	t := newGraph()
	s.made = s.each(func(k int) *value { return t.arrives(nothing, product[0].ranges(k)) })
	e := s.added(t, 0)
	return s.gives(func(k int) span { return widest(e[k].ranges) })
}

// The registers that point to the operands and to the results of a step.
var laneOperands, laneResults = []GPPhysical{RSI, RDX, RCX, R8, R9, R11}, []GPPhysical{RDI, RBX, R9, R11}

func (x *waiting) ranges(k int) ranges { return same(x.limbs[k].lo, x.limbs[k].hi) }
func (x *waiting) address() Mem        { return byteAt(x.place, RSP) }

func (s *laneStep) operand(g *graph, i int) element {
	return s.each(func(k int) *value { return g.load(byteAt(s.vector()*k, laneOperands[i]), s.in[i].ranges(k)) })
}

// limbOf is a limb of an operand, or of the product that the step has just made.
func (s *laneStep) limbOf(g *graph, x *waiting, k int) *value {
	if x.by == s {
		return s.made[k]
	} else if s.local[x] != nil {
		return s.local[x][k]
	}
	return s.operand(g, slices.Index(s.in, x))[k]
}

// added is sum i. A form of zero takes the raises off, and puts on what keeps it, or the differences of its limbs in a
// second factor, from being negative.
func (s *laneStep) added(g *graph, i int) element {
	e := s.each(s.adds(g, i))
	if s.forms[i] == carriedSum {
		return s.carrySum(g, e)
	}
	return e
}

func (s *laneStep) adds(g *graph, i int) func(k int) *value {
	n := s.limbs()
	a := slices.DeleteFunc(slices.Clone(s.sums[i]), func(t multiple4) bool { return t.waiting == nil })
	bare, start := make([]ranges, n), [11][4]int64{}
	for _, t := range a {
		for k := range bare {
			raise := zero521(s.steps)[k] * int64(oneIf(t.raised))
			x, y := t.times*(t.limbs[k].lo-raise), t.times*(t.limbs[k].hi-raise)
			for l := range 4 {
				if has(t.mask, l) {
					bare[k][l], start[k][l] = plus(bare[k][l], span{min(x, y), max(x, y)}), start[k][l]-t.times*raise
				}
			}
		}
	}
	for l := range 4 {
		room := int64(oneIf(s.forms[i] == carriedSum && s.stairs == nil)) << 40 // see sum in ifma.go
		zero := s.bias(func(k int) int64 { return room - bare[k][l].lo })
		if s.forms[i] == secondFactor && s.stairs != nil {
			zero = s.stairs(func(k int) span { return widest(bare[k]) }) // alike, since a slot has one range
		}
		for k := range bare {
			start[k][l] += zero[k]
		}
		for _, t := range s.sums[i] {
			if t.waiting == nil && has(t.mask, l) {
				start[s.limb[0]][l] += t.times
			}
		}
	}
	return func(k int) (limb *value) {
		if slices.ContainsFunc(s.sums[i], func(t multiple4) bool { return t.mask != allLanes }) {
			return s.byLanes(g, a, k, start[k])
		}
		if start[k] != all(0) || a[0].times < 0 {
			limb = g.constant(start[k])
		}
		for _, t := range a {
			x := s.limbOf(g, t.waiting, k)
			if t.lanes == otherHalf {
				require(x.ranges == x.upper, "the halves differ")
				x = g.op("VSHUFI64X2", 0x4e, allLanes, nil, x, x, func(a, _ span) span { return a })
			} else if t.lanes != inOrder {
				x = g.pick(x, t.lanes)
			}
			for range max(t.times, -t.times) {
				if limb == nil {
					limb = x
				} else if t.times > 0 {
					limb = g.add(limb, x)
				} else {
					limb = g.sub(limb, x)
				}
			}
		}
		return limb
	}
}

// byLanes is limb k of a sum that differs from lane to lane. Lanes with the same terms are added up together, on single
// words spread over all lanes, and the last addition writes to these lanes alone. Lanes that only take over the same lane
// of an element are read as a vector, and the constant start begins the others.
func (s *laneStep) byLanes(g *graph, a sum, k int, start [4]int64) (limb *value) {
	type group struct {
		terms sum
		mask  int
		whole bool
	}
	var groups []group
	for l := range int64(4) {
		var terms sum
		for _, t := range a {
			if has(t.mask, int(l)) {
				terms = append(terms, multiple4{t.waiting, t.times, all(t.lanes[l]), allLanes})
			}
		}
		whole := len(terms) == 1 && terms[0].times == 1 && terms[0].lanes[0] == l && start[l] == 0
		i := slices.IndexFunc(groups, func(x group) bool { return slices.Equal(x.terms, terms) })
		if i < 0 && whole {
			i = slices.IndexFunc(groups, func(x group) bool { return x.whole && x.terms[0].waiting == terms[0].waiting })
		}
		if i < 0 {
			i, groups = len(groups), append(groups, group{terms, 0, whole})
		}
		groups[i].mask, groups[i].whole = groups[i].mask|1<<l, groups[i].whole && whole
	}
	slices.SortStableFunc(groups, func(x, y group) int { return len(x.terms) - len(y.terms) })
	word := func(t multiple4, over int64) (v *value) {
		s.spreads = true
		x := g.spread(byteAt(s.vector()*k+8*int(t.lanes[0]), laneOperands[slices.Index(s.in, t.waiting)]), t.limbs[k])
		switch n := max(t.times, -t.times) / over; n {
		case 1:
			return x
		case 4:
			return g.shl(x, 2)
		default:
			require(n <= 3, "a multiple")
			if v = g.add(x, x); n == 3 {
				v = g.add(v, x)
			}
			return v
		}
	}
	for _, x := range groups {
		bias := start[bits.TrailingZeros(uint(x.mask))]
		var list []*value // to be added, and from first on subtracted
		if x.terms == nil {
			list = append(list, g.constant(start))
		} else if x.whole {
			list = append(list, s.operand(g, slices.Index(s.in, x.terms[0].waiting))[k])
		} else if t := x.terms; len(t) == 1 && t[0].times == 3 && bias == 0 {
			list = append(list, word(t[0], 3), word(multiple4{t[0].waiting, 2, t[0].lanes, allLanes}, 1))
		} else if bias == 0 && !slices.ContainsFunc(t, func(t multiple4) bool { return t.times%2 != 0 || t.times < 0 }) { // twice the half
			half := word(t[0], 2)
			for _, u := range t[1:] {
				half = g.add(half, word(u, 2))
			}
			list = append(list, half, half)
		} else {
			for _, u := range t {
				if u.times > 0 {
					list = append(list, word(u, 1))
				}
			}
			if bias != 0 {
				list = append(list, g.constant(all(bias)))
			}
		}
		first := len(list)
		for _, u := range x.terms {
			if u.times < 0 {
				list = append(list, word(u, 1))
			}
		}
		v := list[0]
		for i := 1; i < len(list); i++ {
			switch last := limb != nil && i == len(list)-1; {
			case last && i < first:
				v = g.addIn(x.mask, limb, v, list[i])
			case last:
				v = g.subIn(x.mask, limb, v, list[i])
			case i < first:
				v = g.add(v, list[i])
			default:
				v = g.sub(v, list[i])
			}
		}
		if limb != nil && len(list) == 1 {
			v = g.blend(x.mask, limb, v)
		}
		limb = v
	}
	return limb
}

// graph puts a step of sums or products into g.
func (s *laneStep) graph(g *graph) {
	var results, in []element
	if s.kind == "sums" && !slices.Contains(s.forms, carriedSum) { // limb by limb, so that nothing waits
		var limb []func(int) *value
		for i := range s.sums {
			limb = append(limb, s.adds(g, i))
		}
		for _, k := range s.order {
			for i := range s.sums {
				v := limb[i](k)
				within(element{v}, func(int) ranges { return s.out[i].ranges(k) })
				g.store(v, byteAt(s.vector()*k, laneResults[i]))
			}
		}
		return
	}
	if s.kind != "sums" {
		for i := range s.in {
			in = append(in, s.operand(g, i))
		}
		s.made = s.write(g, s.kind, in, s.out[0].raised)
		within(s.made, s.out[0].ranges)
		results = []element{s.made}
	}
	for i := range s.sums {
		results = append(results, s.added(g, i))
	}
	for i, e := range results {
		within(e, s.out[i].ranges)
		for _, k := range s.order {
			g.store(e[k], byteAt(s.vector()*k, laneResults[i]))
		}
	}
}

func (s *laneStep) multiplies() bool { return s.own == nil && s.kind != "sums" }

// text returns the label of the text for a step, and points AX to its seeds.
func (s *laneStep) text(like *file) string {
	f, g, masks := x86File(), newGraph(), slices.Concat(s.masks, s.ownMasks[:len(s.ownMasks)*oneIf(s.own != nil)], s.more)
	f.forIFMA, f.unit, g.halved = like.forIFMA, s.label(len(s.texts)), s.wide && s.kind == "sums"
	if s.own != nil {
		s.own(f, g)
	} else {
		s.graph(g)
	}
	shape, table := fmt.Sprint(f.String(), g.shape()), []uint64{}
	for _, x := range s.in {
		if s.spreads {
			shape += fmt.Sprint(" at ", x.place)
		}
	}
	for _, x := range g.seeds {
		require(!s.wide || x == all(x[0]), "the lanes differ")
		table = append(table, uint64(x[0]), uint64(x[1]), uint64(x[2]), uint64(x[3]))
	}
	seeds := nothing
	if g.seeds != nil {
		like.LEAQ(wideWords(table), RAX)
		seeds = wideWords(table).Disp
	}
	i := slices.Index(s.shapes, shape)
	if i >= 0 {
		notePiece(s, s.label(i), seeds)
		return s.label(i)
	}
	notePiece(s, f.unit, seeds)
	if s.multiplies() && s.wide {
		f.timed(s.name+"lanes8"+s.kind, []int{}, func() { g.emit(f, &masks) })
	} else if s.multiplies() {
		for line := range 4 {
			f.PREFETCHT1(byteAt(64*line, R10))
		}
		f.ADDQ(I32(256), R10)
		f.timed(s.name+"lanes"+s.kind+strings.Repeat("alone", oneIf(s.kind == "sqrless" && s.stairs == nil && len(s.out) == 1)), []int{}, func() { g.emit(f, &masks) })
		pause(f, 0)
	} else {
		for _, v := range g.values { // lanes in which terms count
			if s.own != nil || g.halved || v.mask == 0 || v.mask == allLanes || slices.Contains(masks, v.mask) {
				continue
			} else if masks[0] == ownMask {
				masks[0] = v.mask
			} else {
				masks = append(masks, v.mask)
			}
			require(g.seeds == nil, "a mask takes the place of the seeds")
			loadMask(f, slices.Index(masks, v.mask), v.mask)
		}
		g.emit(f, &masks)
	}
	s.shapes, s.texts = append(s.shapes, shape), append(s.texts, f.String())
	return f.unit
}

func (p *laneField) label(i int) string {
	return fmt.Sprint(p.name, []string{"lanes", "wide"}[oneIf(p.wide)], i)
}

// writeTexts stands behind all programs of the field.
func (p *laneField) writeTexts(f *file) {
	for i, text := range p.texts {
		f.begin(p.label(i), "A step of gen/lanes.go.")
		f.line("%s", strings.TrimSuffix(text, "\n"))
		f.RET()
	}
	f.line("L%s:", p.label(len(p.texts)))
}

// order lists the steps so that few values wait, and a product seldom reads the one before it: a step is written when a
// result needs it, but one that is ready and near may go first.
func (m *program) order(results ...*waiting) (list []*laneStep) {
	var needed []*laneStep
	var visit func(s *laneStep)
	visit = func(s *laneStep) {
		if !slices.Contains(needed, s) {
			for _, x := range slices.Concat(s.after, s.in) {
				if x.by != nil {
					visit(x.by)
				}
			}
			needed = append(needed, s)
		}
	}
	for _, s := range m.products {
		if m.wide { // in the order of the source, which needs fewer slots
			visit(s)
		}
	}
	for _, r := range results {
		visit(r.by)
	}
	for len(needed) > 0 {
		free := func(s *laneStep) bool {
			return !slices.ContainsFunc(slices.Concat(s.after, s.in), func(x *waiting) bool { return x.by == list[len(list)-1] || slices.Contains(needed, x.by) })
		}
		i := 0
		if len(list) > 0 {
			i = max(0, slices.IndexFunc(needed[:min(len(needed), nearSteps)], free))
		}
		list = append(list, needed[i])
		needed = slices.Delete(needed, i, i+1)
	}
	return list
}

const nearSteps = 12

// paths lists the steps again. A step takes its time, and its results are ready a while later. Of those that can begin
// first, the one with the longest way to the end goes.
func paths(steps []*laneStep) (list []*laneStep) {
	const wait = 4
	cost := func(s *laneStep) int {
		return map[string]int{"sums": 1, "mul2": 6}[s.kind] + 4*oneIf(s.kind != "sums" && s.kind != "mul2")
	}
	way, ready, now := map[*laneStep]int{}, map[*laneStep]int{}, 0
	for _, s := range slices.Backward(steps) {
		way[s] += cost(s) + wait
		for _, x := range s.in {
			way[x.by] = max(way[x.by], way[s])
		}
	}
	for steps = slices.Clone(steps); len(steps) > 0; {
		best, from := nothing, never
		for i, s := range steps {
			at := now
			for _, x := range s.in {
				if slices.Contains(steps, x.by) {
					at = never
				}
				at = max(at, ready[x.by])
			}
			if at < from || at == from && at < never && way[s] > way[steps[best]] {
				best, from = i, at
			}
		}
		s := steps[best]
		now = from + cost(s)
		ready[s] = now + wait*oneIf(s.kind != "sums")
		list, steps = append(list, s), slices.Delete(steps, best, best+1)
	}
	return list
}

// The calls ask for their own code, so many bytes ahead.
const callsAhead = 512

var asked int // numbers their labels

// run writes the calls, and returns the size of the frame. A slot is free from the step behind the last that reads it.
// Each step has to find at a place the element that it wants.
func (m *program) run(f *file, steps []*laneStep) (frame int) {
	for i, s := range steps {
		for _, x := range slices.Concat(s.in, s.after) {
			x.readBy = max(x.readBy, i)
		}
	}
	var until []int
	products, holds := 0, map[int]*waiting{}
	for i, s := range steps {
		for _, x := range slices.Concat(s.in, s.after) {
			require(holds[x.place] == x || holds[x.place] == nil && !slices.Contains(steps, x.by), "an element is overwritten too early")
		}
		for j, x := range s.out {
			if x.after != nil {
				require(x.after.readBy < i, "a place is taken too early")
				x.place = x.after.place
			} else if x.place == nothing {
				slot := slices.IndexFunc(until, func(last int) bool { return last < i })
				if slot < 0 {
					slot, until = len(until), append(until, 0)
				}
				until[slot], x.place = []int{max(x.readBy, i), never}[oneIf(x.stays)], m.slotsAt+m.slotBytes()*slot
			}
			holds[x.place] = x
			f.LEAQ(x.address(), laneResults[j])
		}
		if s.multiplies() {
			if m.asks[products] != "" {
				f.LEAQ(codeAt(unitAt(m.asks[products])), R10)
			}
			products++
		}
		for j, x := range s.in {
			f.LEAQ(x.address(), laneOperands[j])
		}
		if s.point != nil {
			s.point(f)
		}
		if i%2 == 1 && !m.wide {
			asked++
			f.line("Lcalls%d:\n\tprefetcht1 Lcalls%[1]d+%d(%%rip)", asked, callsAhead)
		}
		f.CALL(unitAt(s.text(f)))
		if s.multiplies() && m.runs > 0 && products%m.runs == 0 {
			f.TESTL(R11L, R11L)
			f.JEQ(f.to(fmt.Sprint("free", i)))
			f.LFENCE()
			f.label(fmt.Sprint("free", i))
		}
		if m.fence > 0 && i%m.fence == m.fence-1 {
			if m.paced {
				f.KORTESTB(K0, K0)
				f.JEQ(f.to(fmt.Sprint("step", i)))
			}
			f.LFENCE()
			if m.paced {
				f.label(fmt.Sprint("step", i))
			}
		}
	}
	return m.slotsAt + m.slotBytes()*len(until)
}

var laneSaved = []GPPhysical{RBX, RBP, R12, R13, R14}

// enter begins a routine of c/routines.h, by the System V convention. R12 keeps the place of the result, R14 leads spills
// behind the frame, and BP has the bit for fences.
func (p *program) enter(f *file, symbol string, frame int, doc ...string) {
	frame += -frame & (p.vector() - 1)
	all := frame + spillRoom
	rows := slices.Concat(routines("X86", 384), routines("X86", 521))
	row := slices.IndexFunc(rows, func(r routine) bool { return r.symbol == symbol })
	require(row >= 0 && rows[row].stack >= all+p.vector()+8*len(laneSaved)+24, fmt.Sprint("c/routines.h has too little stack for ", all))
	f.begin(symbol, doc...)
	for i, r := range laneSaved {
		f.PUSHQ(r)
		f.line("\t.cfi_def_cfa_offset %d\n\t.cfi_rel_offset %s, 0", 16+8*i, register(r))
	}
	f.MOVQ(RDI, R12)
	f.MOVQ(RSP, R13)
	f.line("\t.cfi_def_cfa_register %%r13")
	f.SUBQ(imm32(all), RSP)
	f.ANDQ(I32(-p.vector()), RSP)
	f.LEAQ(byteAt(frame-scratchAt, RSP), R14)
	if p.unpaced {
		clear32(f, RBP)
	} else {
		f.KMOVW(K0, EBP)
		f.ANDL(imm8(layout("PACED")), EBP)
	}
	for k, mask := range p.masks[1:] {
		loadMask(f, 1+k, mask)
	}
}

func (p *laneField) leave(f *file) {
	f.MOVQ(R13, RSP)
	f.line("\t.cfi_def_cfa_register %%rsp")
	for i, r := range laneSaved {
		f.VMOVQ(at(len(laneSaved)-1-i, RSP), X0) // no pops (gnu.go)
		f.VMOVQ(X0, r)
		f.line("\t.cfi_restore %s", register(r))
	}
	f.ADDQ(imm8(8*len(laneSaved)), RSP)
	f.line("\t.cfi_def_cfa_offset 8")
	f.RET()
}

// laneRoutines writes the routines behind the shared units, whose places they so leave alone.
func laneRoutines(f *file) {
	f.forIFMA = true
	for _, p := range []*laneField{lanes384, wide521, lanes521} {
		f.line("#if !defined(FASTP_NO_IFMA) && !defined(FASTP_NO_ASM%s)", p.name[4:])
		p.wideFrom = 8 * len(wideConstants)
		lanes, spillRoom = p.lanes(), 50*p.vector()
		for _, write := range p.routines {
			write(f)
		}
		if p.writeTexts(f); p.wide {
			f.line("text fastp_text_end521")
		}
		f.line("#endif")
	}
	f.forIFMA = false
	writePieces()
}
