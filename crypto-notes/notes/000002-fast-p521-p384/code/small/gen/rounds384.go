package main

import (
	"cmp"
	"fmt"
	"math"
	"slices"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// A plan is a straight list of steps on four elements at a time: sums, products and carries (doubles.go). Formulas are
// written on sums; mul puts in the carries that the ranges ask for.
type fpPlan struct {
	steps []*fpStep
	fixed map[Mem]*fpHeld
}

// A held is four elements in memory, with a bound for the limbs of each.
type fpHeld struct {
	most   [4]float64
	at     Mem
	single bool // one element, at the address of its first limb
	last   int  // the step that reads it last
	read   bool
	spent  bool // written over after it was read
}

// A sum is a combination of held elements, and a quad one for each lane; nil leaves a lane to chance.
type fpSum []fpPart
type fpPart struct {
	*fpHeld
	lane  int
	times float64
}
type fpQuad = sideBySide[fpSum]

func (a fpSum) and(list ...fpSum) fpSum {
	z := slices.Clone(a)
	for _, p := range slices.Concat(list...) {
		if i := slices.IndexFunc(z, func(q fpPart) bool { return q.fpHeld == p.fpHeld && q.lane == p.lane }); i >= 0 {
			z[i].times += p.times
		} else {
			z = append(z, p)
		}
	}
	return z
}
func (a fpSum) by(c int) fpSum {
	z := slices.Clone(a)
	for i := range z {
		z[i].times *= float64(c)
	}
	return z
}
func (a fpSum) less(list ...fpSum) fpSum { return a.and(fpSum(slices.Concat(list...)).by(-1)) }

func (h *fpHeld) lanes() (q fpQuad) {
	for l := range q {
		q[l] = fpSum{{h, l, 1}}
	}
	return q
}

// at is the held at a fixed address, whose range stands in fpUnits; alone is a single one.
func (m *fpPlan) at(at Mem) *fpHeld {
	if m.fixed == nil {
		m.fixed = map[Mem]*fpHeld{}
	}
	if m.fixed[at] == nil {
		u := cmp.Or(fpUnits[at], 1) * fpUnit
		m.fixed[at] = &fpHeld{most: [4]float64{u, u, u, u}, at: at}
	}
	return m.fixed[at]
}
func (m *fpPlan) alone(at Mem) fpSum {
	m.at(at).single = true
	return fpSum{{m.at(at), 0, 1}}
}

// A term is one vector of a sum: lane l is times[l] times lane from[l] of a held.
type fpTerm struct {
	*fpHeld
	from  [4]int
	times [4]float64
}

func (t fpTerm) straight() bool     { return !t.single && t.from == [4]int{0, 1, 2, 3} }
func (t fpTerm) spread() bool       { return t.from == [4]int{t.from[0], t.from[0], t.from[0], t.from[0]} }
func (t fpTerm) all(c float64) bool { return t.times == [4]float64{c, c, c, c} }

// The ways to make a term of a held: as it lies, one lane spread over all, or its lanes in another order.
const asItLies, oneLane, anyOrder = 0, 1, 2

// part finds a part of s in lane l that a term can take, if it is made in this way from the held of first.
func (s fpSum) part(way, l int, first fpPart) int {
	return slices.IndexFunc(s, func(p fpPart) bool {
		return p.fpHeld == first.fpHeld && (way == anyOrder || way == oneLane && p.lane == first.lane || way == asItLies && p.lane == l && !p.single)
	})
}

// vectorsOf splits a quad into vectors. Each takes the way that serves most lanes; another order costs as much as two.
func vectorsOf(q fpQuad) (list []fpTerm) {
	left := q
	for {
		l := slices.IndexFunc(left[:], func(s fpSum) bool { return len(s) > 0 })
		if l < 0 {
			break
		}
		first, gain := left[l][0], []int{anyOrder: -2}
		for way := range gain {
			for l, s := range left {
				gain[way] += oneIf(s.part(way, l, first) >= 0)
			}
		}
		way, t := slices.Index(gain, slices.Max(gain)), fpTerm{fpHeld: first.fpHeld}
		var last fpPart
		for l, s := range left {
			if i := s.part(way, l, first); i >= 0 {
				last, left[l] = s[i], slices.Delete(slices.Clone(s), i, i+1)
				t.from[l], t.times[l] = last.lane, last.times
			} else {
				t.from[l] = nothing
			}
		}
		// Lanes without a part read what the form reads anyway, times 0. If only lanes left to chance are such, and the others
		// have one factor, all get it, which may save the product.
		same := true
		for l := range q {
			same = same && (t.times[l] == last.times || q[l] == nil)
		}
		for l := range q {
			if t.from[l] == nothing {
				t.from[l] = map[bool]int{true: l, false: last.lane}[way == asItLies]
			}
			if same {
				t.times[l] = last.times
			}
		}
		list = append(list, t)
	}
	// The first term is loaded, and the others are added to it.
	slices.SortStableFunc(list, func(a, b fpTerm) int { return oneIf(a.all(-1) || a.straight()) - oneIf(b.all(-1) || b.straight()) })
	return list
}

type fpStep struct {
	kind  string // sum, mul or carry
	terms []fpTerm
	in    []*fpHeld
	out   *fpHeld
}

func (m *fpPlan) step(kind string, terms []fpTerm, to *fpHeld, in ...*fpHeld) *fpHeld {
	out := &fpHeld{most: [4]float64{fpUnit, fpUnit, fpUnit, fpUnit}}
	for _, t := range terms {
		in = append(in, t.fpHeld)
	}
	for l := range out.most {
		if kind == "sum" {
			out.most[l] = 0
		}
		for _, t := range terms {
			require(t.times[l] == math.Trunc(t.times[l]), "a factor that is no integer")
			out.most[l] += math.Abs(t.times[l]) * t.most[t.from[l]]
		}
		require(out.most[l] < 1<<53, "a sum that doubles do not hold")
		require(to == nil || out.most[l] <= to.most[l] && !slices.Contains(in, to), "a result that does not fit its place")
	}
	for _, h := range in {
		require(!h.spent, "read after it was overwritten")
		h.read = true
	}
	if to != nil {
		out, to.spent = to, to.read
	}
	m.steps = append(m.steps, &fpStep{kind, terms, in, out})
	return out
}

func spent(h *fpHeld) bool { return h.spent }

// hold puts a quad into memory, unless it is there.
func (m *fpPlan) hold(q fpQuad) *fpHeld {
	terms := vectorsOf(q)
	if len(terms) == 1 && terms[0].straight() && terms[0].all(1) {
		return terms[0].fpHeld
	}
	for _, s := range m.steps {
		if s.kind == "sum" && s.out.at.Base == nil && slices.Equal(s.terms, terms) && !slices.ContainsFunc(s.in, spent) {
			return s.out
		}
	}
	return m.step("sum", terms, nil)
}

// carry brings limbs down to one unit, at to if that is given. put stores a quad as it is.
func (m *fpPlan) carry(q fpQuad, to *fpHeld) *fpHeld {
	h := m.hold(q)
	for _, s := range m.steps {
		if s.kind == "carry" && s.in[0] == h && to == nil && !h.spent && !s.out.spent {
			return s.out
		}
	}
	return m.step("carry", nil, to, h)
}
func (m *fpPlan) put(q fpQuad, to *fpHeld) { m.step("sum", vectorsOf(q), to) }

func (m *fpPlan) mul(a, b fpQuad) fpQuad { return m.mulTo(a, b, nil) }
func (m *fpPlan) sqr(a fpQuad) fpQuad    { return m.mul(a, a) }
func (m *fpPlan) mulTo(a, b fpQuad, to *fpHeld) fpQuad {
	x, among := m.hold(a), b
	for l := range b { // a factor whose sums are all among those of the other is taken from there
		if i := slices.IndexFunc(a[:], func(s fpSum) bool { return slices.Equal(s, b[l]) }); i >= 0 && b[l] != nil {
			among[l] = x.lanes()[map[bool]int{true: l, false: i}[slices.Equal(a[l], b[l])]]
		} else if b[l] != nil {
			among = b
			break
		}
	}
	y := m.hold(among)
	for l := range 4 {
		for max(x.most[l], y.most[l]) > fpFactor || x.most[l]*y.most[l] > fpRoom {
			if x.most[l] < y.most[l] {
				x, y = y, x
			}
			same := x == y
			if x = m.carry(x.lanes(), nil); same {
				y = x
			}
		}
	}
	for l := range 4 { // a carry for one lane can raise the bound of another
		require(max(x.most[l], y.most[l]) <= fpFactor && x.most[l]*y.most[l] <= fpRoom, "a factor out of range")
	}
	return m.step("mul", nil, to, x, y).lanes()
}

// lines reads formulas (quads.go). places has the words in front that name where a line is stored.
func (m *fpPlan) lines(places map[string]*fpHeld) fourLanes[fpSum] {
	at := func(word string) *fpHeld {
		require(word == "" || places[word] != nil, "no such place: "+word)
		return places[word]
	}
	return fourLanes[fpSum]{
		mul: func(a, b fpQuad, _ bool, word string) fpQuad { return m.mulTo(a, b, at(word)) },
		store: func(a fpQuad, carried bool, word string) fpQuad {
			if carried {
				return m.carry(a, at(word)).lanes()
			} else if word == "held" {
				return m.hold(a).lanes()
			}
			m.put(a, at(word))
			return at(word).lanes()
		}}
}

type fpPlaced = map[string]*fpHeld
type fpElements = map[string]fpSum
type fpQuads = map[string]fpQuad

// names gives the lanes names, from lane 0 on.
func (h *fpHeld) names(v fpElements, names ...string) {
	for l, name := range names {
		v[name] = h.lanes()[l]
	}
}

// fpRooms is the number of places for what a plan holds for a while. They lie behind the spills at BX.
const fpRooms, fpBytes = 30, 256

func fpPlace(i int) Mem {
	require(i < fpPlaces, "a place outside the frame")
	return byteAt(fpSpills-128+fpBytes*i, RBX)
}

// emit writes the steps. Sums are loops over the limbs, or straight in the plans that run most.
func (m *fpPlan) emit(f *file, straight bool) {
	for i, s := range m.steps {
		for _, h := range s.in {
			h.last = i
		}
	}
	fpLoops++
	defer f.label(fmt.Sprint("end", fpLoops))
	f.label(fmt.Sprint("plan", fpLoops))
	var room [fpRooms]*fpHeld
	for i, s := range m.steps {
		if s.out.at.Base == nil {
			k := slices.IndexFunc(room[:], func(h *fpHeld) bool { return h == nil || h.last < i })
			require(k >= 0, "no room")
			require(s.out.last > i, "a result that nothing reads")
			room[k], s.out.at = s.out, fpPlace(k)
		}
		if s.kind == "sum" {
			s.sum(f, straight)
			continue
		}
		for k, h := range s.in {
			f.LEAQ(h.at.Offset(128), []Register{RSI, RDX}[k])
		}
		f.LEAQ(s.out.at.Offset(128), RDI)
		f.CALL(unitAt("open384" + s.kind))
	}
}

var fpLoops int

// sum adds the terms up in Y0, with their factors from Y2 on.
func (s *fpStep) sum(f *file, straight bool) {
	var factors [][4]float64
	for k, t := range s.terms {
		if !t.all(1) && (k == 0 || !t.all(-1)) && !slices.Contains(factors, t.times) {
			var bits [4]uint64
			for l, c := range t.times {
				bits[l] = math.Float64bits(c)
			}
			f.VMOVUPD(fpConstant(bits), y(2+len(factors)))
			factors = append(factors, t.times)
		}
	}
	limb := func(at func(Mem) Mem) {
		for k, t := range s.terms {
			from, r := Op(at(t.at)), y(min(k, 1))
			if !t.straight() && t.spread() {
				f.VBROADCASTSD(at(t.at).Offset(8*t.from[0]), r)
				from = r
			} else if t.from[0]|t.from[1] < 2 && t.from[2]&t.from[3] > 1 && !t.straight() {
				f.VPERMILPD(U8(t.from[0]|t.from[1]<<1|t.from[2]&1<<2|t.from[3]&1<<3), from, r)
				from = r
			} else if !t.straight() {
				f.VPERMPD(U8(t.from[0]|t.from[1]<<2|t.from[2]<<4|t.from[3]<<6), from, r)
				from = r
			}
			switch factor := y(2 + max(0, slices.Index(factors, t.times))); {
			case k == 0 && t.all(1) && t.straight():
				f.VMOVUPD(from, Y0)
			case k == 0 && t.all(1):
			case k == 0:
				f.VMULPD(from, factor, Y0)
			case t.all(1):
				f.VADDPD(from, Y0, Y0)
			case t.all(-1):
				f.VSUBPD(from, Y0, Y0)
			default:
				f.VFMADD231PD(from, factor, Y0)
			}
		}
		f.VMOVUPD(Y0, at(s.out.at))
	}
	if straight {
		for i := range 8 {
			limb(func(m Mem) Mem { return m.Offset(32 * i) })
		}
		return
	}
	fpLoops++
	f.MOVQ(I32(-fpBytes), RAX)
	f.label(fmt.Sprint("limb", fpLoops))
	limb(func(m Mem) Mem { return m.Offset(fpBytes).Idx(RAX, 1) })
	f.ADDQ(imm8(32), RAX)
	f.JNE(f.to(fmt.Sprint("limb", fpLoops)))
}
