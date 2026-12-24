package main

import (
	"fmt"
	"math/big"
	"math/bits"
	"slices"
	"strings"

	"github.com/mmcloughlin/avo/ir"
	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

// Lines (formula.go, lines.go) on elements of mulx521.go. A line has at most one product, and becomes jobs: the factors of an
// element, the halves of the product (three small products each), the gathering of the first half, and the end, which
// gathers the second half, adds the other terms and a multiple of p, carries and stores. With := it neither adds p nor
// carries. Jobs of other lines fill the time in which a result is on its way. They call the leaves below, which
// stay in the core's cache of decoded instructions.

const elementBytes, factorBytes, columnBytes = 96, 32 * len(karatsuba), 64 * len(karatsuba)

// Leaves have pointers that lie ahead, for short offsets.
const factorsAhead, columnsAhead = 96, 64

func factorAtX(base Register, k, i int) Mem { return byteAt(32*k+8*i-factorsAhead, base) }
func columnAt(base Register, k, i int) Mem  { return byteAt(64*(k%3)+8*i-columnsAhead, base) }

// A small521x writes small product k as columns521 does, but doubles factors by rorx, which leaves the ports of mulx
// alone. It notes the terms for checkTerms521, which also bounds the doubled factors.
type small521x struct {
	*file
	k     int
	in    map[Op]factor521
	terms []term521
}

// at is the address of a factor behind R14, load reads one at the place R15 of the frame to DX. In leaves these loads
// move from call to call, against the third rule of x86.go, so choose_set (c/curve.c) keeps the routine off those cores.
func (s *small521x) at(x factor521) Mem {
	s.in[factorAtX(R14, x.k, x.i)] = x
	return factorAtX(R14, x.k, x.i)
}
func (s *small521x) load(x factor521) {
	s.MOVQ(factorAtX(RSP, x.k, x.i).Idx(R15, 1), RDX)
	s.in[RDX] = x
}
func (s *small521x) twice(from Op, to Register) {
	if from == to {
		s.ADDQ(to, to)
	} else {
		s.RORXQ(imm8(63), from, to)
	}
	x := s.in[from]
	x.times *= 2
	s.in[to] = x
}

// times adds DX times a factor to its column.
func (s *small521x) times(r Op) {
	x, y := s.in[RDX], s.in[r]
	column, _ := cubic(x.i, y.i)
	lo, hi := []Register{R8, R9, R10}[column], []Register{R11, R12, R13}[column]
	if slices.ContainsFunc(s.terms, func(t term521) bool { return t.column == column }) {
		s.MULXQ(r, RAX, RBX)
		s.ADDQ(RAX, lo)
		s.ADCQ(RBX, hi)
	} else {
		if s.k%3 > 0 {
			stores(s.file, s.k-1, column)
		}
		s.MULXQ(r, lo, hi)
	}
	s.terms = append(s.terms, term521{column, x, y})
}

func (s *small521x) product() {
	for i := range 3 {
		s.load(left(s.k, i))
		for j := range 3 {
			if i+j == 3 {
				s.twice(RDX, RDX) // u³ = 2
			}
			s.times(s.at(right(s.k, j)))
		}
	}
}

func (s *small521x) square() {
	x := func(i int) factor521 { return right(s.k, i) }
	s.twice(s.at(x(1)), RBP)
	s.twice(s.at(x(2)), RDX)
	for _, r := range []Op{s.at(x(2)), s.at(x(0)), RBP} {
		s.times(r)
	}
	s.load(x(0))
	s.times(RDX)
	s.times(RBP)
	s.load(x(1))
	s.times(RDX)
}

// smalls writes half a product or square.
func smalls(f *file, kind string, half int) {
	if half == 1 {
		f.LEAQ(byteAt(columnBytes/2, RDI), RDI)
	}
	for k := 3 * half; k < 3*half+3; k++ {
		s := &small521x{f, k, map[Op]factor521{}, nil}
		map[string]func(){"product": s.product, "square": s.square}[kind]()
		checkTerms521(k, s.terms)
	}
	for c := range 3 {
		stores(f, 3*half+2, c)
	}
}

// stores writes a column, when its registers are needed again.
func stores(f *file, k, column int) {
	f.MOVQ([]Register{R8, R9, R10}[column], columnAt(RDI, k, column))
	f.MOVQ([]Register{R11, R12, R13}[column], columnAt(RDI, k, 4+column))
}

// The sums that u multiplies begin with productBias·2p over u, whose thirds stay in two registers. The shifts for u are
// read from memory.
const productBias = 6

var overU = []VecPhysical{Y12, Y14, Y14}

func constantsOpen(f *file) {
	f.VMOVDQU(word(masks521x...), maskY)
	for i := range 2 {
		x, over := twoP(productBias, i), make([]uint64, 4)
		for lane := range 3 {
			over[upFrom(lane)] = x[lane] >> upShifts[lane]
			require(over[upFrom(lane)]<<upShifts[lane] == x[lane], "the bias over u")
		}
		f.VMOVDQU(wideWords(over), overU[i])
	}
}

// gatherHalf adds three small products to the sums of gathers.
func gatherHalf(f *file, half int) {
	var begun [6]bool
	for k := range 3*half + 3 {
		low, high := Op(Y13), columnAt(RSI, k, 4)
		if first := shares(k)[0]; !begun[first.sum] {
			require(first.sign > 0 && !first.high, "the start of a sum")
			low, begun[first.sum] = y(firstSum+first.sum), true
		}
		if k >= 3*half {
			f.VMOVDQU(columnAt(RSI, k, 0), low)
			f.VPSRLQ(imm8(2*movedUp), low, low)
		}
		for _, s := range shares(k) {
			sum, from := y(firstSum+s.sum), map[bool]Op{false: low, true: high}[s.high]
			require(begun[s.sum] || s.sign > 0 && s.sum >= 3, "the start of a sum")
			switch {
			case k < 3*half || sum == low:
			case !begun[s.sum]:
				f.VPADDQ(from, overU[s.sum-3], sum)
			case s.sign > 0:
				f.VPADDQ(from, sum, sum)
			default:
				f.VPSUBQ(from, sum, sum)
			}
			begun[s.sum] = true
		}
	}
	for i := range 3 * half {
		thirdUp(f, y(firstSum+3+i), word(upShifts...))
		f.VPADDQ(y(firstSum+3+i), y(firstSum+i), y(i))
	}
}

// The parts of leaves. R15 and R14 lead to factors, DI to the columns that are written, SI to those that are gathered
// in Y6 to Y11, CX to the factors that are made. Y0 to Y2 have an element.
var parts521x = map[string]func(*file){
	"product0": func(f *file) { smalls(f, "product", 0) },
	"product1": func(f *file) { smalls(f, "product", 1) },
	"square0":  func(f *file) { smalls(f, "square", 0) },
	"square1":  func(f *file) { smalls(f, "square", 1) },
	"gather0":  func(f *file) { gatherHalf(f, 0) },
	"gather1":  func(f *file) { gatherHalf(f, 1) },
	"onwards":  func(f *file) { f.LEAQ(byteAt(columnBytes/2, RSI), RSI) },
	"carry":    func(f *file) { carryInPlace(f, word(upShifts...)) },
	"factors": func(f *file) {
		for i := range 3 {
			f.VPSLLQ(imm8(movedUp), y(i), y(3+i))
		}
		factors521(f, 3, Y13, left, nil, func(x factor521) Mem { return factorAtX(RCX, x.k, x.i) })
	},
}

// leaves521x has the leaves that were called, by their parts.
var leaves521x [][]string

func leaf521x(f *file, parts ...string) {
	if !slices.ContainsFunc(leaves521x, func(x []string) bool { return slices.Equal(x, parts) }) {
		leaves521x = append(leaves521x, parts)
	}
	f.CALL(unitAt("open521" + strings.Join(parts, "")))
}

func writeLeaves521x(f *file) {
	checkConstants521x()
	for _, parts := range leaves521x {
		f.begin("open521"+strings.Join(parts, ""), "A leaf with the parts "+listed(parts)+". It may change all general registers but SP.")
		woven(f, parts...)
		f.RET()
	}
}

// woven puts the instructions on vectors between the others. The decoders take four instructions a cycle, and mulx only
// as the first.
func woven(f *file, parts ...string) {
	var text [2][]*ir.Instruction
	for _, part := range parts {
		g := x86File()
		parts521x[part](g)
		list := g.take()
		k := oneIf(list[0].Opcode[0] == 'V' || part == "onwards")
		text[k] = append(text[k], list...)
	}
	k, run := 0, 0 // instructions since the last mulx
	for n, i := range text[0] {
		if i.Opcode == "MULXQ" {
			due := n * len(text[1]) / len(text[0])
			for ; k < len(text[1]) && (run%4 != 0 && k < due+3 || k < due-3); k, run = k+1, run+1 {
				f.put(text[1][k], "")
			}
			run = 0
		}
		f.put(i, "")
		run++
	}
	for _, i := range text[1][k:] {
		f.put(i, "")
	}
}

type job struct {
	number int
	kind   string
	l      *equation
	half   int
	needs  []*job
	of     *residue // factors of this element,
	used   int      // last by this line
	at     int      // the place of factors, or with the first half that of the columns
	from   [2]*job  // the factors of a half, or the first half of a gathering or an end
	last   int
}

// nearJobs is how far jobs may go ahead of the first line that has not ended, and how long factors are kept.
const nearJobs = 10

// jobs521 lists the jobs with what each needs.
func jobs521(p *lines, whole bool) (list []*job) {
	ends, factors, readers, holder := map[*equation]*job{}, map[*residue]*job{}, map[*residue][]*job{}, map[Mem]*residue{}
	add := func(j *job) *job { j.number, list = len(list), append(list, j); return j }
	read := func(x *residue, j *job) *job {
		if readers[x] = append(readers[x], j); x.by != nil {
			j.needs = append(j.needs, ends[x.by])
		} else if holder[third(x, 0)] == nil {
			holder[third(x, 0)] = x
		}
		require(!x.pinned || holder[third(x, 0)] == x, "read after it was overwritten: "+x.name)
		return j
	}
	for name, at := range p.fixed { // factors that come with the state
		if name, found := strings.CutPrefix(name, "*"); found && p.first(name) != nil {
			factors[p.first(name)] = &job{kind: "given", at: at, used: never}
		}
	}
	for n, l := range p.list {
		factor := func(x *residue) *job {
			if j := factors[x]; j == nil || n-j.used > nearJobs {
				factors[x] = add(read(x, &job{kind: "factor", l: l, of: x}))
			}
			factors[x].used = max(n, factors[x].used)
			return factors[x]
		}
		end := &job{kind: "end", l: l}
		for i, s := range l.sum {
			if s.b == nil {
				read(s.a, end)
				continue
			}
			require(i == 0 && s.c > 0, "a product stands first, with a plus: "+l.text)
			from := [2]*job{factor(s.a), factor(s.b)}
			first := add(&job{kind: "half", l: l, from: from, needs: from[:]})
			second := add(&job{kind: "half", l: l, half: 1, from: from, needs: []*job{first}})
			end.from[0] = first
			end.needs = append(end.needs, second)
		}
		if l.to.pinned {
			end.needs = append(end.needs, slices.DeleteFunc(readers[holder[third(l.to, 0)]], func(j *job) bool { return j == end })...)
			if before := holder[third(l.to, 0)]; before != nil && before.by != nil {
				end.needs = append(end.needs, ends[before.by])
			}
			holder[third(l.to, 0)] = l.to
		}
		if first := end.from[0]; first != nil { // the sums are taken until the end, which must have all else
			needs := slices.Clone(end.needs)
			if !whole {
				needs = append(slices.DeleteFunc(needs, func(j *job) bool { return j.half == 1 }), first)
			}
			end.needs = append(end.needs, add(&job{kind: "gather", l: l, from: end.from, needs: needs}))
		}
		ends[l] = add(end)
		if at, found := p.fixed["*"+l.to.name]; found && p.now[l.to.name] == l.to {
			j := factor(l.to)
			j.at, j.used = at, never
			for _, k := range list {
				if k.kind == "half" && p.first(l.to.name) != nil && slices.Contains(k.from[:], factors[p.first(l.to.name)]) {
					j.needs = append(j.needs, k)
				}
			}
		}
	}
	return list
}

// first is the value with which a name comes, or nil.
func (p *lines) first(name string) *residue {
	for _, l := range p.list {
		for _, s := range l.sum {
			for _, x := range []*residue{s.a, s.b} {
				if x != nil && x.by == nil && x.name == name {
					return x
				}
			}
		}
	}
	return nil
}

// third is the address of a third of an element.
func third(x *residue, i int) Mem {
	return local(x.at + 32*i)
}

// inTurn takes the order of gen/orders.txt, if it has one, and checks it. Else it takes, of the jobs whose inputs have
// roughly arrived, that with the longest way to the end. With whole, halves stay together, for shorter text.
func inTurn(name string, list []*job, whole bool, line func(*job) int) (order []*job) {
	cycles := map[string]int{"factor": 8, "half": 25, "gather": 6, "end": 14}
	wait := map[string]int{"factor": 20, "half": 30, "gather": 0, "end": 0}
	way, arrives, now := map[*job]int{}, map[*job]int{}, 0
	for _, j := range slices.Backward(list) {
		way[j] += cycles[j.kind] + wait[j.kind]
		for _, k := range j.needs {
			way[k] = max(way[k], way[j])
		}
	}
	var open *job
	given, left := orders[name], slices.Clone(list)
	require(given == nil || len(given) == len(list), "the order of "+name+" is for other lines")
	for len(left) > 0 {
		ready := func(j *job) (at int, ok bool) {
			for _, k := range j.needs {
				if at = max(at, arrives[k]); slices.Contains(left, k) {
					return 0, false
				}
			}
			return max(at, now), j.kind != "gather" || open == nil
		}
		var best *job
		for _, j := range left {
			at, ok := ready(j)
			if !ok || line(j) > line(left[0])+nearJobs {
				continue
			}
			follows := len(order) > 0 && slices.Contains(j.needs, order[len(order)-1]) &&
				(j.kind == "factor" || whole && (j.half == 1 || j.kind == "end" && j.from[0] != nil))
			if first, _ := ready(cmpOr(best, j)); best == nil || follows || at < first || at == first && way[j] > way[best] {
				best = j
			}
			if follows {
				break
			}
		}
		if given != nil {
			best = list[given[len(order)]]
		}
		at, ok := ready(best)
		require(ok && slices.Contains(left, best), "the order of "+name+" is wrong")
		now = at + cycles[best.kind]
		arrives[best] = now + wait[best.kind]
		if best.kind == "gather" {
			open = best
		} else if best.kind == "end" && best.from[0] != nil {
			open = nil
		}
		order, left = append(order, best), slices.DeleteFunc(left, func(j *job) bool { return j == best })
	}
	return order
}

func cmpOr(a, b *job) *job {
	if a != nil {
		return a
	}
	return b
}

// common is the power of two that divides all coefficients.
func (l *equation) common() (shift int) {
	all := 0
	for _, s := range l.sum {
		all |= max(s.c, -s.c)
	}
	return bits.TrailingZeros(uint(all))
}

// kept is the term of a line that can begin the sum since Y0 to Y2 have it, or nothing.
func (l *equation) kept(x *residue) int {
	return slices.IndexFunc(l.sum, func(s addend) bool { return l.sum[0].b == nil && s.a == x && s.c > 0 && s.c&(s.c-1) == 0 })
}

// twoP is third i of n·2p.
func twoP(n int64, i int) []uint64 {
	x := uint64(n) * mask58
	return []uint64{x - uint64(n)*uint64(oneIf(i == 0)), x, x, 0}
}

// limits521x has the least and the greatest limb of a product, and of the values that are not carried.
type limits521x struct {
	below, above *big.Int
	least, most  map[*residue]*big.Int
}

func newLimits521x() limits521x {
	r := limits521x{new(big.Int), new(big.Int), map[*residue]*big.Int{}, map[*residue]*big.Int{}}
	productRange521x(most521x, func(below, above *big.Int) {
		r.below.Set(slices.MaxFunc([]*big.Int{below, r.below}, (*big.Int).Cmp))
		r.above.Set(slices.MaxFunc([]*big.Int{above, r.above}, (*big.Int).Cmp))
	})
	r.below.Sub(multiple(productBias, mask58-1), r.below)
	r.above.Add(multiple(productBias, mask58), r.above)
	return r
}

// uncarried is the one name whose fixed place has a product that is not carried.
const uncarried = "T"

// follow returns the n for which n·2p keeps the limbs of a line from going below zero, and refuses if they leave a word.
func (r limits521x) follow(l *equation) (bias int64) {
	require(!l.half && !l.to.loose && !l.to.inRow, "not for this field: "+l.text)
	require(!l.to.pinned || l.to.wide == (l.to.name == uncarried), "not the range of a fixed place: "+l.text)
	lo, hi := new(big.Int), new(big.Int)
	for _, s := range l.sum {
		a, b := new(big.Int), big.NewInt(most521x)
		if s.b != nil || s.a.by == nil && s.a.name == uncarried {
			a, b = r.below, r.above
		} else if s.a.wide {
			a, b = r.least[s.a], r.most[s.a]
		}
		require(s.b != nil || s.a.at != nothing || s.a.by != nil && !s.a.pinned, s.a.name+" has no place")
		c := big.NewInt(int64(s.c >> l.common()))
		if s.c < 0 {
			a, b = b, a
		}
		lo.Add(lo, new(big.Int).Mul(c, a))
		hi.Add(hi, new(big.Int).Mul(c, b))
	}
	for ; !l.to.wide && lo.Sign() < 0; bias++ {
		lo.Add(lo, big.NewInt(mask58-1))
		hi.Add(hi, big.NewInt(mask58))
	}
	r.least[l.to], r.most[l.to] = lo.Lsh(lo, uint(l.common())), hi.Lsh(hi, uint(l.common()))
	require(l.to.wide || hi.BitLen() <= 64, "too large to be carried: "+l.text)
	return bias
}

// The forms of text: calls for whole products, calls for halves, or no calls.
const short521x, called521x, inline521x = 0, 1, 2

// write521x writes the lines, with slots from byte at of the frame on, and returns their end and the jobs in order.
func write521x(f *file, name string, p *lines, at, form int) (end int, order []*job) {
	whole, inline := form == short521x, form == inline521x
	order = inTurn(name, jobs521(p, whole), whole, func(j *job) int { return slices.Index(p.list, j.l) })
	stored, last := map[*residue]bool{}, map[*residue]int{}
	var held *residue // in Y0 to Y2
	for n, j := range order {
		for _, k := range j.from {
			if k != nil {
				k.last = n
			}
		}
		if j.kind == "factor" {
			stored[j.of], last[j.of], held = stored[j.of] || held != j.of, n, j.of
		} else if j.kind == "end" {
			for i, s := range j.l.sum {
				if s.b == nil {
					stored[s.a], last[s.a] = stored[s.a] || i != j.l.kept(held), n
				}
			}
			held = j.l.to
		}
	}
	end = at
	type slot struct{ at, size, until int }
	var slots []*slot
	place := func(size, now, until int) int {
		i := slices.IndexFunc(slots, func(s *slot) bool { return s.size == size && s.until < now })
		if i < 0 {
			i, slots, end = len(slots), append(slots, &slot{at: end, size: size}), end+size
		}
		slots[i].until = until
		return slots[i].at
	}
	point := func(at int, r Register) { f.LEAQ(local(at), r) }
	limits := newLimits521x()
	held = nil
	// A leaf takes the parts that wait, as long as none reads what another writes to memory: no half reads the factors
	// made, no gathering the columns made. Parts on vectors keep their order, and gather1, which overwrites Y0 to Y2, waits
	// until these are stored.
	var waiting []string       // parts of the next leaf
	var after func()           // what follows it
	var made, summed *equation // whose columns it writes and reads
	var fresh *job             // whose factors it writes
	call := func() {
		if waiting != nil {
			map[bool]func(*file, ...string){false: leaf521x, true: woven}[inline](f, waiting...)
		}
		if after != nil {
			after()
		}
		waiting, after, made, summed, fresh = nil, nil, nil, nil, nil
	}
	for n, j := range order {
		switch j.kind {
		case "factor":
			require(!j.of.wide && !j.of.inRow, "a factor is not carried: "+j.of.name)
			if j.used != never {
				j.at = place(factorBytes, n, j.last)
			}
			if held != j.of || order[n-1].kind != "end" {
				call()
			}
			require(held == j.of || j.of.at >= 0, j.of.name+" has no place")
			for i := range 3 * oneIf(held != j.of) {
				f.VMOVDQU(third(j.of, i), y(i))
			}
			point(j.at+factorsAhead, RCX)
			waiting, held, fresh = append(waiting, "factors"), j.of, j
		case "half":
			kind := map[bool]string{false: "product", true: "square"}[j.from[0] == j.from[1]]
			if made == j.l {
				j.at = j.needs[0].at
				waiting = append(waiting, kind+"1")
				continue
			}
			if whole || made != nil || slices.Contains(j.from[:], fresh) {
				call()
			}
			if j.half == 0 {
				j.at = place(columnBytes, n, j.last)
			} else {
				j.at = j.needs[0].at
			}
			f.note("%s: from half %d", j.l.text, j.half)
			// The text for the first half serves. In a leaf, SP is a word lower.
			f.MOVL(imm32(j.from[0].at+factorsAhead+j.half*factorBytes/2+8*oneIf(!inline)), R15L)
			point(j.from[1].at+factorsAhead+j.half*factorBytes/2, R14)
			point(j.at+columnsAhead+j.half*columnBytes/2, RDI)
			waiting, made = append(waiting, kind+"0"), j.l
		case "gather":
			if made == j.l || made == nil {
				call()
			}
			point(j.from[0].at+columnsAhead, RSI)
			waiting, summed = append(waiting, "gather0"), j.l
		case "end":
			l := j.l
			if j.from[0] != nil {
				if made == l || after != nil {
					call()
				}
				if summed != l {
					point(j.from[0].at+columnsAhead+columnBytes/2, RSI)
				} else {
					waiting = append(waiting, "onwards")
				}
				waiting = append(waiting, "gather1")
			}
			call()
			f.note("%s", l.text)
			bias := limits.follow(l)
			for i := range 3 {
				sumThird(f, l, i, held, bias)
			}
			if !l.to.pinned && stored[l.to] {
				l.to.at = place(elementBytes, n+1, last[l.to])
			} else if !l.to.pinned {
				l.to.at = nothing
			}
			if !l.to.wide {
				waiting = append(waiting, "carry")
			}
			if l.to.at >= 0 {
				after = func() {
					for i := range 3 {
						f.VMOVDQU(y(i), third(l.to, i))
					}
				}
			}
			held = l.to
		}
	}
	call()
	return end, order
}

// sumThird adds up third i of a line in its register, which has the product or the element held.
func sumThird(f *file, l *equation, i int, held *residue, bias int64) {
	to, start := y(i), l.kept(held)
	if l.sum[0].b != nil {
		start = 0
	}
	begun := start >= 0
	times := func(shift int) {
		if shift > 0 {
			f.VPSLLQ(imm8(shift), to, to)
		}
	}
	add := func(c int, from Op) {
		switch {
		case !begun:
			require(c > 0, fmt.Sprint("nothing to take from: ", l.text))
			f.VMOVDQU(from, to)
		case c > 0:
			f.VPADDQ(from, to, to)
		default:
			f.VPSUBQ(from, to, to)
		}
		begun = true
	}
	if begun {
		c := l.sum[start].c >> l.common()
		require(c&(c-1) == 0, "a product times a power of two: "+l.text)
		times(bits.TrailingZeros(uint(c)))
	}
	if bias > 0 {
		add(1, wideWords(twoP(bias, i)))
	}
	for k, s := range l.sum {
		c := max(s.c, -s.c) >> l.common()
		if k == start {
			continue
		}
		if c > 2 {
			f.VMOVDQU(third(s.a, i), Y3)
		}
		for shift := 0; c > 2 && c>>shift > 0; shift++ {
			if c>>shift&1 == 1 {
				f.VPSLLQ(imm8(shift), Y3, Y4)
				add(s.c, Y4)
			}
		}
		for range c * oneIf(c <= 2) {
			add(s.c, third(s.a, i))
		}
	}
	times(l.common())
}
