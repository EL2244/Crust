package main

import (
	"math/big"
	"math/bits"
	"math/rand"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

// askedBy says whether the callers of the calling function, the nearest first, begin with these. A closure counts as the
// function around it.
func askedBy(callers string) bool {
	pc := make([]uintptr, 16)
	frames, names := runtime.CallersFrames(pc[:runtime.Callers(3, pc)]), []string{}
	for more := true; more; {
		var frame runtime.Frame
		frame, more = frames.Next()
		names = append(names, regexp.MustCompile(`^.*?gen\.(\(.*?\)\.)?|\..*`).ReplaceAllString(frame.Function, ""))
	}
	return strings.HasPrefix(strings.Join(slices.Compact(names), " "), callers+" ")
}

// Each place that hands limbs on compares them with the stated range: a range that is empty for this place alone stops
// the generator.
func TestHandOversAsk(t *testing.T) {
	defer func(kept map[string][]int) { orders = kept }(orders)
	orders = nil
	narrow := func(p *ifmaField) { p.writeNarrow(ifmaFile()) }
	routine := func(p *laneField, write func(*file)) func(*ifmaField) {
		return func(*ifmaField) {
			defer func(kept laneField, room int) { *p, spillRoom = kept, room }(*p, spillRoom)
			lanes, spillRoom = p.lanes(), 50*p.vector()
			write(ifmaFile())
		}
	}
	whole := func(p *ifmaField) { q := *p; q.write(ifmaFile()) }
	const outside = "is not within"
	for _, c := range []struct {
		p          *ifmaField
		asker, why string
		write      func(*ifmaField)
	}{
		{ifma384, "allFresh within chordUnit", outside, whole},
		{ifma384, "allFresh within stepUnit", outside, whole},
		{ifma384, "allFresh within stepPairs", outside, narrow},
		{ifma384, "allFresh stepPairs within", outside, narrow},
		{ifma384, "twicePairs within", outside, narrow},
		{ifma384, "twicePairs timed", "a turn leaves", narrow},
		{ifma384, "within planeUnit", outside, routine(lanes384, planeUnit)},
		{ifma384, "within times384Routine", outside, routine(lanes384, times384Routine)},
		{ifma384, "lanes384Times", outside, routine(lanes384, times384Routine)},
		{ifma384, "allFresh within turnStep", outside, routine(lanes384, times384Routine)},
		{ifma521, "twicePairs hand", "leaves its range", wrongly},
		{ifma521, "stepPairs hand", "leaves its range", wrongly},
		{ifma521, "comb", "the point has grown", routine(lanes521, comb)},
		{ifma521, "wideComb", "the points have grown", routine(wide521, wideComb)},
	} {
		kept := *c.p
		none := span{0, 1}
		c.p.fresh = func(k int) span {
			if askedBy(c.asker) {
				return none
			}
			return kept.fresh(k)
		}
		c.p.twice.state = func(k int) ranges {
			if askedBy(c.asker) {
				return same(none.lo, none.hi)
			}
			return kept.twice.state(k)
		}
		t.Run(c.asker, func(t *testing.T) { refuses(t, c.why, func() { c.write(c.p) }) })
		*c.p, lanes = kept, 4
	}
}

// Checks of single steps with IFMA.
func TestStepsRefuse(t *testing.T) {
	const outside = "is not within"
	g := halvedGraph()
	in := func(hi int64) *value { return g.arrives(nothing, same(0, hi)) }
	limbs := func(p *ifmaField, hi int64) element { return p.each(func(int) *value { return in(hi) }) }
	looked := func(h int) func() { // a look-up whose result is stated too small
		return func() {
			m, tables := &program{laneField: lanes384}, []*waiting{}
			difference, total := m.look384(tables, 1, 0, 0)
			x := []sum{difference, total}[h][0]
			x.limbs[7].hi--
			x.by.own(ifmaFile(), newGraph())
		}
	}
	packed := func(hi int64) func() {
		return func() {
			r := &rows{graph: newGraph()}
			r.packLanes(func(k int) *value { return r.arrives(nothing, same(0, hi*int64(oneIf(k == ifma521.limb[0])))) })
		}
	}
	quad := func(write func(*file), fresh int64, lift ...int64) func() { // lifts from round 0 and from round 4 of STEP on
		return func() {
			defer func(p ifmaField, l int64) { *ifma384, quadLift, lanes, paired = p, l, 4, false }(*ifma384, quadLift)
			late := func(most, lift int64) func(int) span {
				return func(int) span {
					if askedBy("quadStep timed") {
						quadLift = lift
					}
					return span{0, most}
				}
			}
			ifma384.loose, ifma384.fresh = late(3<<48-1, lift[1]), late(fresh, lift[2])
			quadLift, lanes, paired = lift[0], 8, true
			write(ifmaFile())
		}
	}
	const fresh, lift, more = 9 << 45, 16 << 42, 30 << 42
	step := func(operands int) func() {
		return func() { inPlace521([]*laneStep{{in: make([]*waiting, operands)}}) }
	}
	refusesAll(t, []refusal{
		{"the upper half only", func() { g.halves(in(1), 0, nil, 0) }},
		{"no such move", func() { g.halves(in(1), 0, in(1), 1) }},
		{"multiple of 16", func() {
			quadTimes(g, limbs(ifma384, 1)[:4], limbs(ifma384, 1)[:4], func(_, k int) int64 { return int64(8 * oneIf(k == 2)) })
		}},
		{"would meet the lift", while(&quadLift, quadLift+1<<15, func() { quadCarry(g, limbs(ifma384, 1), all(0), false) })},
		{"<nil>", quad(quadStep, fresh, lift, lift, lift)},
		{outside, quad(quadTwice, 1<<61, lift, lift, lift)},
		{outside, while(&ifma384.slack[1], 1<<61, quad(quadStep, fresh, lift, lift, lift))},
		{outside, quad(quadTwice, fresh, more, lift, lift)},
		{outside, quad(quadStep, fresh, lift, more, lift)},
		{outside, quad(quadStep, fresh, lift, lift, more)},
		{"elements behind d", func() { ifma384.newLoop(ifmaFile(), RDI, twiceRoom).pair(twiceRoom-1, "") }},
		{"<nil>", func() { ifma384.newLoop(ifmaFile(), RDI, twiceRoom).pair(twiceRoom-2, "") }},
		{outside, func() { times384(newGraph(), limbs(ifma384, 9), limbs(ifma384, 1), offsets{widest: 8}) }},
		{outside, func() { times384(newGraph(), limbs(ifma384, 1), limbs(ifma384, 9), offsets{widest: 8}) }},
		{"a sum leaves", func() { // ADD and SUB carry the state of TWICE
			q := *ifma384
			q.twice.state = func(int) ranges { return same(0, 1<<63-1) }
			q.sum(ifmaFile())
		}},
		{outside, looked(0)},
		{outside, looked(1)},
		{outside, packed(1 << 62)},
		{"a raised element", func() { keep(second(sum{{&waiting{limbs: make([]span, 11), open: true}, 1, inOrder, allLanes}}), 0) }},
		{"needs R9 or R11", step(5)},
		{"<nil>", step(4)},
		{"a point is out of range", while(lanes521, *lanes521, func() {
			lanes521.product = func(k int) span { return span{0, product521(k).hi + 1} }
			windowed(ifmaFile())
		})},
		{"is not used", func() { r := &rows{graph: newGraph()}; r.add(r.zero(), r.zero()); r.flush(ifmaFile(), new(maskSet)) }},
	})
	if g.four(byteAt(0, RSI), same(1, 2)).upper != (ranges{}) || padded(limbRow{2: in(1)})[2].ranges[3] != pad {
		t.Error("a lane without a limb")
	}
	r, row := &rows{graph: newGraph()}, limbRow{}
	for v := range row {
		row[v] = r.arrives(v, exactly([4]int64{int64(10 - 4*v), int64(9 - 4*v), int64(8 - 4*v), int64(7 - 4*v)}))
	}
	for j := range 11 {
		if r.limbs(rowT, row)(j).ranges != exactly(all(int64(j))) {
			t.Error("limb ", j, " of a row")
		}
	}
	r = &rows{graph: newGraph()}
	r.unpack58()
	if r.given[0].ranges != same(0, 1<<58-1) {
		t.Error("the limbs of the point")
	}
}

type words8 = [8]uint64

// word has the range of word w of a vector in halves.
func (v *value) word(w int) *span {
	if paired {
		return &v.half(w % 2)[w/2]
	}
	return v.lane(w)
}

// runHalves computes a graph in halves whose inputs have one number for a range, and fails where a word leaves its range.
func runHalves(t *testing.T, g *graph) map[*value]words8 {
	known := map[*value]words8{}
	for _, v := range g.given {
		var x words8
		for w := range x {
			if x[w] = uint64(v.word(w).lo); v.words != nil {
				x[w] = v.words[w%len(v.words)]
			}
		}
		known[v] = x
	}
	for _, v := range g.values {
		var old, a, b, out words8
		if n := len(v.in); n > 0 {
			old, a, b = known[v.in[0]], known[v.in[max(n-2, 0)]], known[v.in[n-1]]
		}
		both := func(x, y words8, i uint64) uint64 { return [2]words8{x, y}[i/8][i%8] }
		for w := range out {
			high, low := bits.Mul64(a[w]&mask52, b[w]&mask52)
			switch v.op {
			case "VPXORQ":
			case "VPADDQ":
				out[w] = a[w] + b[w]
			case "VPSUBQ":
				out[w] = a[w] - b[w]
			case "VPANDQ":
				out[w] = a[w] & b[w]
			case "VPTERNLOGQ":
				out[w] = old[w]&a[w] | b[w]
			case "VPSLLQ":
				out[w] = b[w] << v.imm
			case "VPSRLQ":
				out[w] = b[w] >> v.imm
			case "VPSRAQ":
				out[w] = uint64(int64(b[w]) >> v.imm)
			case "VPSLLVQ":
				out[w] = a[w] << b[w]
			case "VPSRLVQ":
				out[w] = a[w] >> b[w]
			case "VPSHRDQ":
				out[w] = a[w]>>v.imm | b[w]<<(64-v.imm)
			case "VPMADD52LUQ":
				out[w] = old[w] + low&mask52
			case "VPMADD52HUQ":
				out[w] = old[w] + (high<<12 | low>>52)
			case "VPSHUFD": // by whole words
				out[w] = b[w&^1+v.imm>>(4*(w%2)+1)&1]
			case "VPSRLDQ":
				out[w] = b[w|1] * uint64(1-w%2)
			case "VPUNPCKLQDQ":
				out[w] = [2]words8{a, b}[w%2][w&^1]
			case "VPUNPCKHQDQ":
				out[w] = [2]words8{a, b}[w%2][w|1]
			case "VALIGNQ":
				out[w] = both(b, a, uint64(w+v.imm))
			case "VPERMT2Q":
				out[w] = both(old, b, a[w])
			case "VPSHUFB":
				mask := map[int]int{allLanes: 0xffff, byteMask: 0xf0f0, wrapMask: 0x3f03, zMask: 0x0030}[v.mask] >> (8 * (w % 2))
				for i := 0; i < 64; i += 8 {
					if from := b[w] >> i & 255; mask>>(i/8)&1 == 0 {
						out[w] |= old[w] & (255 << i)
					} else if from < 128 {
						out[w] |= a[w&^1+int(from>>3&1)] >> (8 * (from & 7)) & 255 << i
					}
				}
			default:
				t.Fatal(v.op)
			}
			if v.mask == lowHalf && w%2 == 1 {
				out[w] = old[w]
			}
			if r := *v.word(w); r != pad && (int64(out[w]) < r.lo || int64(out[w]) > r.hi) {
				t.Fatalf("%s, word %d: %x is not within %x", v.op, w, out[w], r)
			}
		}
		known[v] = out
	}
	return known
}

// The ranges of the loops in 512 bits follow their instructions.
func TestRangesInHalves(t *testing.T) {
	defer func() { lanes, paired = 4, false }()
	lanes = 8
	noise := rand.New(rand.NewSource(2))
	most := 0 // of four words are not zero
	number := func(g *graph, size int) *value {
		v := g.arrives(nothing, ranges{})
		for w := range 8 {
			x := noise.Int63n(1<<size) * int64(oneIf(noise.Intn(4) < most))
			*v.word(w) = span{x, x}
		}
		return v
	}
	for i := range 50 {
		most, paired = i%5, true
		g, raise := halvedGraph(), [4]int64{2, 0, 1, 4}
		four := func(size int) (e element) {
			for range 4 {
				e = append(e, number(g, size))
			}
			return e
		}
		quadCarry(g, append(four(61), four(56)...), raise, false)
		a, b := four(50), four(50)
		c := quadCarry(g, quadTimes(g, a, b, quadSeeds(raise)), raise, true)
		known := runHalves(t, g)
		for l := range 4 {
			sum := func(e element) *big.Int {
				x := new(big.Int)
				for k := 7; k >= 0; k-- {
					x.Add(x.Lsh(x, 48), new(big.Int).SetUint64(known[e[k%4]][2*l+k/4]))
				}
				return x
			}
			if d := new(big.Int).Mul(sum(a), sum(b)); d.Mod(d.Sub(d, sum(c)), p384).Sign() != 0 {
				t.Fatal("a wrong product")
			}
		}

		paired = false
		h := &pairs{graph: halvedGraph()}
		two := func(size int) duo {
			return h.each(func(int) *value { return number(h.graph, size) })
		}
		x, y := two(48), two(60)
		h.firsts(x, y)
		h.seconds(x, y)
		h.of(x, 1, 0)
		h.carry(y, [2]int64{})
		h.carry(y, [2]int64{2, 0})
		h.squares(x, [2]int64{4, 0})
		runHalves(t, h.graph)
	}
	paired = true
	limb := func(k int) span { return span{int64(k), int64(10 + k)} }
	if x := planes(halvedGraph(), RDI, 0, 2, limb); x.ranges != same(2, 12) || x.upper != same(6, 16) {
		t.Error("planes")
	}
}
