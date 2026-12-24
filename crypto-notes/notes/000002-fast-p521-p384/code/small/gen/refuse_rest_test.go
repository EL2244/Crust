package main

import (
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

// Chains that cannot be written stop the generator, for that reason.
func TestChainListsRefuse(t *testing.T) {
	lines := func(state string, list ...string) func() {
		names := strings.Fields(state)
		return func() { compile(list, names, names, slices.Repeat([]int{1}, len(names)), 0, 4, 1) }
	}
	here, _ := os.Getwd()
	text, formulas := string(source("gen/chains/chains.txt")), here+"/gen/chains/*.formula"
	os.Chdir(t.TempDir())
	defer os.Chdir(here)
	os.MkdirAll("gen/chains", 0o755)
	names, _ := filepath.Glob(formulas)
	for _, name := range names {
		os.Symlink(name, "gen/chains/"+filepath.Base(name))
	}
	with := func(old, wrong string) func() {
		return func() {
			os.WriteFile("gen/chains/chains.txt", []byte(strings.Replace(text, old, wrong, 1)), 0o644)
			chains()
		}
	}
	many := "ZZZ = ZZ Z"
	for k := range zeroAt {
		many += fmt.Sprint(" + (", k+2, " x) n")
	}
	refusesAll(t, []refusal{
		{"a term is missing", lines("a", "a = a x +")},
		{"a bracket is open", lines("a", "a = (a x")},
		{"the results of dbl-tangent-4m4s", lines("X N Z L", "X N Z = dbl-tangent-4m4s X N Z L")},
		{"trade places", lines("a b", "c = a", "a = b", "b = c")},
		{"<nil>", with("", "")},
		{"the first of four tables", with("chain SPLIT 4", "chain SPLIT 2")},
		{"the room", with("ZZZ = ZZ Z", many)},
	})
}

// So do pieces that cannot be ordered, and text that cannot be written.
func TestPiecesRefuse(t *testing.T) {
	piece := func(order, remain []int, write func(f *file)) func() {
		return func() {
			if _, why := ordered(order, remain, write); why != nil {
				panic(why)
			}
		}
	}
	sum := func(f *file) { f.VPADDQ(Y0, Y1, Y2) }
	defer func(kept int) { slot = kept }(slot)
	refusesAll(t, []refusal{
		{"a fence among flags", piece([]int{-1, 0}, nil, func(f *file) { f.ADDQ(RAX, RBX) })},
		{"BP may hold a secret", piece([]int{-1, 0}, nil, sum)},
		{"is not in the piece", piece([]int{0}, []int{3}, sum)},
		{"a test of lanes", piece([]int{0}, nil, func(f *file) { f.VPTEST(Y0, Y1) })},
		{"a test of lanes", piece([]int{0}, nil, func(f *file) { f.KORTESTW(K1, K1) })},
		{"<nil>", piece([]int{0}, nil, func(f *file) { f.VPTESTMQ(Y0, Y1, K1) })},
		{"in a piece", piece(nil, nil, func(f *file) { f.label("x") })},
		{"no register for", func() { f := x86File(); f.unit = "wmul"; f.carried("mulxq 8(%r14), %rax, %rbx") }},
		{"no register for", func() { f := x86File(); f.unit = "wmul"; f.carried("sbbq 8(%r14), %rcx") }},
		{"a mask from memory", func() { f := ifmaFile(); f.KMOVW(ptr(RSI), K1); f.flush() }},
		{"the number of", func() { execute(x86File(), x86Field{units: map[string]string{"MUL": "a+b"}}, "MUL") }},
		{"cannot write", func() { t.Setenv("PIECES", t.TempDir()+"/none"); piece([]int{0}, nil, sum)() }},
		{"the scratch of wmul", func() { slot += 8; wmul(x86File()) }},
		{"<nil>", func() { numbers52.fits(565, 11) }},
		{"a top limb", func() { numbers52.fits(566, 11) }},
		{"fits its words", func() { divide(ifmaFile(), new(big.Int).Lsh(big.NewInt(1), 7*64+58)) }},
	})
}

// Steps in lanes, look-ups and digits.
func TestLookUpsRefuse(t *testing.T) {
	program384 := func() (*program, sum) {
		m := &program{laneField: &laneField{ifmaField: ifma384, product: lanes384.product, write: lanes384.write, masks: lanes384.masks}, slotsAt: 512}
		return m, m.given(0, m.product)
	}
	m, x := program384()
	look := func(sets map[int]int, leaves ...int) func() {
		c := *shape384
		if sets != nil {
			c.set = func(leaf int) int { return sets[leaf] }
		}
		return func() { m, _ := program384(); c.look(m, 0, leaves) }
	}
	digits := func(first, last []int) func() { // the teeth of the first two lanes, and of the last
		c := *shape384
		c.leaves, c.twin = 1, func(int) int { return nothing }
		c.teeth = func(_, lane int) ([]int, int) {
			at := first[0]
			return [][]int{first, first, {at + 1, at + 2, at + 10}, last}[lane], 0
		}
		return func() { c.digits(ifmaFile()) }
	}
	alike := func(places ...int) func() { return digits(places, places) }
	stack := func(more int) func() { // a frame that leaves none to spare
		return func() {
			defer func(kept int) { spillRoom = kept }(spillRoom)
			spillRoom = routineNamed("fastp384_comb").stack - 32 - 8*len(laneSaved) - 24 + more
			m.enter(ifmaFile(), "fastp384_comb", 0)
		}
	}
	cut := func(out int, narrow func(r *span)) func() { // a limb that ends with a word is cut by the shift alone
		return func() {
			m, _ := program384()
			shape384.look(m, 0, []int{0, 8, 1, 9})
			narrow(&m.sums[0].out[out].limbs[ifma384.limb[3]])
			m.sums[0].text(ifmaFile())
		}
	}
	refusesAll(t, []refusal{
		{"is not within", cut(0, func(r *span) { r.lo++ })},
		{"is not within", cut(1, func(r *span) { r.lo++ })},
		{"is not within", cut(1, func(r *span) { r.hi-- })},
		{"moved once", func() { x.lane(0).lane(0) }},
		{"moved once", func() { x.only(lane0).lane(0) }},
		{"a multiple", func() { m.hold(x.by(5).only(lane0), firstFactor) }},
		{"a factor without a place", func() { m.level(make([]pointPair, 2), false, x) }},
		{"a place is taken", func() {
			m, x := program384()
			y := m.sqr(x)
			z := m.sqr(y)
			z[0].after = y[0].waiting
			m.run(ifmaFile(), m.order(z[0].waiting))
		}},
		{"<nil>", stack(0)},
		{"too little stack", stack(1)},
		{"<nil>", look(nil, 0, 8, 1, 9)},
		{"not neighbours", look(map[int]int{1: 5, 8: 4, 9: 1}, 0, 8, 1, 9)},
		{"not neighbours", look(nil, 0, 8, 9, 9)},
		{"not neighbours", look(nil, 0, 8, 1, 10)},
		{"is not within", func() {
			e := shape521.look(&program{laneField: lanes521}, 0, []int{0, 8})[0][0]
			e.limbs[1].hi--
			e.by.text(ifmaFile())
		}},
		{"the table lacks", func() {
			c := *shape521
			c.teeth = func(leaf, lane int) ([]int, int) { p, first := teeth(leaf, lane); return p, first + lane/2 }
			c.fits(0)
		}},
		{"outside its word", digits([]int{0, 1, 7}, []int{0, 1, 64})},
		{"<nil>", digits([]int{0, 1, 8}, []int{0, 1, 64})},
		{"outside its word", alike(8, 9, 80)},
		{"<nil>", alike(8, 9, 79)},
		{"outside its word", alike(8, 72, 73)},
		{"do not come together", alike(8, 71, 73)},
		{"do not come together", alike(0, 1, 3, 9)},
		{"do not come together", alike(0, 52, 60)},
		{"<nil>", alike(0, 51, 60)},
		{"do not tile", func() { joins384(signs{make([]int, 381), {0}, {0}, {0}}) }},
	})
	if got := reached([]int{4, 4, 4, 4, 4}, big.NewInt(5)); fmt.Sprint(got) != "[-80 80]" {
		t.Error("reached: ", got)
	}
}

// Ranges that are stated, not followed, reach their ends.
func TestStatedEnds(t *testing.T) {
	g := newGraph()
	y := g.arrives(0, same(0, 7))
	carried := carried384(g, ifma384.each(func(k int) *value { return g.arrives(k, same(0, 1<<52-1)) }))
	for name, right := range map[string]bool{
		"negatedIn":  g.negatedIn(secret(0), g.constant(all(9)), y).ranges == same(0, 9),
		"complement": shape521.negate(g, y, 0, 0).ranges == same(0, 1<<width521(0)-1),
		"carried384": carried[7].ranges == same(0, 1<<48-1),
		"widest":     widest(ranges{{3, 4}, {1, 5}, {2, 6}, {4, 5}}) == span{1, 6},
	} {
		if !right {
			t.Error(name)
		}
	}

	d := newFPGraph()
	ends := func(x exact) string { lo, hi := d.span(x); return lo.RatString() + " " + hi.RatString() }
	low, _ := d.cut(d.add(d.word(1), d.up(d.word(1), 8)), 4)
	a, b, c := d.number(2), d.number(4), d.number(16)
	product := fpProduct().bounds["a0b0"]
	for name, right := range map[string]bool{
		"limb":    ends(d.limb("a", ptr(RSI), 3).is) == "-3 3",
		"cut":     ends(low) == "0 15",
		"grids":   gridOf([]*fpValue{a, b, c}) == 3 && gridOf([]*fpValue{c, c, a}) == 1 && gridOf([]*fpValue{c, a}) == 1,
		"real":    d.real(d.word(1076<<52), 53).grid == 1,
		"product": product[0].Cmp(rat(-fpRoom)) == 0 && product[1].Cmp(rat(fpRoom)) == 0,
	} {
		if !right {
			t.Error(name)
		}
	}
}

// Doubles: the ends of what they hold, and of the room for them.
func TestDoublesEnds(t *testing.T) {
	rounded := func(e int) func() {
		return func() { g := newFPGraph(); g.rounded("VADDPD", nil, e, g.number(1), g.number(1)) }
	}
	squares := func(n int) func() {
		return func() {
			m, all := new(fpPlan), fpQuad{}
			for i := range n {
				all = all.and(m.sqr(m.placed(fpColumns + i).lanes()))
			}
			m.put(all, &fpHeld{at: atBP(0), most: [4]float64{1 << 52, 1 << 52, 1 << 52, 1 << 52}})
			m.emit(x86File(), false)
		}
	}
	spills := func(n int) string { // n values wait
		f, g, x := x86File(), newFPGraph(), []*fpValue{}
		for i := range n {
			x = append(x, g.plus(g.limb("a", ptr(RSI), 1), g.number(float64(i))))
		}
		for i := range n - 1 {
			x[i+1] = g.plus(x[i], x[i+1])
		}
		g.store(0, x[n-1])
		g.emit(f)
		return f.String()
	}
	most := 16
	for most < 99 && holds(func() { spills(most + 1) }) {
		most++
	}
	if text := spills(most); !strings.Contains(text, fmt.Sprint(fpSpills-160, "(%rbx)")) || strings.Contains(text, fmt.Sprint(fpSpills-128, "(%rbx)")) {
		t.Error("the spills end elsewhere")
	}
	refusesAll(t, []refusal{
		{"too many spills", func() { spills(most + 1) }},
		{"not an integer", rounded(52)},
		{"not in its binade", rounded(53)},
		{"inexact", func() {
			g := newFPGraph()
			g.plus(&fpValue{is: g.unknown("", rat(-0x1p53-2), rat(0)), double: true}, g.number(0))
		}},
		{"do not hold", func() { m := new(fpPlan); m.hold(fpQuad{m.unity().by(1 << 53)}) }},
		{"<nil>", func() { m := new(fpPlan); m.hold(fpQuad{m.unity().by(1<<53 - 1)}) }},
		{"<nil>", squares(fpRooms)},
		{"no room", squares(fpRooms + 1)},
	})
}

// A routine finds nothing of the units before it in the registers that it saves or leaves alone.
func TestRoutineUnitsClear(t *testing.T) {
	for _, kind := range []string{"plain384", "plain521", "ifma384", "ifma521", "open384"} {
		bits := 384 + 137*oneIf(strings.HasSuffix(kind, "521"))
		c := newX86(func(f *file) { f.forIFMA = true; routineUnit(f, kind[:len(kind)-3], bits) })
		for _, r := range names64 {
			c.reg[r] = atR14
		}
		c.run(func(label string) { c.stop = label == "ready" })
		for _, r := range []GPPhysical{RBP, R9, R10, R12, R13} {
			if c.reg[name(r)] != 0 {
				t.Error(kind, " keeps ", r.Asm())
			}
		}
	}
}
