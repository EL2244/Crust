package main

import (
	"math/big"
	"testing"

	. "github.com/mmcloughlin/avo/reg"
)

// The writers call the checks that other tests try alone.
func TestWritersCheck(t *testing.T) {
	another, teeth := new(big.Int).Add(p384, big.NewInt(2)), shape384.teeth
	moved := func(leaf, lane int) ([]int, int) {
		p, first := teeth(leaf, lane)
		p[5] += 8 * oneIf(shape384.set(leaf) == 7)
		return p, first
	}
	rounded := func(x float64) func() {
		return func() { g := newFPGraph(); g.rounded("VADDPD", exact{"": rat(x)}, 53, g.number(1), g.number(1)) }
	}
	refusesAll(t, []refusal{
		{"<nil>", rounded(1<<54 - 4)},
		{"not in its binade", rounded(1<<54 - 2)},
		{"move from memory", func() { f := x86File(); f.CMOVQEQ(byteAt(8, RSP), RAX); f.flush() }},
		{"leaves", func() {
			avx2384.rounds(x86File(), []round{{"a b c d", "a+a+a+a+a+a+a+a b c d", "b+b+b+b+b+b+b+b b c d"}}, twiceRoom, nil)
		}},
		{"may be negative", func() {
			q := *ifma384
			q.twice.state = func(int) ranges { return same(-1, 0) }
			q.checkBorders()
		}},
		{"scratch", while(&fieldAt, scratchAt+8*(resultAt+4*6+1), func() { routineUnit(ifmaFile(), "ifma", 384) })},
		{"do not tile", while(&shape384.teeth, moved, func() { lanesComb384() })},
		{"a wrong factor", while(&p384, another, func() { fpProduct() })},
		{"a wrong factor", while(&p384, another, func() { fpCarry() })},
	})
}
