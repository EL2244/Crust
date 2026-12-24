package main

import (
	"fmt"
	"strings"
)

// P-521 in SVE2 has nine limbs at the bits 58i, so elements are kept modulo 2p. A carry is below 2^6, and the first
// limb takes it twice.
var sve521 = sveField{name: "521s", limbs: 9, loose: between(-1<<57-128, 1<<57+128), fresh: between(-1<<57-128, 1<<57+128),
	paces:   [4]pace{{7, 3, 64, 24, 4, 6}, {8, 3, 48, 48, 3, 4}, {9, 4, 32, 64, 6, 6}, {7, 3, 64, 64, 1, 4}},
	product: (*side).product521, square: (*side).square521, carry: (*side).carry521,
	format: "An element is nine signed limbs at the bits 58i, modulo 2p, within ±(2^57 + 128): loose and fresh are the same.",
	legend: "↑ is 4 bits, so hi(c) counts 2^59 in lanes and 2^60 in general registers. Word 0 takes the high sum of column 8, twice.\n" +
		" * In a product let tape(l) be a[l], or 2·a[l+9] below zero; T(s), with an argument, the block of tape(s + i − j) in\n" +
		" * row i and column j < 3; W(s) = T(s − 3) + T(s) + T(s + 3); X0, X1, X2 the thirds of b. With A = T(−3)·(X1 − X2),\n" +
		" * B = T(0)·(X2 − X0) and C = T(3)·(X0 − X1) the columns are, three at a time, A − B + W(−3)·X2, C − A + W(0)·X1 and B − C + W(3)·X0."}

// Factors are moved up by so many bits. More would not fit a word for a difference of two limbs, and with less the rests
// of a column would not.
const raise521 = 4

// product521 is the Toeplitz product of mul521NEON on nine limbs. Let tape(l) be a[l], or 2·a[l+9] below zero. Column k
// is the sum of tape(k − j)·b[j], and the legend above has the blocks that make it. The limbs of a may be sums.
func (s *side) product521(a, b factor) []*planned {
	var ofA, ofB [9]extent
	// diagonals returns tape(l) for the five l around at, or if summed tape(l − 3) + tape(l) + tape(l + 3).
	diagonals := func(at int, summed bool) (t [5]*planned) {
		have := map[int]*planned{}
		limb := func(l int) *planned {
			if i := (l + 9) % 9; have[i] == nil {
				have[i] = a(i)
				ofA[i] = have[i].extent
			}
			return have[(l+9)%9]
		}
		tape := func(l int) *planned {
			if l < 0 {
				return s.add(limb(l), limb(l))
			}
			return limb(l)
		}
		plusTape := func(x *planned, l int) *planned { return s.addUp(x, limb(l), oneIf(l < 0)) }
		for k := range t {
			if l := at - 2 + k; summed {
				t[k] = plusTape(plusTape(tape(l+3), l), l-3)
			} else {
				t[k] = tape(l)
			}
		}
		return t
	}
	block := func(c []twoSums, name string, from int, t [5]*planned, third func(j int) *planned) []twoSums {
		for j := range 3 {
			up := s.raise(third(j), raise521)
			for i := range 3 {
				c[i] = s.term(c[i], up, t[2+i-j]).to(fmt.Sprint(name, from+i))
			}
		}
		return c
	}
	difference := func(name string, at, x, y int) []twoSums {
		s.note(fmt.Sprintf("%s: T(%s)·(X%d − X%d)", name, signed(at), x, y))
		return block(make([]twoSums, 3), name, 0, diagonals(at, false), func(j int) *planned { return s.sub(b(3*x+j), b(3*y+j)) })
	}
	abc := [][]twoSums{difference("A", -3, 1, 2), difference("B", 0, 2, 0), difference("C", 3, 0, 1)}
	for k := range 9 {
		abc[k/3][k%3].called("%c%d", 'A'+k/3, k%3)
	}
	s.resume()
	var c []twoSums
	for _, pair := range [][2]int{{0, 1}, {2, 0}, {1, 2}} {
		for i := range 3 {
			c = append(c, s.less(abc[pair[0]][i], abc[pair[1]][i]))
		}
	}
	for i := range 3 {
		s.note(fmt.Sprintf("W(%s): times X%d, added to the columns from %d on", signed(3*i-3), 2-i, 3*i))
		block(c[3*i:], "column ", 3*i, diagonals(3*i-3, true), func(j int) *planned {
			x := b(6 - 3*i + j)
			ofB[6-3*i+j] = x.extent
			return x
		})
	}
	s.resume()
	// The one range that is argued. The blocks cancel, which extents do not see. As integers they sum to the plain column
	// of a and b, whose limbs lie in ofA and ofB, and 2^scale·high is that less the rest. term and less have checked, on
	// the wider extents, that no partial sum saturates or leaves a word.
	for k := range c {
		sum := c[k].rest.negated()
		for j := range 9 {
			sum = sum.plus(ofA[(k-j+9)%9].times(ofB[j]).up(oneIf(j > k)))
		}
		c[k].high.extent = sum.down(c[k].scale)
	}
	return s.carry521(s.close521(c, !s.vector && ofA[0].hi.BitLen() > 58))
}

// signed prints n with a minus sign.
func signed(n int) string { return strings.Replace(fmt.Sprint(n), "-", "−", 1) }

func (s *side) square521(a factor) []*planned { return s.carry521(s.squareColumns521(a)) }

// squareColumns521 takes the products a[i]·a[j] for i ≤ j, three columns at a time.
func (s *side) squareColumns521(a factor) []*planned {
	c := make([]twoSums, 9)
	for from := 0; from < 9; from += 3 {
		made := map[[2]int]*planned{}
		times := func(i, by int) *planned { // a[i]·2^by
			if made[[2]int{i, 0}] == nil {
				made[[2]int{i, 0}] = a(i)
			}
			if made[[2]int{i, by}] == nil {
				made[[2]int{i, by}] = s.shl(made[[2]int{i, 0}], by)
			}
			return made[[2]int{i, by}]
		}
		for i := range 9 {
			up := s.raise(times(i, 0), raise521)
			for k := from; k < from+3; k++ {
				if j := (k - i + 9) % 9; i <= j { // twice off the diagonal, and twice above 2^522
					c[k] = s.term(c[k], up, times(j, oneIf(i < j)+oneIf(i+j >= 9))).to(fmt.Sprint("column ", k))
				}
			}
		}
	}
	return s.close521(c, false)
}

// close521 adds to the rest of each column the high sum of the one below, twice around the end.
func (s *side) close521(c []twoSums, wide bool) (w []*planned) {
	for k := range 9 {
		c[k].called("column %d", k)
	}
	for k := range 9 {
		rest := s.rest(c[k])
		if wide { // rests in words are not negative: each hands 2^60 to the word above, so that all fit
			rest = s.sub(rest, s.number(1<<60-4<<oneIf(k == 0)))
		}
		w = append(w, s.addUp(rest, c[(k+8)%9].high, c[k].scale-58+oneIf(k == 0)).called("word %d", k))
	}
	return w
}

// carry521 cuts each word to 58 bits with their sign, and adds what is left of the one below, twice around the end.
func (s *side) carry521(w []*planned) (limbs []*planned) {
	s.note("carry")
	defer s.resume()
	half, up := s.power(57), []*planned{}
	for _, x := range w {
		up = append(up, s.add(x, half))
	}
	for k := range 9 {
		below := up[(k+8)%9]
		if s.vector {
			cut := s.op(pipeVector, true, between(0, 1<<58-1), "and v@.16b, v@.16b, v@.16b", up[k], s.ones(58)).says("cut of @", up[k])
			limb := s.addDown(s.sub(cut, half).says("signed cut of @", w[k]), below, 58)
			if k == 0 {
				limb = s.addDown(limb, below, 58)
			}
			limbs = append(limbs, limb)
		} else {
			cut := s.op(pipeWord, false, between(-1<<57, 1<<57-1), "sbfx x@, x@, #0, #58", w[k]).says("signed cut of @", w[k])
			carry := s.op(pipeWord, false, below.down(58), "asr x@, x@, #58", below).says("carry of @", below)
			limbs = append(limbs, s.addUp(cut, carry, oneIf(k == 0)))
		}
	}
	return limbs
}

func field521SVE(f *file) {
	sve521.twice(f)
	sve521.products(f)
	sve521.step(f)
	sve521.open(f)
	unit(f, "", "SET, ADD and SUB end in carry521, all limbs at once.")
	w := xs(5, 9)
	f.line("LSET521s:")
	words(f, "ld", w, "{a}", 0)
	for i := range 9 {
		cutLimb(f, "x14", w, 58, i)
		f.op("str x14, [{d}, #%d]", 8*i)
	}
	f.note("back in lanes, for the carry to signed limbs")
	vectors(f, "ld", 0, 9, "{d}", 0)
	constants := []string{fmt.Sprintf("mov x14, #%#x", 1<<57), fmt.Sprintf("mov x15, #%#x", mask58),
		"dup v30.2d, x14", "dup v31.2d, x15"}
	f.ops(constants...)
	f.op("b Lcarry521s")
	for _, op := range []string{"ADD", "SUB"} {
		f.line("L%s521s:", op)
		f.ops(constants...)
		f.line("L%s521s:", strings.ToLower(op))
		vectors(f, "ld", 0, 9, "{a}", 72)
		vectors(f, "ld", 16, 9, "{b}", 72)
		for i := range 5 {
			f.op("%s %s, %[2]s, %s", strings.ToLower(op), v2(i), v2(16+i))
		}
		if op == "ADD" {
			f.op("b Lcarry521s")
		}
	}
	f.line("Lcarry521s:")
	f.note("the limbs in v0 to v4 are cut to [−2^57, 2^57), with v30 = 2^57 and v31 = 2^58 − 1; the carries go to v5 to v9")
	for i := range 5 {
		f.op("add %s, %[1]s, v30.2d", v2(i))
		f.op("sshr %s, %s, #58", v2(5+i), v2(i))
		f.op("and %s, %[1]s, v31.16b", v16(i))
		f.op("sub %s, %[1]s, v30.2d", v2(i))
	}
	f.note("the carries, one limb up; limb 0 takes that of limb 8 twice")
	f.ops("add v10.2d, v9.2d, v9.2d", "zip1 v10.2d, v10.2d, v5.2d", "add v0.2d, v0.2d, v10.2d")
	for i := 1; i < 5; i++ {
		f.op("ext %s, %s, %s, #8", v16(10+i), v16(4+i), v16(5+i))
		f.op("add %s, %[1]s, %s", v2(i), v2(10+i))
	}
	vectors(f, "st", 0, 9, "{d}", 72)
	f.ops("sub {n}, {n}, #1", "cbz {n}, Lnext521s")
	f.note("SET has n = 1. The low bit of the code tells SUB from ADD") // which sum521NEON checks
	f.ops("tbz {op}, #0, Ladd521s", "b Lsub521s")
	moves(f, "521s", 9)
	scanA64(f, "521s", 9, func() { negateWords(f, 9) })
	unit(f, "", "GET adds 2p, which leaves no limb negative, and goes on as in NEON.")
	f.line("LGET521s:")
	words(f, "ld", w, "{a}", 0)
	for i := range 9 {
		if i == 0 || i == 8 {
			f.op("mov x14, #%#x", 2*(mask58>>oneIf(i == 8)))
		}
		f.op("add %s, %[1]s, x14", w[i])
	}
	f.op("b Lget521")
}
