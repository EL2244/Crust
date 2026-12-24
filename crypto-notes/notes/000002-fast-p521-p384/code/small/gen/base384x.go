package main

import (
	"crypto/elliptic"
	"fmt"
	"math/big"
	"slices"
	"strings"

	. "github.com/mmcloughlin/avo/operand"
	. "github.com/mmcloughlin/avo/reg"
)

func init() {
	wordRoutines = append(wordRoutines, func(f *file) {
		f.line("#ifndef FASTP_NO_ASM384")
		g := &writer384{f, map[string]func(){}, map[string]bool{}}
		base384x(g)
		times384x(g)
		f.line("#endif")
	})
}

// [k]G on P-384 in words, by a comb of four tables and the doubling as two sums (chapters 3 and 5). With k' = Σ ±2^i
// from recode, column j takes from each table the signed sum of 2^(first + spacing·u)·G over its teeth u, by the signs at
// first + spacing·u + j. With the sums A and B of two entries each, R becomes (R + A) + (R + B). Column 13 has one entry.
//
// No sum meets equal or opposite points for 0 < k' < n (p384_adx_base.spec in the note's proofs, Scalar/CombInstances.lean).
// The teeth of the tables are apart, so entries differ, and A ≠ B. R ± A has a table that only R draws on, with an odd
// multiple of its lowest weight, and what lies below that weight is less; so has R ± B, where in column 12 that table is
// of B. All these are below n in size. (R + A) + (R + B) is zero only for k' = n.

// place is that of a table's entry in a row: 0 and 1 make A, 2 and 3 make B. The argument holds for all orders that have
// the first table last, and the theorem is for this one.
type comb384 struct{ first, teeth, spacing, place int }

var combs384 = []comb384{{0, 7, 14, 3}, {98, 8, 13, 2}, {202, 7, 13, 0}, {293, 7, 13, 1}}

const columns384 = 14

// tiled stops the generator unless the teeth of all columns take each of the 384 signs once.
func tiled(combs []comb384) {
	var taken [512]int
	for i, c := range combs {
		require(slices.IndexFunc(combs, func(d comb384) bool { return d.place == i }) >= 0, "a place in the row has no table")
		require(c.spacing == columns384-oneIf(c.place != 3), "the highest column has the last entry of its row alone")
		for i := range c.teeth * c.spacing {
			taken[c.first+i]++
		}
	}
	for i, n := range taken {
		require(n == oneIf(i < 384), "the teeth miss a sign or share one")
	}
}

// entries has (x/2, y/2 + H). The top tooth has +, and tooth u if bit u of the index is set.
func (c comb384) entries() (list [][2]*big.Int) {
	curve := elliptic.P384()
	p := curve.Params().P
	half, H := new(big.Int).Rsh(new(big.Int).Add(p, big.NewInt(1)), 1), new(big.Int).Lsh(big.NewInt(1), 384)
	H.Rsh(H.Sub(H, p), 1)
	for i := range 1 << (c.teeth - 1) {
		m := new(big.Int)
		for u := range c.teeth {
			power := new(big.Int).Lsh(big.NewInt(1), uint(c.first+c.spacing*u))
			if i>>u&1 == 0 && u < c.teeth-1 {
				power.Neg(power)
			}
			m.Add(m, power)
		}
		x, y := curve.ScalarBaseMult(m.Bytes())
		list = append(list, [2]*big.Int{x.Mod(x.Mul(x, half), p), y.Add(y.Mod(y.Mul(y, half), p), H)})
	}
	return list
}

// A point is (x·W², y·W³) at a scale W. minusSum is c = −(a + b) at the scale times Q, with l = Q/d for the difference
// d of x, f2 = Q²/2 and f3 = Q³/2. For halved points f2 and f3 are doubled. apart384 gives d and the sum s.
const apart384 = "d = xb - xa; s ~ xb + xa"
const minusSum = "m = yb - ya; o ~ yb + ya; m = l*m; t = s*f2; xc = m*m - 2*t; w = xc - t; yc = m*w + o*f3"

func onPoints(p *lines, text, a, b, c string, pairs ...string) {
	p.run(text, append(pairs, "xa", "x"+a, "ya", "y"+a, "xb", "x"+b, "yb", "y"+b, "xc", "x"+c, "yc", "y"+c, "d", "d"+c, "s", "s"+c)...)
}

// twicePlus gives U = −(R + A) and V = −(R + B).
func twicePlus(p *lines) {
	onPoints(p, apart384, "R", "A", "U")
	onPoints(p, apart384, "R", "B", "V")
	p.run("Q = dU*dV; f2 = Q*Q; f2 = half(f2); f3 = Q*f2; W = W*Q")
	onPoints(p, minusSum, "R", "A", "U", "l", "dV")
	onPoints(p, minusSum, "R", "B", "V", "l", "dU")
}

// entrySums gives A and B, for which the entries are looked up negated.
func entrySums(p *lines, lA, lB string) {
	p.run("f2 = W*W; f3 = W*f2")
	onPoints(p, minusSum, "0", "1", "A", "l", lA)
	onPoints(p, minusSum, "2", "3", "B", "l", lB)
}

// The catalogue has the steps as offset-first with offset-top, offset-column and pair-minus-sum.
var steps384 = map[string]func(p *lines){
	// The entry T of column 13 stands before the row of column 12.
	"first": func(p *lines) {
		p.row("xT", -96, upToP)
		p.row("yT", -48, aboveH)
		onPoints(p, apart384, "0", "1", "A")
		onPoints(p, apart384, "2", "3", "B")
		p.run("W = dA*dB")
		entrySums(p, "dB", "dA")
		p.run("xR ~ 2*xT; yR = yT + yT; xR = xR*f2; yR = yR*f3")
		twicePlus(p)
	},
	// R = −(U + V) has waited, to come out at the scale of A and B.
	"column": func(p *lines) {
		onPoints(p, apart384, "0", "1", "A")
		onPoints(p, apart384, "2", "3", "B")
		onPoints(p, apart384, "U", "V", "R")
		p.run("g = dA*dB; Z = W*dR; Q = g*dR; lA = dB*Z; lB = dA*Z; W = Z*g; f2 = Q*Q; f2 = half(f2); f3 = Q*f2")
		onPoints(p, minusSum, "U", "V", "R", "l", "g")
		entrySums(p, "lA", "lB")
		twicePlus(p)
	},
	// Here l is 1.
	"end": func(p *lines) {
		onPoints(p, apart384, "U", "V", "R")
		p.run("f2 = dR*dR; f2 = half(f2); f3 = dR*f2; W = W*dR")
		onPoints(p, strings.Replace(minusSum, "m = l*m; ", "", 1), "U", "V", "R")
	},
}

// The frame, in bytes.
const (
	pointsAtBase = roomOf384           // U, V, W and R
	valuesAt     = pointsAtBase + 7*48 // of a column
	savedBase    = valuesAt + 24*48    // registers and the address of the result
	signsBase    = savedBase + 64      // as in times384x.go
	indexAt      = signsBase + 64      // 16 bytes a table
	masksBase    = indexAt + 64        // 128 bytes a table
	rowsBase     = masksBase + 512     // four entries a column, from the highest
	frameBase    = rowsBase + 384*columns384 + 8
)

func stepLines384(name string) *lines {
	p := newLines()
	p.pin("xU yU xV yV W xR yR", pointsAtBase, 48)
	p.given("xU yU xV yV W", upToP)
	for e := range 4 {
		p.row(nameOf("x", e), 96*e, upToP)
		p.row(nameOf("y", e), 96*e+48, aboveH)
	}
	steps384[name](p)
	p.spread()
	p.split()
	require(p.place(valuesAt, 48) <= savedBase, "the room for a column")
	return p
}

func base384x(g *writer384) {
	const symbol = "fastp384_base_adx"
	f := g.file
	frame := func(at int) Mem { return byteAt(at, RSP) }
	run := func(name string) {
		f.label(name)
		p := stepLines384(name)
		g.write(p, ranges384(p), mixed)
	}
	tiled(combs384)
	f.begin(symbol, "DI = [k]G as (X, Y, Z), for 0 < k < n at SI.")
	opens(f, frameBase, savedBase)
	recode(f, signsBase, false)
	turn, signs, index, top, t, bit := X15, X14, X13, X12, X0, X1
	f.note("all columns but the highest are negated")
	f.VMOVQ(RDI, turn)
	f.VPUNPCKLQDQ(turn, turn, turn)
	f.VPXOR(bytes16(func(j int) int { return 255 * oneIf(j == columns384-1) }), turn, turn)
	f.label("digits")
	for s, c := range combs384 {
		tooth := func(u int) { // all ones in byte j if the sign for column j is +
			i := c.first%8 + c.spacing*u
			require(i+c.spacing <= 128, "the signs of a table fill a register")
			f.VPSHUFB(bytes16(func(j int) int { return (i + j) / 8 }), signs, t)
			f.VMOVDQU(bytes16(func(j int) int { return 1 << ((i + j) % 8) }), bit)
			f.VPAND(bit, t, t)
			f.VPCMPEQB(bit, t, t)
		}
		f.VMOVDQU(frame(signsBase+c.first/8), signs)
		tooth(c.teeth - 1)
		f.VMOVDQU(t, top)
		f.note("if the top tooth has −, the index is complemented and the entry negated")
		f.VPANDN(every(1<<(c.teeth-1)-1), top, index)
		for u := range c.teeth - 1 {
			tooth(u)
			f.VPAND(every(1<<u), t, t)
			f.VPXOR(t, index, index)
		}
		f.VMOVDQU(index, frame(indexAt+16*s))
		f.VPXOR(turn, top, top)
		masks384(f, top, masksBase+128*s, columns384)
	}
	f.label("rows")
	table := 0
	for s, c := range combs384 {
		f.VMOVDQU(frame(indexAt+16*s), X0)
		f.LEAQ(NewDataAddr(NewStaticSymbol("Lbase384x_table"), table), RDI)
		f.LEAQ(frame(rowsBase+96*c.place), RSI)
		f.LEAQ(frame(masksBase+128*s), RDX)
		g.look(1<<(c.teeth-5), columns384, 384)
		table += 96 << (c.teeth - 1)
	}
	f.note("the row in X13, the columns to come in X14")
	f.LEAQ(frame(rowsBase+384), RAX)
	f.VMOVQ(RAX, X13)
	run("first")
	f.MOVL(I32(columns384-2), EAX)
	f.label("next")
	f.VMOVQ(RAX, X14)
	f.VMOVQ(X13, RAX)
	f.ADDQ(I32(384), RAX)
	f.VMOVQ(RAX, X13)
	run("column")
	f.VMOVQ(X14, RAX)
	f.DECL(EAX)
	f.JNE(f.to("next"))
	run("end")
	fetch(f, frame(savedBase+48), RDI)
	copyBytes(f, frame(pointsAtBase+5*48), ptr(RDI), 96)
	copyBytes(f, frame(pointsAtBase+4*48), byteAt(96, RDI), 48)
	closes(f, frameBase, savedBase)
	f.line("\tgap 16\n\t.p2align 4\nLfull384:")
	g.finish()
	f.line("Lfull384_to:")
	f.line("L%s_to:", symbol)
	ahead384(f, symbol, symbol, "base384x_table")

	f.line("\trodata\n\t.p2align 6\nLbase384x_table:")
	for _, c := range combs384 {
		entries := c.entries()
		for w := range 12 {
			for at := 0; at < len(entries); at += 16 {
				for b := range 8 {
					var plane [2]uint64
					for i, e := range entries[at : at+16] {
						plane[i/8] |= new(big.Int).Rsh(e[w/6], uint(64*(w%6)+8*b)).Uint64() & 255 << (i % 8 * 8)
					}
					f.line("\t.quad %s", fmt.Sprintf("%#x, %#x", plane[0], plane[1]))
				}
			}
		}
	}
	f.line("Lbase384x_table_to:\n\t.text")
}
