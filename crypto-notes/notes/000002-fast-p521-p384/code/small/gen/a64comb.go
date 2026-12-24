package main

import (
	"crypto/elliptic"
	"encoding/binary"
	"fmt"
	"math/big"
	"slices"
	"strings"
)

// An a64Comb is what the routines for [k]G on AArch64 share: digits, tables, look-ups and the frame.
//
// K is the odd one of k and n − k. With the bit above all teeth set, bit i + 1 of K gives the digit ±1 of 2^i. Tooth u of
// column j of a set is digit lowest + columns·u + j. All look-ups come first, and leave for each column a row of each set.
type a64Comb struct {
	name  string // of labels
	curve elliptic.Curve
	sets  [4]combSet
	// row gives the bytes of an entry, in pieces that become 16 bytes, and for each run of bytes the bits that are
	// flipped for the opposite point. If packed, a piece is two limbs: seven low bytes of each, then the upper bits of both.
	row    func(x, y *big.Int) (bytes, negate []byte)
	packed bool
	pieces int
	turned bool // all columns below the highest are negated
	// The frame, in bytes from {mem}: what lies below, K, the rows, and three words (see keep).
	below, scalar, rows, kept int
	pool                      [][2]uint64 // constants, at {pool}
}

type combSet struct{ teeth, columns, lowest int }

// digits counts the teeth of all columns, and stops the generator unless each digit below has one.
func (c *a64Comb) digits() int {
	var all []int
	for _, set := range c.sets {
		require((set.teeth == 8 || set.teeth == 9) && set.columns <= 16, "an index is a byte, and a vector has sixteen")
		all = append(all, steps(set.lowest, 1, set.teeth*set.columns)...)
	}
	slices.Sort(all)
	require(slices.Equal(all, steps(0, 1, len(all))) && len(all) >= c.curve.Params().BitSize, "the sets do not share out the digits")
	return len(all)
}

const combNames = "row=x1 left=x3 pool=x27 table=x4 masks=x5 scalar=x6 flip=x7 minus=v28"

func (c *a64Comb) frame() int { return c.below + c.kept + 32 }

// column is the offset of the four rows of column j.
func (c *a64Comb) column(j int) int { return c.rows + 64*c.pieces*j }

// keep stores or loads the address of the rows at hand and the number of columns left. The address of R lies behind.
func (c *a64Comb) keep(how string) string {
	return fmt.Sprintf("%sr {row}, [{mem}, #%d]\n\t%[1]sr {left}, [{mem}, #%[3]d]", how, c.kept, c.kept+8)
}

// table has the entries of a set by planes: plane b has byte b of all entries. Entry e is the top tooth plus the lower
// teeth u with the sign of bit u of e.
func (c *a64Comb) table(s int) (planes []byte) {
	set := c.sets[s]
	size := 1 << (set.teeth - 1)
	for e := range size {
		k := new(big.Int).Lsh(big.NewInt(1), uint(set.lowest+set.columns*(set.teeth-1)))
		for u := range set.teeth - 1 {
			k.Add(k, new(big.Int).Lsh(big.NewInt(int64(e>>u&1*2-1)), uint(set.lowest+set.columns*u)))
		}
		bytes, _ := c.row(c.curve.ScalarBaseMult(k.Bytes()))
		planes = append(planes, make([]byte, max(0, len(bytes)*size-len(planes)))...)
		for b, x := range bytes {
			planes[b*size+e] = x
		}
	}
	return planes
}

// lookUp reads a whole table for sixteen columns, whose indices are in v16. tbl gives a byte for the indices within 32
// entries and zero for the others. Rounds of zip turn sixteen planes into a piece for each column.
func (c *a64Comb) lookUp(f *file, size int) {
	f.line("L%s_look%d:", c.name, size)
	f.ops("movi v31.16b, #32", fmt.Sprint("mov {left}, #", c.pieces), "mov {masks}, {pool}")
	for g := 1; g < size/32; g++ {
		f.op("sub %s, %s, v31.16b", v16(16+g), v16(15+g))
	}
	f.op("movi v31.16b, #3")
	f.line("L%s_piece%d:", c.name, size)
	for b := range 16 - oneIf(c.packed) {
		to := b + oneIf(c.packed && b > 6) // the upper bits come last, and go to planes 7 and 15
		if b == 0 || c.packed && b%7 == 0 {
			f.ops("ldr q30, [{masks}], #16", "and v30.16b, v30.16b, {minus}.16b")
		}
		for g := range size / 32 {
			r := 24 + g%2*2
			f.op("ldp q%d, q%d, [{table}], #32", r, r+1)
			f.op("tbl %s, {v%d.16b, v%d.16b}, %s", v16([]int{to, 29}[oneIf(g > 0)]), r, r+1, v16(16+g))
			if g > 0 {
				f.op("orr %s, %[1]s, v29.16b", v16(to))
			}
		}
		f.op("eor %s, %[1]s, v30.16b", v16(to))
	}
	if c.packed {
		f.ops("and v7.16b, v15.16b, v31.16b", "ushr v15.16b, v15.16b, #2")
	}
	for column, r := range transposed(f)[:c.sets[0].columns] {
		f.op("str q%d, [{row}, #%d]", r, c.column(column)-c.rows)
	}
	f.ops("add {row}, {row}, #16", "sub {left}, {left}, #1", fmt.Sprintf("cbnz {left}, L%s_piece%d", c.name, size), "ret")
}

// transposed turns v0 to v15 about the diagonal, by rounds of zip, and lists the registers that then hold rows 0 to 15.
func transposed(f *file) []int {
	spare := 29
	var weave func(r []int, width int) []int
	weave = func(r []int, width int) []int {
		if len(r) == 1 {
			return r
		}
		var low, high []int
		for k, lanes := 0, []string{"16b", "8h", "4s", "2d"}[width]; k < len(r); k += 2 {
			f.op("zip1 v%d.%s, v%d.%[2]s, v%[4]d.%[2]s", spare, lanes, r[k], r[k+1])
			f.op("zip2 v%d.%s, v%d.%[2]s, v%[1]d.%[2]s", r[k+1], lanes, r[k])
			low, high, spare = append(low, spare), append(high, r[k+1]), r[k]
		}
		return append(weave(low, width+1), weave(high, width+1)...)
	}
	return weave(steps(0, 1, 16), 0)
}

// planes32 turns a table of 32 entries, stride bytes apart from {row} on, into planes at {table}: plane b has byte b of
// all entries. {left} counts pieces of sixteen bytes. each sees the register of plane b of a piece.
func planes32(f *file, label string, stride int, each func(b, r int)) {
	f.line("%s:", label)
	for half := range 2 {
		for e := range 16 {
			f.op("ldr q%d, [{row}, #%d]", e, stride*(16*half+e))
		}
		for b, r := range transposed(f) {
			each(b, r)
			f.op("str q%d, [{table}, #%d]", r, 32*b+16*half)
		}
	}
	f.ops("add {row}, {row}, #16", "add {table}, {table}, #512", "sub {left}, {left}, #1", "cbnz {left}, "+label)
}

// lookUp32 reads such planes, whole, for the sixteen indices in {index}, and writes rows that lie stride bytes apart.
func lookUp32(f *file, label string, stride int, each func(b, r int)) {
	f.line("%s:", label)
	for b := range 16 {
		r := 24 + b%2*2
		f.op("ldp q%d, q%d, [{table}], #32", r, r+1)
		f.op("tbl %s, {v%d.16b, v%d.16b}, {index}.16b", v16(b), r, r+1)
		each(b, b)
	}
	for j, r := range transposed(f) {
		f.op("str q%d, [{row}, #%d]", r, stride*j)
	}
	f.ops("add {row}, {row}, #16", "sub {left}, {left}, #1", "cbnz {left}, "+label)
}

// enter saves the caller's registers, makes the frame and fills the rows. {flip} is all ones if K is n − k.
func (c *a64Comb) enter(f *file, symbol string) {
	_, negate := c.row(c.curve.Params().Gx, c.curve.Params().Gy)
	for _, b := range negate {
		c.pool = append(c.pool, [2]uint64{0x0101010101010101 * uint64(b), 0x0101010101010101 * uint64(b)})
	}
	bitsAt := len(c.pool) // for sixteen bits in a row from bit r of a byte on: their bytes, and their masks
	for r := range 8 {
		var bytes, masks [2]uint64
		for j := range 16 {
			bytes[j/8], masks[j/8] = bytes[j/8]|uint64((r+j)/8)<<(j%8*8), masks[j/8]|1<<((r+j)%8+j%8*8)
		}
		c.pool = append(c.pool, bytes, masks)
	}
	order, n := len(c.pool), c.curve.Params().N.Bits()
	c.pool = append(c.pool, inPairs(n)...)
	turn := len(c.pool)
	if c.turned {
		c.pool = append(c.pool, [2]uint64{1<<64 - 1, 1<<(8*(c.sets[0].columns-9)) - 1})
	}
	f.line("\t.p2align 6\n%s_from:\ntext fastp_text%d\n%[1]s:", symbol, c.curve.Params().BitSize)
	openFrame(f, symbol, c.frame())
	f.ops(fmt.Sprintf("add {mem}, sp, #%d", c.below), fmt.Sprintf("str x0, [{mem}, #%d]", c.kept+16), "address {pool}, L"+c.name+"_pool")
	f.note("K, and all ones in flip if it is n − k")
	k, top := xs(8, len(n)), c.digits()
	f.op("add {scalar}, {pool}, #%d", 16*order)
	oddScalar(f, k, "{scalar}")
	f.op("add {scalar}, {mem}, #%d", c.scalar)
	if above := append(k, "xzr")[top/64]; above == "xzr" {
		k = xs(8, len(n)+1)
		f.op("mov %s, #%#x", k[top/64], 1<<(top%64))
	} else {
		f.op("orr %s, %[1]s, #%#x", above, 1<<(top%64))
	}
	words(f, "st", append(k, zeros(3)...), "{scalar}", 0)
	f.note("the look-ups would leave K and n − k in these registers, where a signal finds it whole")
	forget(f, append(xs(8, len(n)), xs(17, len(n))...)...)
	for s, set := range c.sets {
		f.note("set %d: the lower teeth give the index, which is flipped with y if the top tooth is −1", s)
		for u := set.teeth - 1; u >= 0; u-- {
			at := set.lowest + set.columns*u + 1
			f.ops(fmt.Sprintf("ldur q24, [{scalar}, #%d]", at/8), fmt.Sprintf("ldp q25, q26, [{pool}, #%d]", 16*bitsAt+at%8*32),
				"tbl v24.16b, {v24.16b}, v25.16b", "cmtst v24.16b, v24.16b, v26.16b")
			switch u {
			case set.teeth - 1:
				f.op("not {minus}.16b, v24.16b")
			case set.teeth - 2:
				f.op("ushr v16.16b, v24.16b, #7")
			default:
				f.ops("add v16.16b, v16.16b, v16.16b", "sub v16.16b, v16.16b, v24.16b")
			}
		}
		f.op("eor v16.16b, v16.16b, {minus}.16b")
		if set.teeth == 8 { // seven bits
			f.ops("add v16.16b, v16.16b, v16.16b", "ushr v16.16b, v16.16b, #1")
		}
		if c.turned {
			f.ops(fmt.Sprintf("ldr q24, [{pool}, #%d]", 16*turn), "eor {minus}.16b, {minus}.16b, v24.16b")
		}
		f.ops("dup v24.16b, {w:flip}", "eor {minus}.16b, {minus}.16b, v24.16b",
			fmt.Sprintf("address {table}, L%s_table%d", c.name, s), fmt.Sprintf("add {row}, {scalar}, #%d", c.rows+16*c.pieces*s-c.scalar),
			fmt.Sprintf("bl L%s_look%d", c.name, 1<<(set.teeth-1)))
	}
}

// leave writes the look-ups, which lie before the label of the end, the return, shared code and the data.
func (c *a64Comb) leave(f *file, symbol string, shared func()) {
	for s, set := range c.sets {
		if !slices.ContainsFunc(c.sets[:s], func(other combSet) bool { return other.teeth == set.teeth }) {
			c.lookUp(f, 1<<(set.teeth-1))
		}
	}
	f.line("L%s_end:", c.name)
	closeFrame(f, c.frame())
	shared()
	f.line("%s_to:\ntext fastp_text_end%d\n\trodata\n\t.p2align 6\nL%s_pool:", symbol, c.curve.Params().BitSize, c.name)
	writePool(f, c.pool)
	for s := range c.sets {
		f.line("\t.p2align 6\nL%s_table%d:", c.name, s)
		for planes := c.table(s); len(planes) > 0; planes = planes[32:] {
			var w []string
			for i := 0; i < 32; i += 8 {
				w = append(w, fmt.Sprintf("%#016x", binary.LittleEndian.Uint64(planes[i:])))
			}
			f.line("\t.quad %s", strings.Join(w, ", "))
		}
	}
	f.line("\t.text")
}

// stackOf is the stack that c/routines.h names for a routine. The machine probes and clears by that figure.
func stackOf(symbol string) int {
	for _, r := range append(routines("ARM", 384), routines("ARM", 521)...) {
		if "L"+r.symbol == symbol {
			return r.stack
		}
	}
	panic("c/routines.h has no row for " + symbol)
}

// openFrame signs the return address, saves the caller's registers and makes a frame, and closeFrame undoes it and returns.
func openFrame(f *file, symbol string, bytes int) {
	require(bytes+160 <= stackOf(symbol), "c/routines.h names less stack")
	f.line("\t.cfi_startproc\n\thint #25\n\t.cfi_negate_ra_state")
	f.ops("sub sp, sp, #160")
	f.line("\t.cfi_def_cfa 31, 160")
	words(f, "st", xs(19, 12), "sp", 0)
	words(f, "st", keptVectors, "sp", 96)
	for i := range 20 {
		f.line("\t.cfi_offset %d, %d", 19+i+41*oneIf(i > 11), 8*i-160)
	}
	f.op("sub sp, sp, #%d, lsl #12", bytes>>12)
	f.line("\t.cfi_def_cfa 31, %d", bytes&^4095+160)
	f.op("sub sp, sp, #%d", bytes&4095)
	f.line("\t.cfi_def_cfa 31, %d", bytes+160)
}

func closeFrame(f *file, bytes int) {
	f.op("add sp, sp, #%d, lsl #12", bytes>>12)
	f.line("\t.cfi_def_cfa 31, %d", bytes&4095+160)
	f.op("add sp, sp, #%d", bytes&4095)
	f.line("\t.cfi_def_cfa 31, 160")
	words(f, "ld", xs(19, 12), "sp", 0)
	words(f, "ld", keptVectors, "sp", 96)
	f.op("add sp, sp, #160")
	f.line("\t.cfi_def_cfa 31, 0")
	for i := range 20 {
		f.line("\t.cfi_restore %d", 19+i+41*oneIf(i > 11))
	}
	f.line("\thint #29\n\t.cfi_negate_ra_state\n\tret\n\t.cfi_endproc")
}

// oddScalar loads the odd one of k, at x1, and n − k, with n at the given register. {flip} is all ones if it is n − k.
func oddScalar(f *file, k []string, n string) {
	other := xs(17, len(k))
	words(f, "ld", k, "x1", 0)
	words(f, "ld", other, n, 0)
	oddOf(f, k, other, other)
}

// oddOf does so in registers, with n − k in other.
func oddOf(f *file, k, n, other []string) {
	chain(f, "sub", other, n, k)
	f.ops("ands xzr, "+k[0]+", #1", "csinv {flip}, xzr, xzr, ne")
	for i := range k {
		f.op("csel %s, %[1]s, %s, ne", k[i], other[i])
	}
}

func forget(f *file, registers ...string) {
	for _, x := range registers {
		f.op("mov %s, xzr", x)
	}
}

// inPairs gives words as constants of sixteen bytes.
func inPairs(w []big.Word) (pool [][2]uint64) {
	for i := 0; i < len(w); i += 2 {
		pool = append(pool, [2]uint64{uint64(w[i]), uint64(append(w, 0)[i+1])})
	}
	return pool
}

func writePool(f *file, pool [][2]uint64) {
	for _, x := range pool {
		f.line("\t.quad %#x, %#x", x[0], x[1])
	}
}
