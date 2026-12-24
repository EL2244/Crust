package main

import (
	"fmt"
	"slices"
	"strings"
)

// turnRows has the text between calls as numbers of 16 bits: a kind in two bits, a number in three, and a place, in
// units of 16 bytes from sp. A sum begins in v0 to v4 as 2^number·p, or as zero for 6, and its terms are added or
// subtracted, shifted up by the number. It is stored as a right factor (rowBegin with 7) or as x or y of an entry
// (rowEnd with 6 or 7), or a leaf takes it (rowEnd with the number of the leaf, and four more places). A word has four
// numbers, or fewer and zeros; the places of a call have a word of their own, and beside the last the shift of the
// earlier product: 0 or 1 in bit 0, or bit 4 for 64. A word of zero is the end. sheet.write makes the rows where it would
// write text, and checks the same ranges. Without rows (nil) the methods do nothing.
type turnRows struct {
	lines []string
	now   []uint64
	kept  bool // an entry is stored, perhaps over an input
}

const rowSub, rowAdd, rowBegin, rowEnd = 0, 1, 2, 3

var leaves521 = strings.Fields("mm ms sm ss nm ns")

func (l *turnRows) add(kind, number, at int) {
	if l != nil {
		require((at-timesBelow)%16 == 0 && at >= timesBelow && at-timesBelow < 16<<11, "no such place")
		l.now = append(l.now, uint64(kind|number<<2|(at-timesBelow)/16<<5))
	}
}

// sum writes the terms of n but except, which are x, on 2^times·p. Read back, the numbers and later have to give y.
func (l *turnRows) sum(n, except *entry, times int, x []*fiveVectors, later [9]extent, y *fiveVectors) {
	if l == nil {
		return
	}
	defer l.gives(len(l.now), slices.DeleteFunc(slices.Clone(n.terms), func(t *entry) bool { return t == except }), x, later, y)
	require(times >= -1 && times < 6, "another multiple of p")
	l.add(rowBegin, (times+7)%7, timesBelow)
	for k, x := range n.terms {
		require(x.given == nil && (x.carried || x.a != nil) || x.given != nil && !l.kept, x.name+" is not stored as five vectors")
		for bit, c := 0, n.times[k]; bit < 5 && x != except; bit++ {
			if max(c, -c)>>bit&1 == 1 {
				require(x.at != timesBelow, "a term in the spare place")
				l.add(oneIf(c > 0), bit, x.at)
			}
		}
	}
}

func (l *turnRows) gives(from int, terms []*entry, x []*fiveVectors, r [9]extent, y *fiveVectors) {
	for _, c := range l.now[from:] {
		kind, number, at := int(c&3), int(c>>2&7), int(c>>5)*16+timesBelow
		for i := range r {
			if p := int64(mask58 >> (i / 8)); kind == rowBegin && number < 6 {
				r[i] = r[i].plus(between(p, p).up(number))
			} else if kind != rowBegin {
				term := x[slices.IndexFunc(terms, func(t *entry) bool { return t.at == at })].r[i].up(number)
				r[i] = r[i].plus([]extent{term.negated(), term}[kind])
			}
		}
	}
	for i := range r {
		require(r[i].inside(y.r[i]), "a row leaves the range of its sum")
	}
}

// entry stores x or y of an entry, and factor a sum that is not carried.
func (l *turnRows) entry(n *entry) {
	if l != nil {
		l.kept = true
		l.add(rowEnd, 6+strings.IndexByte("xy", n.name[0]), n.at)
	}
}

func (l *turnRows) factor(n *entry) {
	require(l == nil || strings.Trim(n.uses, "r") == "", n.name+" is not a right factor")
	l.add(rowBegin, 7, n.at)
}

// call has the arguments of leaf: x6, then x0, x2, x4 and x5, with the shift beside the last.
func (l *turnRows) call(kinds string, shift, out, a, b, to, from int, remark string) {
	if l != nil {
		l.add(rowEnd, slices.Index(leaves521, kinds), out)
		words := l.words()
		l.add(0, 0, a)
		l.add(0, 0, b)
		l.add(0, 0, to)
		l.add(shift&1, shift>>4, from) // 64 gives the number 4, which is bit 4
		l.lines = append(l.lines, words+", "+l.words()+" // "+remark)
	}
}

// words packs the numbers at hand, four to a word from its low end on.
func (l *turnRows) words() string {
	var text []string
	for four := range slices.Chunk(l.now, 4) {
		word := uint64(0)
		for k, x := range four {
			word |= x << (16 * k)
		}
		text = append(text, fmt.Sprintf("%#x", word))
	}
	l.now = nil
	return strings.Join(text, ", ")
}

func (l *turnRows) write(f *file) {
	for _, line := range append(l.lines, l.words()+", 0x0") {
		f.op(".quad %s", strings.TrimPrefix(line, ", "))
	}
}

// runTurns follows the rows of the table. They are constants, so its branches and addresses are the same in every run.
func runTurns(f *file) {
	each := func(format string) {
		for r := range 5 {
			f.op(format, r, r+5)
		}
	}
	f.ops("address x1, Ltimes521_rows", "b Ltimes521_word")
	asm(f, `
	Ltimes521_row:
		lsr x3, x3, #16
		cbnz x3, Ltimes521_number
	Ltimes521_word:
		ldr x3, [x1], #8
		cbz x3, Ltimes521_done
	Ltimes521_number:
		ubfx x7, x3, #5, #11
		add x7, sp, x7, uxtx #4
		ubfx x8, x3, #2, #3
		tbnz w3, #1, Ltimes521_other
		dup v16.2d, x8
		ldp q5, q6, [x7]
		ldp q7, q8, [x7, #32]
		ldr q9, [x7, #64]`)
	each("ushl v%[2]d.2d, v%[2]d.2d, v16.2d")
	f.op("tbz w3, #0, Ltimes521_minus")
	each("add v%d.2d, v%[1]d.2d, v%d.2d")
	f.op("b Ltimes521_row")
	f.line("Ltimes521_minus:")
	each("sub v%d.2d, v%[1]d.2d, v%d.2d")
	asm(f, `
		b Ltimes521_row
	Ltimes521_other:
		cmp x8, #6
		tbnz w3, #0, Ltimes521_last
		b.hi Ltimes521_factor
		mov x9, #64
		csel x8, x9, x8, eq
		dup v16.2d, x8
		ushl v0.2d, v27.2d, v16.2d
		ushl v2.2d, v28.2d, v16.2d
		mov v1.16b, v0.16b
		mov v3.16b, v0.16b
		mov v4.16b, v0.16b
		b Ltimes521_row
	Ltimes521_factor:`)
	each("shl v%[2]d.2d, v%[1]d.2d, #3")
	asm(f, `
		stp q5, q6, [x7, #80]
		stp q7, q8, [x7, #112]
		str q9, [x7, #144]
		b Ltimes521_row
	Ltimes521_last:
		b.lo Ltimes521_call
		and x8, x8, #1
		add x9, x7, x8, lsl #6
		add x7, x7, x8, lsl #3
		stp q0, q1, [x9]
		stp q2, q3, [x9, #32]
		str d4, [x7, #128]
		b Ltimes521_row
	Ltimes521_call:
		mov x6, x7
		ldr x9, [x1], #8`)
	f.op("str x1, [{mem}, #%d]", timesR+8)
	for k, r := range []string{"x0", "x2", "x4", "x5"} {
		f.ops(fmt.Sprintf("ubfx %s, x9, #%d, #11", r, 16*k+5), fmt.Sprintf("add %s, sp, %[1]s, uxtx #4", r))
	}
	f.ops("ubfx x10, x9, #48, #1", "ubfx x9, x9, #52, #1", "orr x9, x10, x9, lsl #6", "dup v26.16b, w9")
	f.note("A rare call finds the text in memory only: each call asks for rows to come, and for text behind the table.")
	f.ops("prfm pldl2keep, [x1, #192]", "address x9, Ltimes521_rows", "sub x9, x1, x9", "lsl x9, x9, #3", fmt.Sprintf("mov x10, #%d", timesText-256),
		"cmp x9, x10", "csel x9, x9, x10, lo", "adr x10, Ltimes521_planes", "add x9, x9, x10")
	for k := range 4 {
		f.op("prfm pldl2keep, [x9, #%d]", 64*k)
	}
	f.ops("tbnz w8, #2, Ltimes521_call4", "tbnz w8, #1, Ltimes521_call2")
	for k, kinds := range leaves521 {
		if f.line("Ltimes521_call%d:", k); k%2 == 0 {
			f.op("tbnz w8, #0, Ltimes521_call%d", k+1)
		}
		f.ops("bl Lleaf521_"+kinds, "b Ltimes521_called")
	}
	f.line("Ltimes521_called:")
	f.ops(fmt.Sprintf("ldr x1, [{mem}, #%d]", timesR+8), "b Ltimes521_word")
	f.line("Ltimes521_done:")
}
