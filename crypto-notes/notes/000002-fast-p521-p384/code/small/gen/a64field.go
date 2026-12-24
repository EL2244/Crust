package main

import "fmt"

func v4(i int) string  { return fmt.Sprintf("v%d.4s", i) }
func v2(i int) string  { return fmt.Sprintf("v%d.2d", i) }
func v16(i int) string { return fmt.Sprintf("v%d.16b", i) }

// each writes a unit that runs body on the n elements at d, a and b. The body moves the pointers.
func each(f *file, name, field string, body func()) {
	f.line("L%s%s:", name, field)
	body()
	f.op("sub {n}, {n}, #1")
	f.op("cbnz {n}, L%s%s", name, field)
	f.op("b Lnext%s", field)
}

// vectors loads or stores an element of size words as v[r], v[r+1], …, two words each, and moves the pointer by step bytes.
func vectors(f *file, how string, r, size int, base string, step int) {
	f.op("%sp q%d, q%d, [%s]", how, r, r+1, base)
	if size == 6 {
		f.op("%sr q%d, [%s, #32]", how, r+2, base)
	} else {
		f.op("%sp q%d, q%d, [%s, #32]", how, r+2, r+3, base)
	}
	if size == 9 {
		f.op("%sr d%d, [%s, #64]", how, r+4, base)
	}
	if step > 0 {
		f.op("add %s, %[1]s, #%d", base, step)
	}
}

// cutLimb sets to to limb i, of the width given, of the words w.
func cutLimb(f *file, to string, w []string, width, i int) {
	if at := width * i; at%64 > 64-width {
		f.op("extr %s, %s, %s, #%d", to, w[at/64+1], w[at/64], at%64)
		f.op("and %s, %[1]s, #%#x", to, 1<<width-1)
	} else {
		f.op("ubfx %s, %s, #%d, #%d", to, w[at/64], at%64, width)
	}
}

// negateLanes negates the signed limbs of the element at a under the mask, and moves a on.
func negateLanes(f *file, words int) {
	f.op("dup v5.2d, {mask}")
	vectors(f, "ld", 0, words, "{a}", 0)
	for i := range (words + 1) / 2 {
		f.op("eor %s, %[1]s, v5.16b", v16(i))
		f.op("sub %s, %[1]s, v5.4s", v4(i))
	}
	vectors(f, "st", 0, words, "{a}", 8*words)
}

// openLanes is PLUS and MINUS on limbs of 32 bits.
func openLanes(f *file, field string, size int) {
	unit(f, "field="+field, "PLUS and MINUS, limb by limb.")
	f.line("LPLUS%s:", field)
	f.ops(fmt.Sprintf("cmp {code}, #%d", code("PLUS")), "b.ne Lminus{field}")
	for _, op := range [][2]string{{"plus", "add"}, {"minus", "sub"}} {
		each(f, op[0], field, func() {
			vectors(f, "ld", 0, size, "{a}", 8*size)
			vectors(f, "ld", 16, size, "{b}", 8*size)
			for i := range (size + 1) / 2 {
				f.op("%s %s, %[2]s, %s", op[1], v4(i), v4(16+i))
			}
			vectors(f, "st", 0, size, "{d}", 8*size)
		})
	}
}

func moves(f *file, field string, size int) {
	unit(f, "turns=x5", "MOV and FILL: copy in words.h. In FILL, &b − mem is b in bytes.")
	each(f, "MOV", field, func() {
		vectors(f, "ld", 0, size, "{a}", 8*size)
		vectors(f, "st", 0, size, "{d}", 8*size)
	})
	f.line("LFILL%s:", field)
	f.ops("ldr {turns}, [sp, #{frameTurns}]", "sub {b}, {b}, {mem}", "madd {a}, {b}, {turns}, {a}")
	vectors(f, "ld", 0, size, "{a}", 0)
	each(f, "fill", field, func() { vectors(f, "st", 0, size, "{d}", 8*size) })
}

// scanA64 takes from the field how to negate the element at a under the mask x5, and to move a on.
func scanA64(f *file, field string, size int, negate func()) {
	names := "field=" + field + " word=x5 mask=x5 from=x6 to=x7 t=x8 table=x21 groups=x26 digits=x2 "
	unit(f, names, "SCAN: look_up in words.h, for four digits at a time. A table has all first coordinates, then all second",
		"ones (words.h, neon.c), so the second call goes on where the first has stopped. x1 then walks the second",
		"coordinates up to x7, and each is negated under the low bit of its digit.")
	asm(f, `
	LSCAN{field}:
		ldr {word}, [{pc}], #8
		ldr {from}, [sp, #{frameTables}]
		add {table}, {from}, {w:word}, uxtw #3
		lsr {groups}, {word}, #35       // an eighth of the entries
		lsr {digits}, {op}, #48
		add {digits}, {mem}, {digits}, lsl #1
		add {digits}, {digits}, #{digitsAt}
	Lscan{field}_four:
		mov {from}, {table}
		mov {to}, {d}
		bl Lscan{field}
		mov {d}, {to}
		mov {to}, {a}
		bl Lscan{field}
	Lscan{field}_negate:
		ldr b31, [{digits}], #2
		umov {w:mask}, v31.b[0]
		sbfx {mask}, {mask}, #0, #1`)
	negate()
	asm(f, `
		sub {n}, {n}, #1
		cbz {n}, Lnext{field}
		cmp {a}, {to}
		b.lo Lscan{field}_negate
		b Lscan{field}_four`)

	unit(f, names+"ahead=x9 shared=x10 left=x11 leftAt="+fmt.Sprint(frameAhead+16)+" index=v20.4h group=v24.16b within=v25.16b select=v26.16b step=v27.16b",
		"Looks up four entries in one pass over the groups at x6, and stores at most n of them at x7 (chapter 5).",
		"A group has eight entries, by halves of words, so two registers hold one half of each entry of a group, and tbl",
		"copies the wanted halves from them, for all four digits. It gives zero where an index byte is 32 or more, as in",
		"all groups but the wanted one. Up to 256 entries (tested: 64, the most in use); the registers from v0 on collect the halves.",
		"It leaves x6 behind the groups and x7 behind its stores, and changes x8 to x11 and the vector registers.")
	asm(f, `
	Lscan{field}:
		ldp {ahead}, {shared}, [sp, #{frameAhead}] // look-ups come first in a call, and ask for its code: cores drop requests in a row
		prfm pldl2keep, [{shared}]
		ldr {left}, [sp, #{leftAt}]
		subs {left}, {left}, {groups}
		str {left}, [sp, #{leftAt}]
		cset {left}, ge
		lsl {left}, {left}, #8          // the step: none at the end of the code
		ldr d20, [{digits}]
		ushr {index}, {index}, #1       // without the sign; the tag falls in the high byte, which is not used
		mov {w:t}, #0x02020202
		lsl {t}, {t}, #32
		dup v21.2d, {t}
		movi v22.16b, #4
		ins v22.d[0], xzr
		add v21.16b, v21.16b, v22.16b
		tbl {group}, {v20.16b}, v21.16b // the low byte of each index, four times
		mov {w:t}, #0x0100
		movk {w:t}, #0x0302, lsl #16
		dup v21.4s, {w:t}
		shl {within}, {group}, #5
		ushr {within}, {within}, #3
		orr {within}, {within}, v21.16b // the bytes of the entry within a half of a group
		ushr {group}, {group}, #3`)
	for k := range 2 * size {
		f.op("movi %s, #0", v16(k))
	}
	f.ops("prfm pldl2keep, [{shared}, #64]", "movi {step}, #1", "mov {t}, {groups}")
	f.note("v24 counts the groups down, and passes zero once in up to 32 turns")
	asm(f, `
	Lscan{field}_group:
		cmtst {select}, {group}, {group} // all ones unless the group has come down to zero
		orr {select}, {select}, {within}
		sub {group}, {group}, {step}`)
	for k := range 2 * size {
		r := 20 + 8*(k%2)
		f.op("ldp q%d, q%d, [{from}], #32", r, r+1)
		f.op("tbl %s, {%s, %s}, {select}", v16(r+2), v16(r), v16(r+1))
		f.op("orr %s, %[1]s, %s", v16(k), v16(r+2))
		if k%3 == 0 && k < 12 {
			f.op("prfm pldl2keep, [{ahead}, #%d]", 64*k/3)
		}
	}
	f.ops("add {ahead}, {ahead}, {left}", "sub {t}, {t}, #1")
	f.op("cbnz {t}, Lscan%s_group", field)
	f.ops("prfm pldl2keep, [{shared}, #128]", "add {shared}, {shared}, #192", "stp {ahead}, {shared}, [sp, #{frameAhead}]")
	f.note("halves to words: those of the digits 0 and 1 in even registers, 2 and 3 in odd ones")
	for k := range size {
		f.op("zip1 v20.4s, %s, %s", v4(2*k), v4(2*k+1))
		f.op("zip2 %s, %s, %[1]s", v4(2*k+1), v4(2*k))
		f.op("mov %s, v20.16b", v16(2*k))
	}
	for i := range 4 {
		if i > 0 {
			f.op("cmp {n}, #%d", i)
			f.op("b.eq Lscan%s_done", field)
		}
		for k := range size {
			f.op("st1 {v%d.d}[%d], [{to}], #8", 2*k+i/2, i%2)
		}
	}
	f.line("Lscan%s_done:", field)
	f.op("ret")
}
