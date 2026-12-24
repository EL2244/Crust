package main

import "strings"

// callRoutinesA64 writes the unit for the routines of c/routines.h. They follow the
// C convention: f(R, k) and f(R, k, P), with k in words and coordinates in six words or nine limbs of 58 bits.
func callRoutinesA64(f *file) {
	const k, p, r = 0, 80, 80 + 27*8 // in scratch
	w, l := xs(6, 9), xs(15, 9)
	unit(f, "ok=x15 one=x16 field=x17 at=x26 left=x25 top=x5", "BASE and TIMES. The scalar, or 1 once a check has failed, and the point go to scratch in the routine's",
		"layout. The stack pointer goes ahead page by page, so that no frame steps over a guard page.")
	f.let("scratch", scratchAt, "base", code("BASE"), "p", p, "r", r, "slot", 8*layout("SLOT"), "choice", 8*layout("CHOICE"))
	asm(f, `
	Lroutine:
		add {at}, {mem}, #{scratch}
		ldr {ok}, [sp, #{frameOK}]
		mov {one}, #1
		cmp {ok}, #0`)
	words(f, "ld", w, "{a}", 0)
	for i, x := range w {
		f.op("csel %s, %[1]s, %s, ne", x, map[bool]string{true: "{one}", false: "xzr"}[i == 0])
	}
	words(f, "st", w, "{at}", k)
	f.op("cmp {code}, #%d", code("BASE"))
	asm(f, `
		b.eq Lroutine_call
		add {at}, {at}, #{p}
		mov {left}, #3
	Lroutine_in:`)
	words(f, "ld", w, "{b}", 0)
	f.ops("add {b}, {b}, #{slot}", "ldr {field}, [sp, #{frameField}]", "tbnz {field}, #0, Lroutine_in521")
	words(f, "st", w[:6], "{at}", 0)
	f.ops("add {at}, {at}, #48", "b Lroutine_in_next")
	f.line("Lroutine_in521:")
	for i := 8; i >= 0; i-- { // limb i begins at bit 58i = 64(i − 1) + 64 − 6i
		if i == 0 {
			f.op("and %s, %[1]s, #0x3ffffffffffffff", w[0])
			break
		}
		f.op("extr %s, %[1]s, %s, #%d", w[i], w[i-1], 64-6*i)
		f.op("and %s, %[1]s, #0x3ffffffffffffff", w[i])
	}
	words(f, "st", w, "{at}", 0)
	asm(f, `
		add {at}, {at}, #72
	Lroutine_in_next:
		sub {left}, {left}, #1
		cbnz {left}, Lroutine_in
	Lroutine_call:`)
	f.note("words of the scalar, from above and from CHECK")
	forget(f, "x6", "x7", "x8", "x13", "x14", "x19", "x20", "x21", "x22", "x23", "x24")
	asm(f, `
		ldr x9, [{mem}, #{choice}]
		lsr x10, x9, #56                // BASE finds its text in the place of tables, and loads so many KiB
		cmp x5, #{base}
		csel x10, x10, xzr, eq
		cbz x10, Lroutine_loaded
		ldr x12, [sp, #{frameTables}]
		lsl x10, x10, #2
	Lroutine_load:                      // Neoverse drops most of a long run of prefetches
		ldr x11, [x12]
		ldr x11, [x12, #64]
		ldr x11, [x12, #128]
		ldr x11, [x12, #192]
		add x12, x12, #256
		sub x10, x10, #1
		cbnz x10, Lroutine_load
	Lroutine_loaded:
		lsl {n}, {n}, #3
		lsr {n}, x9, {n}
		and {n}, {n}, #255
		ldr {field}, [sp, #{frameField}] // the routine has to fit the code and the curve
		and {field}, {field}, #1
		sub x5, x5, #{base}
		orr {n}, {n}, x5, lsl #8
		orr {n}, {n}, {field}, lsl #9
		add x1, {mem}, #{scratch}
		add x0, x1, #{r}
		add x2, x1, #{p}
		str xzr, [sp]                   // the low end of the frame may be untouched`)
	for _, x := range append(routines("ARM", 384), routines("ARM", 521)...) {
		call := func() {
			f.op("cmp {n}, #%d", x.number|(code(x.code)-code("BASE"))<<8|x.bits/521<<9)
			f.op("b.ne Lroutine_not%d", x.number)
			f.ops("adr x9, L"+x.symbol+"_from", "mov x10, #(L"+x.symbol+"_to - L"+x.symbol+"_from + 255) / 256", "bl Lroutine_ahead")
			for range x.stack/4080 + 1 {
				f.ops("sub sp, sp, #4080", "str xzr, [sp]")
			}
			f.ops("sub sp, x29, #{frameSize}", "bl L"+x.symbol)
			if strings.Contains(x.symbol, "sve") {
				f.note("pfalse p0.b to p2.b")
				f.ops(".inst 0x2518e400", ".inst 0x2518e401", ".inst 0x2518e402")
			}
			f.op("b Lroutine_back")
			f.line("Lroutine_not%d:", x.number)
		}
		if strings.Contains(x.symbol, "sve") {
			ifSVE(f, call)
		} else {
			call()
		}
	}
	asm(f, `
		b Lunknown
	Lroutine_ahead:                     // asks for the text of the routine, which a rare call finds in memory only
		prfm pldl2keep, [x9, #0]
		prfm pldl2keep, [x9, #64]
		prfm pldl2keep, [x9, #128]
		prfm pldl2keep, [x9, #192]
		add x9, x9, #256
		sub x10, x10, #1
		cbnz x10, Lroutine_ahead
		ret
	Lroutine_back:                      // loose coordinates become numbers below 2p
		ldur {op}, [{pc}, #-8]
		ubfx {d}, {op}, #16, #16
		add {d}, {mem}, {d}, lsl #3
		add {at}, {mem}, #{scratch}
		add {at}, {at}, #{r}
		mov {left}, #3
	Lroutine_out:
		ldr {n}, [sp, #{frameField}]
		tbnz {n}, #0, Lroutine_out521`)
	words(f, "ld", w[:6], "{at}", 0)
	words(f, "st", append(w[:6:6], zeros(3)...), "{d}", 0)
	f.ops("add {at}, {at}, #48", "b Lroutine_out_next")
	f.line("Lroutine_out521:")
	words(f, "ld", l, "{at}", 0)
	for i := range 8 { // limbs are below 2^62
		f.op("add %s, %[1]s, %s, lsr #58", l[i+1], l[i])
		f.op("and %s, %[1]s, #0x3ffffffffffffff", l[i])
	}
	f.op("lsr {top}, %s, #57", l[8])
	f.op("and %s, %[1]s, #0x1ffffffffffffff", l[8])
	for i := range 8 {
		f.op("lsr %s, %s, #%d", w[i], l[i], 6*i)
		f.op("orr %s, %[1]s, %s, lsl #%d", w[i], l[i+1], 58-6*i)
	}
	f.op("lsr %s, %s, #48", w[8], l[8])
	chain(f, "add", w, w, append([]string{"{top}"}, zeros(8)...)) // 2^521 = 1
	words(f, "st", w, "{d}", 0)
	asm(f, `
		add {at}, {at}, #72
	Lroutine_out_next:
		add {d}, {d}, #{slot}
		sub {left}, {left}, #1
		cbnz {left}, Lroutine_out
		b Lnext`)
}
