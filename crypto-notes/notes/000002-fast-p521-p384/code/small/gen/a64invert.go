package main

// invertLimbs is the number of limbs of INVERT, for both curves: nine words of 60 bits in halves.
const invertLimbs, firstLimbA64 = 18, 8

func invertA64(f *file) {
	unit(f, "u=x5 v=x6 q=x7 r=x8 f=x9 g=x10 inv=x12 x=x13 y=x14 s=x15 half=x16 c=x17 t=x26 "+
		"limbs=x19 m=x20 at=x21 atm=x22 slots=x23 above=x21 next=x22 ratio=x23 ahead=x24 left=x26 stride=x3 groups=x25 "+
		"uq=v26.2s vr=v27.2s jk=v28.2s least=v29.2s any=v0.16b veil=v31.16b odds=0x5555555555555555 mask=0x3fffffff one=0x40000000",
		"INVERT gives the result of fastp_inverse in modulus.c by the steps of gen/invert52.go, which has the rule and the count:",
		"34 or 46 groups of 30. It updates in limbs of 30 bits, with f, g, d, e side by side in v8 to v25, while the next group",
		"runs (chapter 7). So the first update is the identity, and the last two groups of steps are idle. They begin as",
		"(m, a, 0, 2·start), the last in limbs of 31 bits. An update adds at most m to |d| and |e|, which stay below 64m for up",
		"to 27 passes; so the end adds 64m and divides by 128. There are 14 limbs for n = 7, and else 18. Limb i of the sums",
		"goes to place i − 1, which divides by 2^30.",
		"\n * After i steps x = f + v·2^(61−i) and y/4 or, for odd i, y/2 is g + r·2^(61−i), with |f|, |g| < 2^30 and |v|, |r| ≤ 2^i.",
		"r is odd, so y fits a word, and rounding at bit 31 gives v and r in the end. Both values that y may take are made",
		"before the parity is known. Before a step 0 modulo 3, t is minus the counter. It is the counter after a swap there, and",
		"after one in the next step too, since the counter is then as before, or zero. Between these steps the counter is in c.",
		"\n * With u·f ≡ −v·g modulo 2^30, the next low limb of f is x + v·next, and likewise for g, so the steps go on before",
		"u and q are known. TestInvertA64 follows the text: the sums of an update, the end, and the steps beside plain ones.",
		"On the way in, limbs pass through the scratch. They are often small, so every other bit is flipped there, and they",
		"pass for no address (see digit in machine.h).")
	f.let("leftAt", frameAhead+16)
	w := xs(5, 9)
	asm(f, `
	LINVERT:
		ubfx {d}, {op}, #16, #11
		add {d}, {mem}, {d}, lsl #3
		ubfx {groups}, {op}, #27, #5    // (9·passes + 8)/4
		add {groups}, {groups}, {groups}, lsl #3
		add {groups}, {groups}, #8
		lsr {groups}, {groups}, #2
		ldr {left}, [sp, #{leftAt}]
		sub {left}, {left}, #6          // for the two updates behind the count
		mov {ahead}, #768              // the step, until the split is done: three pieces a group, or as many as keep all groups within the code
		add {f}, {groups}, {groups}, lsl #1
		cmp {left}, {f}
		mov {f}, #512
		csel {ahead}, {ahead}, {f}, ge
		cmp {left}, {groups}, lsl #1
		mov {f}, #256
		csel {ahead}, {ahead}, {f}, ge
		cmp {left}, {groups}
		csel {ahead}, {ahead}, xzr, ge`)
	f.note("a in limbs of 60 bits, like the slots of m; the four bits above each are dropped below")
	words(f, "ld", w, "{a}", 0)
	for i := 8; i > 0; i-- {
		f.op("extr %s, %s, %s, #%d", w[i], w[60*i/64+1], w[60*i/64], 60*i%64)
	}
	for i := range 9 {
		f.op("eor %s, %[1]s, #{odds}", w[i])
	}
	f.op("movi {veil}, #0x55")
	f.op("add {a}, {mem}, #{work}")
	words(f, "st", w, "{a}", 0)
	f.op("add {limbs}, {mem}, #%d", scratchAt+16)
	f.op("add {m}, {limbs}, #%d", 16*invertLimbs)
	f.ops("mov {at}, {limbs}", "mov {atm}, {m}", "mov {slots}, {b}")
	f.note("two limbs from each of f = m, g = a, e = start and m, in x9 to x12; d is zero")
	f.line("LINVERT_split:")
	f.op("ldr x9, [{slots}, #%d]", slot)
	f.op("ldr x10, [{a}], #8")
	f.op("eor x10, x10, #{odds}")
	f.op("ldr x11, [{slots}, #%d]", 3*slot)
	f.op("ldr x12, [{slots}, #%d]", slot)
	f.ops("add {slots}, {slots}, #8", "add x11, x11, x11")
	for i := 9; i < 13; i++ {
		f.op("and w%d, w%d, #{mask}", i+4, i)
		f.op("asr x%d, x%[1]d, #30", i)
	}
	asm(f, `
		and w10, w10, #{mask}
		orr x13, x13, x14, lsl #32
		mov w9, w9
		orr x9, x9, x10, lsl #32
		lsl x15, x15, #32
		lsl x11, x11, #32
		eor x13, x13, #{odds}
		eor x15, x15, #{odds}
		eor x9, x9, #{odds}
		eor x11, x11, #{odds}
		stp x13, x15, [{at}]
		stp x9, x11, [{at}, #16]
		stp w16, w12, [{atm}], #8
		add {at}, {at}, #32
		cmp {at}, {m}
		b.ne LINVERT_split
		ldr d30, [{b}, #72]             // −1/m`)
	for i := range invertLimbs {
		f.op("ldr q%d, [{limbs}, #%d]", firstLimbA64+i, 16*i)
		f.op("eor %s, %[1]s, {veil}", v16(firstLimbA64+i))
	}
	asm(f, `
		movi {least}, #0                // the least multiple of m that an update adds
		mov {u}, #{one}                 // the identity, times 2^30
		mov {v}, #0
		mov {q}, #0
		mov {r}, {u}
		mov {t}, #0                     // the counter
		mov {stride}, {ahead}
		ldr {ahead}, [sp, #{frameAhead}] // verification begins here, and asks for its code as SCAN does
		umov {w:x}, v8.s[0]             // f and 4g
		umov {w:y}, v8.s[1]
		lsl {y}, {y}, #2
	LINVERT_group:
		mov {f}, {x}
		lsr {g}, {y}, #2
		dup {uq}, {w:u}                 // (u, q), (v, r), and j, k in [least, least + 2^30) that make j·m, k·m clear the low limb
		dup {vr}, {w:v}
		ins v26.s[1], {w:q}
		ins v27.s[1], {w:r}
		mul {jk}, {uq}, v8.s[2]
		mla {jk}, {vr}, v8.s[3]
		mul {jk}, {jk}, v30.s[0]
		sub {jk}, {jk}, {least}
		bic {jk}, #0xc0, lsl #24
		add {jk}, {jk}, {least}
		add {inv}, {f}, {f}, lsl #1
		eor {inv}, {inv}, #2
		mov {c}, #2
		orr {half}, {g}, #0x2000000000000000`)
	for range 3 { // 1/f modulo 2^40 from 3f xor 2, as in divsteps; c holds the 2 of 2 − f·inv
		f.ops("msub {s}, {f}, {inv}, {c}", "mul {inv}, {inv}, {s}")
	}
	step := func(k int) {
		f.let("sum", []string{"sub", "sub", "add"}[k%3], "swap", []string{"le", "ge", "ge"}[k%3])
		if k%2 == 0 {
			f.op("tst {y}, #4")
			if k > 0 {
				f.op("asr {half}, {y}, #2")
			}
			f.ops("{sum} {s}, {half}, {x}", "csel {y}, {s}, {half}, ne")
		} else {
			f.ops("tst {y}, #2", "{sum} {s}, {y}, {x}, lsl #1", "asr {half}, {y}, #1", "csel {y}, {s}, {y}, ne")
		}
		f.op([]string{"ccmp {t}, #0, #0, ne", "ccmp {c}, #0, #8, ne", "ccmp {c}, #0, #8, ne"}[k%3])
		f.op("csel {x}, {half}, {x}, {swap}")
		f.op([]string{"csneg {c}, {t}, {t}, le", "csinc {c}, {t}, {c}, ge", "csinv {t}, {c}, {c}, ge"}[k%3])
	}
	sums := func(i int) int { return 2 + 2*(i%3) } // for f, g, and behind it for d, e
	cut := func(i int) { f.op("uzp1 %s, %s, %s", v4(firstLimbA64+i), v4(sums(i+1)), v4(sums(i+1)+1)) }
	limb := func(i int) {
		ofM := []int{1, 31}[i/4%2]
		if i%4 == 0 {
			f.op("ldr q%d, [{m}, #%d] // four limbs of m", ofM, 4*i)
		}
		f.let("fg", sums(i), "de", sums(i)+1, "at", firstLimbA64+i)
		f.ops("smull v{fg}.2d, {uq}, v{at}.s[0]", "smull v{de}.2d, {uq}, v{at}.s[2]", "smlal v{fg}.2d, {vr}, v{at}.s[1]",
			"smlal v{de}.2d, {vr}, v{at}.s[3]")
		f.op("smlal v{de}.2d, {jk}, v%d.s[%d]", ofM, i%4)
		if i > 0 {
			f.op("ssra v{fg}.2d, %s, #30", v2(sums(i-1)))
			f.op("ssra v{de}.2d, %s, #30", v2(sums(i-1)+1))
			cut(i - 1)
			f.op("bic %s, #0xc0, lsl #24", v4(firstLimbA64+i-1))
		}
	}
	top := func(i int) {
		f.note("the top limbs keep their signs")
		for k := range 2 {
			f.op("sshr %s, %s, #30", v2(sums(i+1)+k), v2(sums(i)+k))
		}
		cut(i)
	}
	const short, split = 14, 24 // the limbs for n = 7, and the steps among which they lie
	f.line("LINVERT_steps:")
	for i, k := 0, 0; i < split; i++ {
		step(i)
		if i%2 == 0 {
			f.op("prfm pldl2keep, [{ahead}, #%d]", 32*i)
		}
		for ; k < short && k*split <= i*short; k++ {
			if limb(k); k == 2 {
				f.note("next = g' − f'·g/f, for the limbs f' and g' above f and g")
				f.ops("umov {w:above}, v9.s[0]", "umov {w:next}, v9.s[1]", "mul {w:ratio}, {w:g}, {w:inv}",
					"msub {w:next}, {w:ratio}, {w:above}, {w:next}", "lsl {w:above}, {w:next}, #2")
			}
		}
	}
	f.op("add {ahead}, {ahead}, {stride}")
	f.op("tbnz {op}, #11, LINVERT_long // bit 3 of n")
	top(short - 1)
	f.op("b LINVERT_rest")
	f.line("LINVERT_long:")
	for k := short; k < invertLimbs; k++ {
		limb(k)
	}
	top(invertLimbs - 1)
	f.line("LINVERT_rest:")
	for i := split; i < 30; i++ {
		step(i)
	}
	asm(f, `
		mov {s}, #{one}                 // the end of the steps
		add {v}, {s}, {x}
		add {r}, {y}, {s}, lsl #2
		lsl {u}, {x}, #30
		lsl {q}, {y}, #28
		asr {v}, {v}, #31
		asr {r}, {r}, #33
		madd {w:x}, {w:v}, {w:next}, {w:x} // the low limbs of f and 4g after the update to come
		madd {w:y}, {w:r}, {w:above}, {w:y}
		and {x}, {x}, #{mask}
		msub {u}, {v}, {g}, {u}
		msub {q}, {r}, {g}, {q}
		mul {u}, {u}, {inv}
		mul {q}, {q}, {inv}
		subs {groups}, {groups}, #1
		b.mi LINVERT_words
		b.eq LINVERT_last
		tbz {op}, #12, LINVERT_group    // bit 4 of n says that a is public: then stop when g is zero
		orr {any}, v8.16b, v9.16b`)
	for i := 2; i < invertLimbs; i++ {
		f.op("orr {any}, {any}, %s", v16(firstLimbA64+i))
	}
	asm(f, `
		umov w9, v0.s[1]
		cbnz w9, LINVERT_group
	LINVERT_last:                       // one more update: d = (±2^23·d + j·m)/2^30 = (f·d + (j/2^23)·m)/128
		umov w9, v8.s[0]
		tst w9, #2                      // f is ±1 unless d is zero, and bit 1 has its sign
		movi {least}, #0x20, lsl #24    // 2^29, so 64 ≤ j/2^23 < 192, and with |d| < 64m the result is in [0, 2m)
		mov {u}, #0x800000
		csneg {u}, {u}, {u}, eq
		mov {v}, #0
		mov {q}, #0
		mov {r}, #0
		mov {groups}, #0
		b LINVERT_group
	LINVERT_words:                      // d in limbs of 60 bits, then in words`)
	for i := range invertLimbs / 2 {
		f.op("umov w%d, v%d.s[2]", 5+i, firstLimbA64+2*i)
		f.op("umov w14, v%d.s[2]", firstLimbA64+2*i+1)
		f.op("orr %s, %[1]s, x14, lsl #30", w[i])
	}
	pack(f, w, 60)
	f.op("b Lreduce")
}

// pack turns nine limbs of width bits into words: word i has the rest of limb i and the start of limb i + 1.
func pack(f *file, w []string, width int) {
	for i := range 8 {
		f.op("lsr %s, %[1]s, #%d", w[i], (64-width)*i)
		f.op("orr %s, %[1]s, %s, lsl #%d", w[i], w[i+1], width-(64-width)*i)
	}
	f.op("lsr %s, %[1]s, #%d", w[8], (64-width)*8)
}
