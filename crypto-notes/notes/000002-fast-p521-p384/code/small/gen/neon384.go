package main

// What the fields on limbs of 48 bits share.

const none = 31 // v31 is zero

// shifted sets the register to to the lanes of (lo, hi) moved up by the number of bytes.
func shifted(f *file, to, lo, hi, bytes int) {
	f.op("ext %s, %s, %s, #%d", v16(to), v16(lo), v16(hi), 16-bytes)
}

// timesX sets n + 1 registers from to on to x times the n from r on.
func timesX(f *file, to, r, n, bytes int) {
	shifted(f, to, none, r, bytes)
	for i := 1; i < n; i++ {
		shifted(f, to+i, r+i-1, r+i, bytes)
	}
	shifted(f, to+n, r+n-1, none, bytes)
}

func field384NEON(f *file) {
	w := xs(5, 9)
	unit(f, "c=x14", "The end of GET on limbs of 48 bits adds 4p, carries to r + c·2^384 with c < 8, and reduces r + c·(2^384 − p).",
		"At Lget384, x5 to x12 have eight signed words at the bits 48i, of a value below 3p in size. The fields enter there, with",
		"words below 2^49 in size.")
	f.line("Lget384:")
	f.ops("bl Ljoin384", "mov "+w[7]+", #0", "mov "+w[8]+", #0")
	f.ops("mov {b}, {mem}", "b Lreduce") // p is in the first slot
	f.line("Ljoin384:")
	join384(f)
	f.op("ret")
}

func join384(f *file) {
	w := xs(5, 9)
	f.op("mov {c}, #%#x", 4<<48)
	f.op("add %s, %[1]s, {c}", w[7])
	f.op("mov {c}, #-4")
	for pass := range 2 {
		f.note("%s", []string{"4p is 4·2^384, added above, and c·(2^384 − p) for c = −4", "c·(2^384 − p) for the carry c"}[pass])
		f.op("add %s, %[1]s, {c}", w[0])
		f.op("sub %s, %[1]s, {c}, lsl #32", w[0])
		f.op("add %s, %[1]s, {c}", w[2])
		f.op("add %s, %[1]s, {c}, lsl #32", w[2])
		for i := range 7 {
			f.op("add %s, %[1]s, %s, asr #48", w[i+1], w[i])
			f.op("and %s, %[1]s, #%#x", w[i], 1<<48-1)
		}
		if pass == 0 {
			f.op("lsr {c}, %s, #48", w[7])
			f.op("and %s, %[1]s, #%#x", w[7], 1<<48-1)
		}
	}
	f.note("three words of 64 bits from four of 48; x11 gets what lies above 384 bits")
	for i := range 7 {
		from, by := i+i/3, 16*(i%3)
		f.op("lsr %s, %s, #%d", w[i], w[min(from, 7)], by+48*(i/6))
		if i < 6 {
			f.op("orr %s, %[1]s, %s, lsl #%d", w[i], w[from+1], 48-by)
		}
	}
}
