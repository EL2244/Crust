//go:build !purego

package fastp

import (
	"unsafe"

	"golang.org/x/sys/cpu"
)

// _asm writes ifma_amd64.s, with the layout of planes.go built in: go generate -C _asm

// The compiler emits no vector code, and the experimental simd packages have no IFMA. README.md has the gain.
//
// On some of Intel's cores the time of a multiply-add follows its operands while flags of MXCSR are clear (chapter 13).
// The units that multiply set them and leave them set on the thread. Go's ABI calls them callee-save, but any inexact
// division sets one for good, and Go never reads them; C's ABI has them volatile. To restore them would take fences in
// each call, or a lock on the thread, which can exhaust threads.
func useIFMA() {
	if x := &cpu.X86; x.HasAVX && x.HasAVX2 && x.HasBMI1 && x.HasBMI2 && x.HasAVX512F && x.HasAVX512BW && x.HasAVX512DQ && x.HasAVX512VL &&
		x.HasAVX512IFMA && x.HasAVX512VBMI2 {
		f384, f521, public, secret := ifmaFormats(cpuModel())
		placeSums = secret.pace.mul >= drained // on Zen 4
		configs384 = append(configs384, config{name: "ifma", newField: f384.newField, units: true})
		configs521 = append(configs521, config{name: "ifma", newField: f521.newField, units: true,
			public: public.newField, secret: secret.newField})
	}
}

// ifmaFormats suits the units to a processor, which CPUID names by vendor, family and model. On Intel's cores dense vector
// multiplications lower the clock frequency for milliseconds, and so slow the work that follows a call (chapter 11).
// Fences keep them apart, as few as calls with other work between them allow; the benchmark VerifySpaced times such
// calls. Registers of 512 bits serve where they leave the frequency alone. The settings were chosen by timing on
// Sapphire, Emerald and Granite Rapids, Zen 4 and Zen 5. Other cores of Intel's, Ice Lake among them, are treated like
// Emerald Rapids, and a Zen shown under a lower family like Zen 4. public and secret serve P-521 with kept tables.
func ifmaFormats(vendor, model uint32) (f384, f521, public, secret format) {
	const sapphireRapids, graniteRapids, family19h, family1Ah = 0x806f, 0xa06d, 0xa0000, 0xb0000 // no core of Intel's has so high a family
	if vendor == authenticAMD {
		model = max(model, family19h<<4)
	}
	f384, f521 = *format384, *format521
	f384.units = units{mul384, nil, sum384, move384, scan384, double384, steps384}
	f521.units = units{mul521, nil, sum521, move521, scan521, double521, steps521}
	f384.pace, f521.pace = pace{never, never, never}, pace{never, everyFourthTurn, never}
	amd := model>>4 >= family19h
	if amd {
		f521.pace.double = never
	}
	if amd || model>>4 == graniteRapids {
		f384.wide, f521.wide = wide384, wide521
	}
	if model>>4 == sapphireRapids {
		f384.pace, f521.pace = pace{never, everySecondTurn, everySecondTurn}, pace{always, always, always}
	}
	// With kept tables the products of P-521 come in long runs, which lower the frequency while the core's other thread is
	// busy. On Granite Rapids those for secret scalars do not.
	public, secret = f521, f521
	if !amd {
		public.pace.mul = always
	}
	if f521.wide == nil {
		secret.pace.mul = always
	}
	if amd && model>>4 < family1Ah { // Zen 4
		f521.pace = pace{never | drained, never | drained, never | drained}
		secret = f521
	}
	return f384, f521, public, secret
}

// layoutCheck compiles only with the numbers built into ifma_amd64.s and avx2_amd64.s. For others, mend it and run the generator.
const layoutCheck = -uint((lanes ^ 4) | (stride ^ 1032) | (spills ^ 200) | (unsafe.Sizeof(space{}) ^ 12*8*1032) |
	(unsafe.Offsetof(division{}.m) ^ 384) | (unsafe.Offsetof(division{}.matrix) ^ 768) | (unsafe.Offsetof(division{}.inv) ^ 832) |
	(scratchPlane ^ 10) | (scratchWords ^ 272) | (unsafe.Sizeof(division30{}) ^ 1344) |
	(unsafe.Offsetof(division30{}.x) ^ 32) | (unsafe.Offsetof(division30{}.m) ^ 640) |
	(unsafe.Offsetof(division30{}.matrix) ^ 1248) | (unsafe.Offsetof(division30{}.inv) ^ 1312))

// The units of planes work on runs of n ≥ 0 elements from d, a and b on, and read up to lanes elements behind a run. A
// result may take the place of an operand, but not overlap it in part. planes.go has the ranges of limbs. Units with a
// pace write the first spills words of the last plane.
//
//	mul     d[i] = a[i]·b[i mod period]: loose to fresh. period is 1, a multiple of 4, or at least n. If it is below n,
//	        d overlaps b only for n ≤ 4.
//	wide    the same for n > 0 a multiple of 8, and period 1, a multiple of 8, or at least n
//	sum     d[i] = a[i] + b[i] if sign is 0, and a[i] − b[i] if it is all ones: loose to fresh. a may be raised.
//	move    d[i] = b[i·step], for step 0 or 1
//	scan    (d[i], a[i]) = the entry digits[i]>>1 of t, negated if digits[i] is odd: fresh to fresh and loose, d apart
//	        from a. t has one or more groups of eight entries; n < 256 is the number of digits, whose mark is ignored
//	double  n ≥ 1 turns of frame.double on d[4] to d[7], which are fresh. It writes d[0] to d[7], and leaves the state
//	        raised.
//	steps   n ≥ 1 turns of frame.steps on the state of planes.join in d[15] to d[19], which is fresh, for the columns
//	        (a[i], b[i]), fresh and loose, where a[−1], b[n] and, unused, b[n+1] are read too. It writes d[0] to
//	        d[19]. z, e, w and b are left fresh, and X loose. d, a and b lie apart.

//go:noescape
func mul384(w *space, d, a, b, n, period int, pace uint64)

//go:noescape
func wide384(w *space, d, a, b, n, period int, pace uint64)

//go:noescape
func sum384(w *space, d, a, b, n int, sign uint64)

//go:noescape
func move384(w *space, d, b, n, step int)

//go:noescape
func scan384(w *space, d, a int, digits []uint16, t []uint64)

//go:noescape
func double384(w *space, d, n int, pace uint64)

//go:noescape
func steps384(w *space, d, a, b, n int, pace uint64)

//go:noescape
func mul521(w *space, d, a, b, n, period int, pace uint64)

//go:noescape
func wide521(w *space, d, a, b, n, period int, pace uint64)

//go:noescape
func sum521(w *space, d, a, b, n int, sign uint64)

//go:noescape
func move521(w *space, d, b, n, step int)

//go:noescape
func scan521(w *space, d, a int, digits []uint16, t []uint64)

//go:noescape
func double521(w *space, d, n int, pace uint64)

//go:noescape
func steps521(w *space, d, a, b, n int, pace uint64)

// These do what the functions of division.go with the suffix Generic do, for passes ≥ 1 and public 0 or 1.

//go:noescape
func divide(s *division, passes, public int)

//go:noescape
func update(s *division, least uint64)
