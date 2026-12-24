package fastp

// This file lists how secrets are handled, beyond code without branches. README.md, Secrets, says what holds in which
// build, and chapter 13 has the measurements.
//
// # Around a call
//
// Unless standard is set, secretly wraps every use of a key or nonce. It sets DIT on arm64 (TestDIT), pins the goroutine
// (pin.go; TestDumps) and has erasing clear stack and registers afterwards (TestWiped, TestStackStays, TestRegisters);
// unpin clears the signal stack (TestSignalStack). Its first function runs before the pin, and does all that can wait. A
// new key is drawn there locked to the thread, if the reader is the system's (TestDrawnOnOneThread).
//
// # Separate places for secrets and addresses
//
// Secrets and addresses do not share places: a word of the stack or of a workspace that is given an address, a count or
// a condition is not one that holds a secret. TestSteps checks this on the compiled code, along the path taken; it reads
// arm64 instructions.
//
//   - apart, farther: widen a frame, so that what multiplications, conversions and the inversion spill lies below the
//     places where other functions keep addresses.
//   - wipeNear, reserve: zero such places before they are used.
//   - Pointers are handed back in registers (fold384, block, dot5), numbers are written through pointers and not copied
//     (setBytes, fillBytes, negate), and a workspace leaves its pool before a secret is read (shape.secretly).
//   - Go checks a pointer for nil by a load through it, often just before it loads an address. So a key, a work and a
//     generator begin with a pointer, and a field with a pointer or a zero (TestFirstWord). No such check reads a secret
//     before the pin (TestTraces). Others remain within it.
//   - forms_*.go: from the pin on the runtime is not asked for an interface (TestTraces).
//
// # Forwarding from the store queue
//
// On Zen 3 and 4 times follow secret words as if a load had got the word of an earlier store to another place, with
// speculative store bypass disabled or not (chapter 13, which cites AMD's account of such loads).
//
//   - drain: 80 stores of zero push secrets out of the queue (TestDrains, TestDrainText, TestPlaces, TestDrainZeroesStack).
//   - drainSlowly: three loops of 64 take their place in deterministic nonces, except on Intel's cores (TestSlowly, TestDrainSlowlyText, TestTraces).
//   - drained: 40 wide stores of zero end the units of P-521 that multiply, on Zen 4 (TestDrainedUnits).
//   - frame*.go: a generator's memory and its frames lie at different page offsets (TestOffsets), and on Zen 4 the frames
//     of a sum lie where planes take fewer stores (TestSumPlace).
//   - fetch in _asm: arguments reach general registers through a vector register (TestArgumentsByVectors).
//   - gap: a field's capacity and the pointers to its units (AVX2: to their table) lie at page offsets where no plane stores a secret (TestGap).
//   - go:nosplit in planes.go: fewer loads through the address of the goroutine after units (TestNoSplit, TestNoSplitDepth).
//
// # Data-dependent prefetchers
//
// Apple's M2 and Intel's Emerald and Granite Rapids load from words in memory that look like addresses.
//
//   - veil: limbs of scalars and of the portable and arm64 inversions are stored under an alternating-bit mask
//     (TestAtRest, TestVeiledSpills).
//   - mark: secret digits have their top bit set, as a tag bit (TestDigits, TestPlaces).
//   - curve.start: the key lies in the input of HMAC so that no digest completes it to an address (TestKeyPlace).
//   - draw: a peer's points lie at a random scale, so that the peer cannot choose a word (TestPeerFactor).
//   - Intel's prefetcher is trained by loads of eight bytes at a constant step. The units load 16 bytes or more in such loops,
//     and modulus.mul and end keep zeros ahead of two of their own each (TestPaddedProduct, TestPaddedEnd). Other
//     compiled loops remain (README.md).
//
// # Multipliers
//
// On Ice Lake vector multipliers follow their operands while flags of MXCSR are clear, so the IFMA and AVX2 units set them
// (TestMXCSR, TestPairsFlags), reading them through a place that they write first (TestFenceAfterFlags). No factor is a
// sum or difference of two table entries, which would be zero for equal digits.
