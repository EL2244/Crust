# scan: what calls leave behind

Two tests, run on Linux, look in memory and registers for secrets that a call into [this note's](../../../README.md) implementations of P-384 and P-521 leaves behind. Our [Go implementation](../../../go/README.md) has one test to itself, and our [C and Rust implementations](../../../code/small/README.md) share the other.

- [In live processes of the Go implementation](#secrets-in-live-go-processes), no key, nonce or shared secret is found with any backend in assembly, in builds without cgo; one of 3,600 processes matches four digits of a recoded key. With cgo linked, on both architectures, and in `purego` builds on AArch64, words of secrets turn up, together with whole secrets in the memory of up to 4.3% of the processes.
- [In the C and Rust implementations](#signals-in-c-and-rust), a signal that arrives at any sampled instruction (about 6,500 points in the call, as the [method](#method-of-the-test) explains) and is handled on the call's stack leaves no word there that depends on a key, a nonce, a digest or the seed of the [random scale](../../../writeup/04-variable-base.md#random-scale) (32 random bytes that scale a peer's tables), not counting public results. By contrast, the frame of a signal handled on an alternate stack depends on a secret at 35 to 100% of the instructions of calls on keys.

A *backend* (called `field` in the code) is the arithmetic code for one kind of multiplier, and a [*routine*](../../../code/small/MACHINE.md#routines) is a whole scalar multiplication in the assembly that C and Rust share.

## Secrets in live Go processes

The table counts processes, out of 720 for each build and backend ([scan-go.txt](../results/scan-go.txt)). A process counts as *whole* if all words of some representation of a secret (bytes, Montgomery form, limbs and others, [listed below](#method)) appeared in memory, and as *words* if only some words of a representation appeared. *Registers* separately counts the processes that hold part or all of a secret in the registers of a thread. The *control* is a copy of the Go implementation that leaves the stacks and the registers uncleared when a call ends, and the key halved modulo n uncleared after its use. Names in the cells are backends in assembly; the backend called words, unrelated to the count of the same name, computes P-384 in 64-bit words in general registers and runs with neon for P-521.

| build | x86-64: whole, words, registers | AArch64 without SVE | Neoverse V2 |
|---|---|---|---|
| assembly, no cgo | ifma, avx2: 0, 0, 0 each | neon, words: 0, 0, 0 each | sve2: 0, 1, 0 |
| cgo linked | 14, 60, 0 | 2, 90, 0 | 9, 139, 0 |
| `purego` | 0, 0, 0 | 3, 89, 304 | 31, 81, 291 |
| control, of 36 | ifma 36, 0, 6; avx2 36, 0, 17 | neon 36, 0, 14; words 36, 0, 15 | 36, 0, 16 |

The only find in sve2 is on the heap and has the form of recoded digits of a key. Each such word holds four digits, at most 28 bits in all, so it can match other data by chance. The process ran under the CPU profiler of the test, and the output of that profiler can hold words of this form: the profiler encodes a recursion through location number 128 as the bytes 80 01 repeated. We take the find to come from this output, but that run did not record which word matched.

The Go implementation [clears](../../../go/README.md#clearing) a thread's signal stack only in builds without cgo. With cgo linked, it does not touch the signal stacks, and all finds lie on those stacks, into which the kernel saves the registers of an interrupted call. A `purego` build clears no registers on AArch64. They contain part or all of a secret after a call. Such words also appear in the memory to which signals and preemption save registers, in other memory outside the heap, and, in one process, in memory that the runtime has freed. The amount left depends on which registers later code happens to overwrite, and we have not traced that. On x86-64 such a build zeroes the general registers and the vector registers X0 to X14.

### Method

[scan.sh](scan.sh) scans for secrets that [the Go implementation](../../../go/README.md) leaves behind. A child process makes as many as 20,000 calls and clears the values held by the caller. The 720 processes are ten rounds of six operations on both curves in six cases, which the head of the script describes. The control runs three of the cases once. The parent computes the keys, nonces and shared secrets in a total of 27 representations (words, bytes, Montgomery form, halves, digits, the limbs of scalars, field elements and inversions, and for deterministic signatures the keys and states of HMAC). After that it searches the child's writable memory in full, together with the registers of all its threads. The script also looks for negatives, limbs of further widths, and further chaining values and the message schedules of the hash function; the stored runs predate these forms.

The search skips the random bytes of a signature, a peer's seed and scale, and intermediate points. It also ignores words that appear in the program file itself, and words up to 2^40, whether plain or under the [alternating-bit mask](../../../writeup/13-constant-time.md#apple-m2), which inverts every second bit of certain stored limbs.

The search covers each assembly backend available on the processor, a build with the tag `purego`, and a build with cgo linked in the first of these backends (ifma, neon and sve2 in the rows of scan-go.txt). The control runs in each assembly backend. The script fails if the memory of a process of the default build (assembly, without cgo or `purego`) holds a whole secret, or if the memory of a process of the control holds none. Finds in registers are only counted.

The Neoverse V2 rows come from a run with `FIELDS=sve2`.

    bash scan.sh build 10 4 > scan.txt     # the rows of the host's architecture; needs Linux with ptrace, Go, perl, Python 3 and a C compiler

## Signals in C and Rust

At sampled instructions, the test sends a signal to two processes that perform the same call on different secrets ([method](#method-of-the-test)). When the handler runs on the call's stack, none of 723 runs leaves a word on the stack that differs between the two processes, other than public results. All 57 controls are detected. A call [clears](../../../code/small/MACHINE.md#clearing) a region of the stack when it ends. The table gives the size of the frame that the kernel writes for the signal and the *margin*, the number of bytes of the cleared region below the deepest sampled frame that depends on a secret. A set of routines is counted with all its calls, including those for which it has no routine. The entry *none* means that no set ran.

| [results](../results/signals-small.txt) | frame, bytes | least margin over the runs, bytes: assembly / under sets of routines / portable C and Rust |
|---|--:|---|
| x86-64 with AVX-512 (signing on P-521) | 3,336 | 12,752 / 12,752 / 11,104 |
| the same core, in threads that have used AMX | 11,528 | 2,888 / 4,072 / 1,776 |
| AArch64 without SVE | 4,704 | 10,240 / none / 8,464 |
| Neoverse V2, in threads that have used SVE (128 bits) | 4,704 | 10,240 / 7,664 / 8,464 |

The least margin on Neoverse V2 occurs in key generation and signing on P-521. It is reached at the few instructions in which the interpreter, just before it calls the routine, touches the routine's stack page by page and moves the stack pointer up to 4,080 bytes below it.

With the handler on an alternate stack, the frame depends on a secret at the shares of the instructions in the table below. The eight-way forms and `fastp_multiply`, which is ECDH with both coordinates, are [further calls](../../../code/small/C.md#further-calls).

| call | share |
|---|--:|
| key generation, signing, their eight-way forms, ECDH with [stored peer tables](../../../writeup/04-variable-base.md#stored-peer-tables) | 94 to 100% |
| ECDH without them, `fastp_multiply` | 35 to 50%; up to 100% where a routine multiplies |
| building stored tables | 8 to 84% |

### Builds by rustc 1.89

The final three sections of the results are not included in the figures above. They cover the Rust implementation compiled for x86-64 by rustc 1.89 with the default settings, at opt-level 2, and at opt-level 3 with one codegen unit. All pass. In ECDH without stored peer tables and in `multiply`, their frames depend on a secret at up to 54% of the instructions where no routine runs. With AMX, the smallest margin in these builds is 2,744 / 4,152 / 1,680 bytes.

### Method of the test

[signals.c](signals.c) steps two processes through one call of [the C or Rust implementation](../../../code/small/README.md), giving them different keys, nonces, digests and seeds. The test stops them at approximately 6,500 instructions: the first 500, the final 3,000, 3,000 in between, and every instruction at which the stack pointer is lower than at any earlier one (6,127 to 7,815 stopping points altogether, some of them at iterations of `rep` instructions on x86-64). After a clearing within the call has moved the stack pointer lower, only the regular samples apply, so the margin of a single run can vary by a few hundred bytes. At each of these points both processes receive a signal whose empty handler runs on the call's stack, go on to the end of the call, and have their stacks compared. Afterwards, from the same point, they take a second signal on an alternate stack, which reveals the size of the frame and whether it depends on a secret. For the control, the handler copies the beginning of its frame 24 KiB further down.

[signals.sh](signals.sh) runs key generation, signing, ECDH, the building of stored peer tables, ECDH using those tables and the three [further calls](../../../code/small/C.md#further-calls) on secrets. It does this on both curves, for builds compiled with gcc, clang and rustc, in whichever backends the processor supports. Further runs and settings are as follows:

- The first three calls run again under sets of routines that cover all fourteen routines on secrets.
- The ifma backend has [settings](../../../code/small/MACHINE.md#settings-by-core) of fences and register width for different cores. One of these settings runs without routines, and those for Sapphire Rapids and Zen 5 run with routines.
- If the processor has AMX or SVE, the threads have used those registers. Signing on P-521 is additionally run without them, and so is the control, which is limited to that call.

    bash signals.sh build 24 > signals.txt     # 20 minutes on 24 cores; needs Linux with ptrace, gcc, clang and cargo
