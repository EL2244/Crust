# Soundness

The Lean development in [lean/](lean) proves that the library computes ML-KEM, ML-DSA and SHA-3 as FIPS 203, 204 and 202 define them, that it stays within its buffers, and that it leaks only listed values through addresses, branches and variable-time instructions. The theorems are about the assembly, as text and as machine code, under models of x86-64 and AArch64, and about the C text, under a model of C.

Lean's kernel and two independent kernels accept all 57 claims from Lean's three standard axioms, and no statement about a run depends on a bound on execution steps. The standards are those of [note 000014](../000014-standards), the processor model that of [note 000015](../000015-processor-model). The claims take on trust the contracts, the standards, the models, the preprocessing and parsing of the files, and the calling convention. They assume no hard problem and make no claim about the security of ML-KEM or ML-DSA. The machine code compiled from the C, including what it leaves on the stack, is tested but not proved, as are the processor detection in `cpu.c` and the Rust crate.

## Claims

### Terms

| Word | Meaning |
|---|---|
| proved | a named theorem that Lean's kernel accepts with no axioms other than the standard three (`propext`, `Classical.choice` and `Quot.sound`) |
| tested | run on some inputs |
| argued | on paper |
| assumed | a hypothesis about mathematics or the world |
| trusted | a definition, model or tool where an error would invalidate a claim |

A1 to A5 number the [assumptions](#assumptions), and T1 to T7 the [trusted components](#trusted-base).

### Table of claims

A target is a C translation unit along with the routines it calls. Eight targets have routines in assembly, each for one kind of core: avx2, avx512y (AVX-512 on 256-bit registers), avx512 and zen (AMD from Zen 4) on x86-64, and neon, sha3, v2 (Neoverse V2) and apple on AArch64 ([table](code/README.md#targets)). In the portable target the routines are written in C. All targets define the same 63 functions; `api.c` picks a target according to the number `cpu`, which the caller obtains from `fastpq_cpu` or chooses. Its low byte names the target, and its higher bits are flags, such as the one for DIT. [Challenge.lean](lean/Challenge.lean) states the 57 claims, and [Solution.lean](lean/Solution.lean) has a theorem of the same name for each.

| claims | subject | rests on |
|---|---|---|
| `kem_T`, `dsa_T`, `sha3_T`, for the nine targets `T` | the 24 functions of ML-KEM, the 37 of ML-DSA, and absorb and squeeze for SHA3-224 to SHA3-512, SHAKE128 and SHAKE256 | A1, A2, T2 to T5; the portable target A1, A2, T3, T4 |
| `api`, `init` | the public functions in `api.c` and `sha3.c` | A1, A2, T3 to T5 |
| `prepared`, `hashing` | sequences of public calls: precomputing a key and using it, and hashing a message in two parts | A1, A2, T3 to T5 |
| `enter`, `leave`, `fences`, `modes` | the processor modes in which calls run | T2 to T4 |
| `frames`, `depth`, `calls`, `stack_x86`, `stack_a64` | the stack, and the modes within routines | T2 to T5; the [allowance of stack](#stack) for `memcmp` T6 |
| `left_T`, for the eight assembly targets; `cleared` | what the C leaves in its local objects; the zeros written after a portable call | A1, A2, A5, T2 to T5; `cleared` T3, T4 |
| `linking` | names in the C and assembly files | T2 to T4 |
| `watched` | the rules on leakage under which the assembly is read, and the forms that it uses | T2 |
| `reading` | the C programs under all claims against the text of the preprocessed files | T4 |
| `executes`, `fetched`, `edges`, `moves` | the machine code of the assembly files | T2, T5; `fetched` also T3 |
| `fips202` | the hash functions under the contracts against FIPS 202 | |

All claims are proved, each under T1 and T7. Their transfer to binaries depends on T6, and to processors on A3 and A4.

### Contracts

[Spec/](lean/Spec) gives each of the 63 functions a contract, made up of its signature, precondition, result, failure reasons and permitted leakage. Results are stated with the algorithms of FIPS 202, 203 and 204 in [note 000014](../000014-standards), applied to the bytes in the buffers. Because the caller supplies the random bytes, the functions are deterministic. Spec/ adds a few items that the standards leave unnamed, namely a [round function as a parameter](#assembly-targets) with the sponge states beneath it, and, for ML-DSA, μ as a separate function, the sampler bounds and the values of one signing attempt, written with the algorithms of that note.

A call is *valid* when

- its buffers have the stated sizes and alignments, and every buffer it writes to is writable and disjoint from all other buffers;
- its inputs are initialised, and no buffer contains a stored pointer;
- every length argument equals the length of the corresponding string;
- any precomputed key or hash state is one the library [produced](#precomputed-keys-and-hash-states).

The models have one thread, and some inputs, such as the ciphertext in decapsulation, are read more than once, so nothing else may change a buffer during the call. Every valid call terminates, accesses none of the caller's memory outside its buffers, and modifies nothing except its outputs. It returns the standard's result, or else 0 for a reason named in the contract. When a call fails, every output byte is either unchanged or zero; precomputed keys and ML-DSA key generation have rules of their own, given below.

*ML-KEM.* Calls return the results of Algorithms 16, 17 and 18, and a call can fail only when the key fails the check in section 7.2 or 7.3 that applies to it. Because the number of bytes SampleNTT may read is unbounded, the contracts assume that matrix sampling terminates.

*ML-DSA.* Calls return the results of Algorithms 2, 3, 6, 7 and 8, including when μ is supplied. A call returns 0 when the signature is invalid, when the context exceeds 255 bytes, when s₁ or s₂ in the private key is out of range, or when the domain byte given for μ is neither 0 (ML-DSA) nor 1 (HashML-DSA). It may also return 0 if a sampler has not finished after reading 1,008 bytes for a matrix entry, 544 for an entry of s₁ or s₂, or 272 for the challenge, or if signing has made 1,024 attempts. Hence verification never accepts an invalid signature, and may reject a valid one only at a bound of a sampler. If key generation fails, the private key is zero, and the claims say nothing about the public key.

HashML-DSA enters the claims only through the computation of μ with domain 1. Nothing checks a supplied μ, the tr passed to the computation of μ or, with domain 1, that the message is an OID followed by a hash. A signature accepted on a supplied μ is therefore valid for a message and a key only if μ was computed from that message and the hash of that key.

*The bounds.* Each of the four bounds is larger than its counterpart in FIPS 204, appendix C (894, 481, 221 and 814), and 1,024 attempts also exceeds the figure of 821 in NIST's [list of potential updates](writeup/references.md#standards) to the standard. The probabilities below treat the output of SHAKE as uniform and are computed rather than proved in Lean. Each applies to a single input; a search over n inputs multiplies it by at most n.

| event | probability | source |
|---|---|---|
| ML-DSA key generation reaches a bound | below 2⁻³⁵¹ | [bounds.py](lean/tools/bounds.py) |
| verification reaches a bound | below 2⁻³⁶⁴ | bounds.py |
| signing with a generated key reaches a bound | at most about 2⁻³²⁰ | [signing.py](code/tools/signing.py), an estimate |
| an ML-KEM matrix entry needs more than five blocks | 2⁻²⁶¹ | bounds.py |

The estimate for signing assumes that attempts are independent and that w and t₀ are uniform. It does not extend to other keys; the contracts admit every t₀. If each coefficient of t₀ lies at a randomly chosen end of its range, most attempts that pass the checks on z and r₀ have too many hints, and the estimate is roughly 2⁻²² for ML-DSA-65, 2⁻³ for ML-DSA-87 and over 1/2 for ML-DSA-44. [bounds.txt](lean/tools/bounds.txt) lists the cases. Its signing figures are for generated keys, and its figure for a signing call, at most 2⁻³²¹, counts only the checks on z and r₀ as grounds for rejecting an attempt.

### Permitted leakage

The observer sees the *trace* of a call: in C its branches, the locations and sizes of its accesses and the operands of variable-time operations, and on the machine the same for each instruction (leakage models for [C](lean/base/README.md#leakage) and for the [machine](lean/models/README.md#leakage)). The trace may depend on where the buffers are placed, on how many objects are in memory, on arguments passed by value, such as lengths, and on the second column of the table. The third column lists the hashes of public strings whose output may also show, which matters once the claims replace the Keccak permutation by [an arbitrary function](#assembly-targets).

| function | leakage | public hashes |
|---|---|---|
| ML-KEM key generation | ρ | matrix |
| encapsulation, precomputation of ek | ek | matrix |
| decapsulation, precomputation of dk | the ciphertext; ek and its hash as stored in dk | matrix, H(ek) |
| encapsulation, precomputed key | none | none |
| decapsulation, precomputed key | the ciphertext | none |
| ML-DSA key generation | ρ; which half-bytes the sampler for s₁ and s₂ rejects, among all 544 bytes of an entry | matrix |
| precomputation of sk | ρ; which polynomials of s₁ and s₂ are in range | matrix |
| signing | the same, and the attempts | matrix, expansion of each c̃ |
| signing, precomputed key | the attempts | expansion of each c̃ |
| verification, precomputation of pk | all inputs | all |
| computation of μ | none | none |
| absorb, squeeze | the [counters](#precomputed-keys-and-hash-states) of the state | none |

A signing attempt shows c̃, the index of the first polynomial of z or r₀ whose check fails, and, if the attempt is accepted, the signature. If the challenge sampler reaches its bound, that attempt shows only c̃ and is the final one. If the context is too long, the key is out of range, or the matrix sampler reaches its bound, no attempt is made.

### Assembly targets

The claim for an assembly target comes in two halves. `Joined` applies to the C and the assembly together, for the Keccak permutation, and is the half to consult for results and memory safety. `Proved` is stated for every function on states in place of the permutation, and gives the leakage claim its strength.

`Joined` ([TCB/Joined.lean](lean/TCB/Joined.lean)) links the two models through a calling convention, namely the definitions `Calls` and `Returns`. It asserts a relation that gives each external call in the C text its possible results in C's memory, and a number for each call, its class, which stands for what the call leaks, with the two properties below.

- Any call that has results is a call to `memcmp` or to a routine whose label occurs in exactly one file. Consider any machine state representing the call: code and objects lie at any aligned, disjoint addresses, arguments are in registers, stored pointers appear as addresses, uninitialised memory and the other registers contain arbitrary bytes, and MXCSR equals 0x1fbf on x86-64. From such a state the machine runs to the return address and restores the stack pointer and the registers the convention protects. It accesses only objects of C, its constant data, 512 bytes of stack and, on x86-64, the return address, and it ends in a state representing one of the results. The trace of this run is a function of the routine, the class and the addresses.
- Whichever of these results each call has, every function meets its contract, and its trace in C, which shows the class of an external call in place of its arguments, is a function of the arguments and the permitted leakage.

The relation is subject to side conditions. A call modifies only writable objects that an argument points to, and it stores only pointers that C could have stored. `memcmp` has all the results that C allows and shows both strings. States satisfying `Calls` exist for memories with no more than 2²⁰ objects, each no larger than 4 GiB. Calls need not be deterministic: every writable object has a field that C cannot read and in which an external function may [record earlier calls](lean/Witness/Top/Past.lean).

A trace that is a function of the leakage is of little value if the leakage determines the secrets. With the permutation fixed to Keccak's, this happens in key generation, where ρ essentially determines its seed, and in signing, where c̃ and z essentially determine the mask and s₁. The second half is therefore stated for every function on states in place of the permutation. The round function π is a parameter of the contracts ([Spec/Keccak.lean](lean/Spec/Keccak.lean)), and every function on states is obtained from the π whose first round is that function and whose later rounds are identities. Note 000014 takes the hash functions of ML-KEM and ML-DSA as a parameter, and the contracts supply the sponge of FIPS 202 over the 24 rounds of π. `Proved` ([TCB/Claim.lean](lean/TCB/Claim.lean)) asserts contracts for the routines and a single trace function, chosen before both π and the behaviour of the routines, such that

- for the round function of FIPS 202, the assembly satisfies the contracts (`Acts`), and these also bound the accesses of each routine by the buffers of its signature, its constant data and its stack;
- for each π, the arguments of a call determine its contract, and there exist external functions that satisfy all the contracts (`Consistent`);
- for each π and all such external functions, every function meets its contract for π, and the trace function yields its trace from the arguments, the permitted leakage and the sponge states of the public hashes (`Blind`).

A routine's contract may depend on π only in its results, through short terms built from XORs with inputs, rotations and rounds ([TCB/Hashing.lean](lean/TCB/Hashing.lean)). Two calls of a function under different round functions therefore have the same trace if they agree in their arguments, the number of objects in memory, their leakage and their public hashes. Hence a trace can tell a secret only if the leakage and the public hashes determine it regardless of the round function. A key generation whose trace tells the lowest bit of a byte of the seed [fails the claim](lean/Witness/Claims/Seeds.lean), and [so does](lean/Witness/Claims/Signer.lean) an ML-DSA-44 signer whose trace tells the lowest bit of a byte of K or of the first byte of s₁.

`Proved` interprets the signature of a routine in two ways, as a machine-level contract and as an assumption about an external C function (`Obeys`, `Shows`), and it replaces the routines that write addresses or copy memory by [C functions](lean/TCB/Standins.lean), the stand-ins. The [theorem](lean/Proof/Join/Main.lean) that derives `Joined` from `Proved` establishes that the two readings are compatible.

The step from these claims to secrecy is on paper. [The chapter on signing](writeup/signing-time.md) argues, treating the hash as a random oracle, that for a generated key the permitted leakage can be simulated from ρ and t. The order of the quantifiers extends this to the trace: the trace function sees π only through the public hashes, so simulating the leakage together with the public hashes for a random permutation simulates the trace. The sponge states that the trace function receives may pass through states of secret hashes, which the chapter [resolves](writeup/signing-time.md#from-the-leakage-to-the-trace) by making the function constant outside the few states that a run permutes. The claims do not assert that the trace function is efficiently computable. [Note 000007](../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) proves in Lean that its transcription of ML-DSA remains unforgeable under MLWE, SelfTargetMSIS and MSIS, in the classical or quantum random oracle model, when each attempt reveals c̃, w₁ and the positions of all failing coefficients. It also proves that under SHAKE the second column of the table above, for key generation and for signing with generated, encoded keys, is a function of what that signer shows and of the expansion of each c̃, [with two exceptions](writeup/signing-time.md#relation-to-note-000007). No theorem links these results to the claims here.

### The portable target

The target's six files are [linked in the model](lean/TCB/Link.lean) into a single program whose only external function is `memcmp`. Signed arithmetic in the five files that contain routines is taken to wrap, as under `-fwrapv`. The claim ([TCB/Portable.lean](lean/TCB/Portable.lean)) again has two halves. For the Keccak permutation, each function in the linked program meets its contract, and its trace is a function of the arguments and the permitted leakage. For every function on states in place of the permutation, the statement of `Proved` holds once the two Keccak functions are removed and made external, with contracts met by their C text. This half reads these contracts as assumptions on external functions, and no theorem relates its traces to those of the linked program.

### Precomputed keys and hash states

The interface calls precomputed keys *prepared*. Their layout depends on the target, and the claim on a target quantifies it existentially: there exists a relation between encoded and precomputed keys, established by the precomputation, under which the other functions return the result for the encoded key. For ML-DSA the relation holds only of encoded keys of the standard's length. The first 32 bytes lie outside this relation and contain the [tag](#public-functions) written by `api.c`, which records the target and the flags. A hash state is likewise related to the hash function, the message so far and the number of bytes output, and its counters must be a function of the hash function, the length of the message and the number of bytes output. Absorbing is valid only before the first squeeze.

Two claims state the consequences without these relations.

- `prepared`: the bytes written by a public precomputation, copied to any buffer with the alignment of a key and used at any later time, make the functions on precomputed keys satisfy the contract for the encoded key, even if the key was rejected. The key generations with precomputation write the standard's public key and a key that stands in this way for the private key, unless ML-DSA reaches a bound.
- `hashing`: initialization, two calls to absorb and one to squeeze yield the first n bytes of the function on the concatenated strings.

Both concern only the results, require non-null pointers, and are stated for one architecture, one program and one value of `cpu`. A key or state keeps the target and the flags it was made with, which select the code and the use of DIT in every later call, so a copy may be used only with the build that wrote it, on a processor that supports them.

### Public functions

The claim `api` ([TCB/Public.lean](lean/TCB/Public.lean)) covers `api.c` on x86-64 and AArch64 for every 32-bit value of `cpu`. Like `prepared` and `hashing`, it is stated only for the Keccak permutation. If the function of the selected target satisfies its contract, which [follows](lean/Witness/Claims/Sequences.lean) from the claim on the target, then the public function satisfies its contract too, and the pointer to an empty string may be null.

The tag of a precomputed key is `cpu` with bit 31 set, and with the low byte cleared if `cpu` selects the portable target. If the precomputation fails, the key is all zero instead. A function given a key whose tag has bit 31 clear, or a low byte that is neither 0 nor a target of the architecture, reads the tag and returns 0, writing nothing and calling nothing outside `api.c`. The trace of such a call depends on the tag only through bit 31.

The trace of a public function may depend on the returned status as well, and its form is fixed. The function reads `cpu` and calls the entry code for `cpu`, which [sets the processor mode](#processor-modes). Next it calls the target's function once, writes the tag or clears the key, calls the stack-clearing code if the portable target is selected, and ends by calling the exit code with the saved mode and the status. The stack-clearing code makes a local object of the size that [api.h](code/c/api.h) gives for the function and fills it with zeros. The events of the target's call are those of a run from the caller's memory; the memory at the call itself may also hold a local object of `api.c`. There is no further call out of `api.c` and no further access to the caller's memory, so `api.c` itself never reads a secret. By `init`, the six initialization functions of SHA-3 and SHAKE write an empty state and `cpu`.

### Processor modes

By `enter`, the entry code sets MXCSR to 0x1fbf or sets DIT, and returns the previous mode; on AArch64 there is no entry code if `cpu` lacks the flag for DIT. By `leave`, the exit code restores the saved mode, with the six exception flags of MXCSR set, and clears a [listed](lean/TCB/Modes.lean) set of caller-saved registers, which does not include the upper halves of v8 to v15. The model reads and writes 16 bits of MXCSR, so for a caller that has set bit 17, which AMD cores accept, `enter` does not describe the processor and `leave` does not apply. As fences have no effect in the models, `fences` is a statement about the instruction sequences: an `lfence` comes after the write to MXCSR at entry and before it at exit, and a barrier comes after the write to DIT at entry.

In valid calls, nothing in the library's code changes the mode between entry and exit. This rests on the following.

- The C of the targets does not name the entry and exit code (`modes`). Apart from `memcpy`, `memmove` and `memset`, which are operations of the model, every function that it names is one of the target's own functions, `memcmp` or, for an assembly target, a label in the files that `stack_x86` and `stack_a64` cover (`calls`).
- The four library functions are trusted to keep the modes (T6).
- At every step, the routines that the C of the targets calls keep MXCSR, or x18, FPCR and DIT, unchanged (`stack_x86`, `stack_a64`). These two claims apply to a routine that satisfies a contract, in the calls that the contract allows, and `Proved` supplies the contracts.
- That the C makes no other calls is argued: an external function may have no result outside its contracts, and the stand-ins require the same buffers as their routines, so a function that meets its own contract under all such external functions stays within them. The passage from these calls to states of the machine is the one in the proof of `Joined`, under T5.

### Stack

By `stack_x86` and `stack_a64` ([TCB/Stack.lean](lean/TCB/Stack.lean)), the stack pointer of a routine remains within 512 bytes below its value at the call, and signal handlers that overwrite the routine's stack area below the stack pointer, on x86-64 below the red zone of 128 bytes, do not disturb a run. The entry and exit routines and those that copy memory (`fastpq_edge_copy_*`) are included. Both claims hold at any addresses below the last 4 GiB at which the memory of the call leaves some page of 4 KiB unused, as [up to 2⁶³ bytes in up to 2³² areas](lean/Witness/Stack/Faults.lean) always do.

`frames` ([TCB/Frames.lean](lean/TCB/Frames.lean)) states that the C of the targets is free of recursion, `alloca`, objects of computed size and calls through stored pointers, and bounds its stack. Counting 16 bytes for a call, 8 for a variable, the local objects with their alignment and 528 for a routine, a function of an assembly target needs at most 33 KiB (SHA-3, ML-KEM) or 144 KiB (ML-DSA). With 128 bytes for `memcmp`, a function of the portable target needs at most the [depth](lean/Gen/Text/Cleared.lean) that, as `api` shows, equals the size of the object cleared after it.

The claim `depth` connects this count with the semantics, for terminating calls in any program that passes the count. The local objects add up to at most the bound at the start of the life of each, where the statement measures them by an inserted call of a function that does nothing. So do the local objects and the bytes counted for an external function whenever one is called. The semantics has no counterpart to the bytes for calls, variables and alignment.

### What calls leave on the stack

`left_T` ([TCB/Left.lean](lean/TCB/Left.lean)) concerns the local objects of the C of an assembly target: the work areas and all other arrays and structures. Take two valid calls of a function that agree in their arguments, the number of objects in memory, their permitted leakage and the values in the table below ([Spec/Left.lean](lean/Spec/Left.lean)). Then they leave the same contents in their local objects, each taken at the end of its lifetime. A byte that is left is thus zero, uninitialised, or a function of these values. The routines enter through contracts that the assembly meets, as in `Proved`.

| function | values besides the permitted leakage |
|---|---|
| key generation | the public key that it writes |
| signing a message | tr, the message and the context |
| signing on a supplied μ | tr with an encoded key, none with a precomputed key |
| computation of μ | tr, the message and the context |
| verification, precomputed key | all bytes of the key |
| all others | none |

In signing with a precomputed key, tr is read from bytes 64 to 127 of that key, and the claim includes that these bytes are tr. A buffer that is not empty must lie at the start of an object of the caller, and a value that fills a buffer is compared up to the end of that object. Variables and objects of up to eight bytes are not counted; some of them end with words of secrets, in registers or on the stack as the compiler chooses. The contracts do not say what a routine writes into scratch memory and spare bytes, so the claim assumes that routines are local (A5).

The claim holds with any function on states in place of the permutation, although the calls it compares all run under one and the same function, whose choice may affect what they leave. Under Keccak the values above essentially determine the secrets of key generation and signing, so for these the substance of the claim lies in the other functions on states: code that leaves a byte of a secret [fails the claim](lean/Witness/Claims/Left.lean) under a function for which the values do not determine it. The code does not vary with the function, and on that basis we argue, without proof, that it leaves no secret under Keccak.

For the portable target, `cleared` states that the object which the stack-clearing code makes after a call ends filled with zeros.

### Machine code

Four claims ([Bytes](lean/TCB/Bytes.lean), [Moves](lean/TCB/Moves.lean)) carry results from the assembly text to the bytes that GNU as and ld make of it. They are about the machine of note 000015 that decodes each instruction from its own memory. [Gen/Image](lean/Gen/Image) holds the 285,936 bytes of code of the 22 files, with the place of each of the 52,475 instructions, counting the landing pads of routines called from C, and with holes where a linker fills in an address of constant data: a displacement on x86-64; on AArch64 a pair of `adrp` and `add`, or the `nop` and `adr` that some linkers put in its place. The claims hold for every address of the code (on AArch64 a multiple of 4), every placement of the data and all contents of the holes that, in these forms, name the data which the text names (`Resolved` in note 000015). The memory has to hold all the code of a file. Results that the manuals leave undefined are unspecified in the model, and a run takes their values as a parameter.

- `executes`: whatever values the unspecified results take on the bytes, they can take values in the text such that every run of the text that stores to no byte of the code is a run on the bytes, with the same final state. Its trace is a function of the trace of the text and the final address, and adds only steps that access no memory and show no operand, such as padding. Code and data of each file fit into some memory. Fences and barriers of the text are the same instructions in the bytes; landing pads count as no-ops.
- `fetched`: what `Joined` says of the runs of routines holds on the bytes, for the same results and classes of calls, if the code lies apart from all that a call may write.
- `edges`: what `enter` and `leave` say of the entry and exit code holds on the bytes, if the code lies apart from the eight bytes below the return address. Padding at the end of the trace may depend on that address.
- `moves`: on x86-64, the bytes at the place of an instruction of the text, traps apart, are no `cmov` from memory, whatever a linker fills in. In the model such a move always loads, so a processor that skips the load would show a condition that the trace hides.

For these results the decoder replaces the parser of instructions and the assembler in the trusted base. The parser continues to supply the values of constant data, the data that an instruction names and the places of labels. A file's code is assumed to follow GNU ld's default layout, with all its sections in order and no-ops between them. [linked.sh](lean/tests/linked.sh) links the library into position-independent and static programs and into a shared object, for both architectures, and finds there these bytes at the routines' symbols, with addresses resolved and with the text's data. The claims about the stack are limited to the text.

### Names, observer and FIPS 202

- `linking`: each label has a single definition across an architecture's assembly files, and each function is defined once in the linked portable program. The C code of the assembly targets defines no stand-in and no [reserved name](lean/TCB/Standins.lean), and refers to no reserved name other than `memcmp`. No function pointer is stored in constant data.
- `watched`: every instruction in the assembly files is subject to the [same rules on leakage](lean/models/README.md#leakage), without the exemption that the model has for code on public data. The model has many more forms than the code uses, so the claim also states that every instruction is on a [list](lean/TCB/Forms.lean) of those for which the rules and the claims on modes were read. The list leaves out floating-point arithmetic, SVE, divisions, products of general registers with a high half, shifts of general registers by a register, jumps or calls through registers or memory, and `cmov` from memory, whose condition the model does not show.
- `fips202`: the 24 rounds of the round function for Keccak are KECCAK-p[1600, 24], the hash functions under the contracts of ML-KEM and ML-DSA are then those of FIPS 202, and the outputs in the contracts of absorb and squeeze are those of SHA3-224 to SHA3-512, SHAKE128 and SHAKE256 or their first bytes. For every round function, the sponge states of the public hashes hold these outputs block by block.

### Reading of the C

The claims are about C programs stored as terms. `reading` states that each of the 17 terms is the C parser's output on the text of its preprocessed file in [Gen/Text](lean/Gen/Text), which enters the statement as string literals, as do the four [headers](lean/base/NistP/Edge/include) that stand in for those of the system. The kernel evaluates the parser to check this. Because Lean's strings, arrays and hash tables depend on operations that a kernel runs slowly or not at all, the statement uses a [copy of the parser](lean/base/README.md#c-model) over [plain definitions](lean/base/NistP/Read/Basic.lean) of these types.

## Chain

| From | To | Link |
|---|---|---|
| FIPS 202, 203 and 204 | the definitions in note 000014 | trusted (T1), with the evidence in that note |
| the definitions in note 000014 | the contracts | trusted (T1), tested on vectors; the hash functions proved (`fips202`) |
| the contracts | the C and the assembly of each target, as parsed | proved (`kem_T`, `dsa_T`, `sha3_T`) |
| the functions of the targets | the public functions | proved (`api`, `init`, `prepared`, `hashing`), through the definition [`Answers`](#the-calling-convention) (T5) |
| the parsed C | the preprocessed C files | proved (`reading`), for the definition of the parser (T4); the [audit](#audit) compares the strings with the files |
| the preprocessed C files | the C files | trusted (T4) |
| the parsed assembly | the assembly files | trusted (T2); the audit compares it with a fresh parse |
| a call of a routine in the model of C | a run of the routine in the machine model | proved (`Joined`; [`absent`](#the-calling-convention) where the compiler keeps an object out of memory), under the calling convention (T5) |
| runs of the parsed assembly | runs of its machine code | proved (`executes`, `fetched`, `edges`, `moves`) |
| the C files and the machine code | the library | trusted (T6), tested |
| runs of machine code in the model | runs in sail-x86 and sail-arm, public models of the two architectures in the language Sail | proved in note 000015, under its assumptions and with the [exceptions](#the-processor-model) below |
| the machine models | processors | trusted (T2), tested; assumed to have the extensions (A3) |
| traces | time | assumed (A4), tested |

### Structure of the proofs

1. **Routines.** A symbolic executor converts an assembly routine into a function on 64-bit words and establishes that its trace depends on nothing but addresses, public inputs and the leakage of its contract. Checkers specialised to vector arithmetic, Keccak and rejection samplers prove that this function satisfies the contract. Most portable routines are translated into functions on words so that these checkers apply to them, and the portable samplers are proved by hand.
2. **Top-level C.** Executing a function symbolically builds a tree of calls and branches. A checker traverses this tree, representing sponge states and polynomials as symbolic terms and keeping track of which of them are public. Its rules are sound for any choice of round function. Functions with data-dependent lengths or addresses are proved by hand.
3. **Joining.** The two steps give `Proved` for the assembly targets, and one general theorem derives `Joined` from it. For the portable target, contracts proved for a file are carried over into the linked program.
4. **Local objects.** A [checker](lean/Proof/Left/Check.lean) follows two runs of a function, which take the same branches by the leakage claim, and records whether each byte may differ between them. For the Keccak routines it follows separately each state of a pool, the set of states that a call permutes in parallel.
5. **Dispatch and stack.** `api.c` is compared against a form that is generic in the rows of `api.h`, one for each function, and whose runs are proved once. The claims about the stack of routines are obtained by checking control flow and stack offsets.
6. **Reading.** Compiled code runs the parser beforehand and splits its loops into pieces, each of which the kernel evaluates.
7. **Machine code.** The kernel decodes the bytes of each file and compares them with the instructions of the text, but for the holes, by the check that note 000015 proves sound.
8. **Standards.** Steps 1 to 4 use a second form of the algorithms and contracts, stated over lists, integers and lanes ([Proof/Twin](lean/Proof/Twin)). For strings of the sizes in the signatures it is proved equivalent to the contracts in Spec/; for precomputed ML-KEM keys, each form implies the other once the relation on keys is cut to keys of the standard's length. Claims transfer between the two forms in both directions.

The executors and checkers are proved sound and evaluated by the kernel, without `native_decide` or `bv_decide`. The checkers take certificates, and the programs that search for them run as compiled code and are not trusted.

## Assumptions

| | assumption |
|---|---|
| A1 | calls are [valid](#contracts), and nothing else changes a buffer during a call |
| A2 | in ML-KEM, matrix sampling terminates ([contracts](#contracts)) |
| A3 | the processor has the extensions of the target and the features that the value of `cpu` names; the claims are valid for every value |
| A4 | instructions that the leakage model does not take to be variable-time run in constant time |
| A5 | for `left_T`, routines are local: what a routine returns and writes, and which bytes it writes, depends only on its arguments and inputs, without the bytes that it may read past the end of a string; what it reads from uninitialised inputs depends only on its arguments |

Intel guarantees A4 for listed instructions under DOITM, a mode only the kernel can set, and Arm does so under DIT, a feature absent from Neoverse N1. Some instructions that the code applies to secrets lie outside Intel's list and are marked in [x86.tsv](lean/models/x86.tsv). For `cmeq` on two registers, [a64.tsv](lean/models/a64.tsv) rests on a measurement in place of Arm's list. The timing of instruction forms is [tested](bench/ct/README.md#instruction-forms).

A5 refers to the inputs in the signatures of the contracts that the proofs choose ([Kem](lean/Proof/Kem/Targets.lean), [Dsa](lean/Proof/Dsa/Targets.lean)). Its first half is [tested](lean/models/README.md#c) with these signatures at every call of a routine, when the C model is compared with compiled code. The second half, which is not tested, presupposes that the memory contents left by earlier code do not depend on the secrets.

## Trusted base

| | component | evidence |
|---|---|---|
| T1 | the contracts in Spec/, the definitions in TCB/ that give the claims their form, and FIPS 202, 203 and 204 in [note 000014](../000014-standards) | [controls, mutants and test vectors](#evidence-that-the-statements-have-content); for the standards, the evidence in that note |
| T2 | the model of x86-64 and AArch64 in [note 000015](../000015-processor-model), with its rules on leakage, its parser, its decoder and its definition of linking, and the [choice of rules](lean/TCB/Observer.lean) | the proofs against Sail models and the tests in that note; comparison with manuals, processors and assemblers on the files of this library ([models/](lean/models/README.md)) |
| T3 | the semantics of C (`Edge/Core` in lean/base, [TCB/Big.lean](lean/TCB/Big.lean)) | proved deterministic and satisfied by every terminating run of the interpreter, which is [compared](lean/models/README.md#c) with the compiled code of all nine targets and with [Cerberus](lean/models/README.md#cerberus), a semantics of C by others; for the portable target the model links the six files, and only `memcmp` is external |
| T4 | clang's preprocessor, [expand.py](lean/tools/expand.py) and the definition of the C parser | the same comparison; tokens equal to GCC's under the same empty system headers, structure layouts equal to clang's; the same programs from the parser's text over Lean's own strings, arrays and tables |
| T5 | the calling convention | the same comparison, which on the assembly targets checks every call of a routine against its signature |
| T6 | compiler, [loads.awk](code/README.md#loads-in-compiled-code) (which rewrites loads in its x86-64 output), assembler and linker; `memcpy`, `memmove`, `memset` and `memcmp` of the C library, and the variants that compilers and system headers substitute (below) | test vectors; on Linux with glibc, a [check](code/README.md#tests) of the names that the library imports; [comparison with AWS-LC](code/README.md#comparison-with-aws-lc); [taint and residue tests](bench/taint/README.md) |
| T7 | Lean's kernel | checks in [con-leche and nanoda](#other-kernels) |

### The processor model

Note 000015 [proves](../000015-processor-model/lean/sail/README.md#what-is-proved) that the Sail models of both architectures follow the runs of the machine that decodes its own memory, with the same results and accesses, for one choice of the values that the model leaves unspecified. For results and addresses in the claims about [machine code](#machine-code), trust in T2 then passes to that note's [assumptions and trusted base](../000015-processor-model/SOUNDNESS.md#assumptions): the two models with their patches, their translation to Lean, the relation of states, and a system in which code is not writable and lies below 2⁴⁷ on x86-64 and 2⁵⁵ on AArch64. MXCSR belongs to the platform that note 000015 defines for sail-x86, and `vpshufb` under a mask is patched, so for both the evidence is the processors. The flags PF and AF and the bits above 128 of SVE registers are not related. No theorem composes these proofs with the claims here or shows that their premises hold together, and only Lean's kernel checks them. The rules on leakage remain trusted.

### Parsers and preprocessing

The assembly parser (T2) runs as compiled code while the files are read. The C parser (T4) is [evaluated by the kernel](#reading-of-the-c); compiled code only converts the files to string literals, and the literals in the parser itself to numbers. The tests run the compiled form of the parser, from which the one under `reading` is [copied](lean/base/README.md#c-model). expand.py strips pragmas, static assertions and `restrict`, evaluates `offsetof` with clang, gives untyped memory in `dsa_portable.c` the type through which the file accesses it, and copies the portable wipe function from `api.c`.

### The calling convention

T5 trusts the compiled C to make every call to a routine in a state satisfying `Calls`, at addresses that depend only on its trace. Routines take and return only pointers and 64-bit integers.

`Calls` places every object of C in memory, but a compiler may keep an object in registers or remove it if no argument and no pointer in a remaining object points to it: at `-O2`, GCC and clang do so with a structure of three pointers in signing on neon. The trust is then in `Calls` for the objects that remain. The theorem `absent` ([Join/Absent](lean/Witness/Join/Absent.lean)) extends the first property of `Joined` to such a state, provided that the address space has room for the missing objects in two places, chosen from their sizes and the other addresses alone. The machine accesses only what remains and ends in a state representing one of the results, in which the missing objects are unchanged. Its trace is a function of the routine, the class and the addresses, those two places included.

The link between `api.c` and the code below it is the definition `Answers`, under which a call to a target's function runs in the target, and the entry and exit code act on C as `enter` and `leave` state. 32-bit integers cross this link, and the compiler is trusted to pass them.

### Compiler, linker and C library

Under T6, the compiler is trusted to preserve results without adding leakage, and the linker to bind names in the way `linking` assumes. This presupposes the [options](code/README.md#requirements) of the Makefile, among them `-fwrapv`, `-ffixed-x18` and `-fno-lto`, and binding at load time (`-z now` on ELF), since a lazily bound call runs the dynamic loader, which saves registers on the stack. On AArch64 the model's branches keep x16 and x17, which a veneer that the linker places before a function may overwrite; that no routine needs them there is [tested](code/README.md#tests) but not proved.

The four library functions are trusted not to change the processor modes and, with the exception of `memcmp`, to leak nothing beyond addresses and sizes; `memcmp` is trusted to stay within its allowance of stack. This trust does not extend to the [rule](lean/models/README.md#leakage) of the x86-64 model that a plain load into a general register leaks the loaded word: `memcpy` and the portable target can read secrets by such loads, and on Ice Lake the [mitigation](code/README.md#loads-on-ice-lake) is SSBD.

The proved text is preprocessed without the system's headers, and compiled code may call the four functions where the text names none, or variants of them. By default, gcc on Ubuntu 24.04 calls `__memcpy_chk` and `__memset_chk`, and clang calls `bcmp` on x86-64 Linux and `bzero` on macOS for AArch64. The variants are trusted like the functions they replace. Their checks, and those of a stack protector that the compiler inserts, are trusted to pass in valid calls.

### Loop bounds

Statements about a run include no bound on execution steps: the semantics of the machines and of C are inductive relations, loops in the standards that need not terminate are least fixed points, and the statements on machine code say that some number of steps exists. Other step counts appear only within proofs, where a count divides a computation into parts or, when too small, makes a check fail. [basis.txt](lean/basis.txt) lists the recursions on numbers under the statements with what each number counts. The [audit](#audit) fails on any other recursion of a form it recognises, or when a statement reaches one of the interpreters that count steps.

The parser under `reading` bounds nesting and the turns of its loops and rejects any text that reaches one of these bounds. None is reached, as the claim says that it accepts the files. The lexer, the printing of numbers and the balancing of long sequences recurse on a number; a larger number is proved to change nothing ([Lexer](lean/Witness/Lexer.lean), [Counts](lean/Witness/Counts.lean)). The bounds on samplers and attempts at which an ML-DSA call may return 0 are part of the [contracts](#contracts).

## Limitations

- *Tested only.* `cpu.c` and the Rust crate have tests only. The theorems do not cover the machine code a compiler generates from the C; its results, timing behaviour and stack frames are [tested](bench/taint/README.md), without taint tracking on sha3, v2 and apple. Frames belonging to `api.c` and, apart from an allowance for `memcmp`, to the C library are not part of the count in `frames`.
- *Forms of the text.* The C is read after preprocessing for LP64 little-endian x86-64 and AArch64 with assembly enabled; the portable files and `sha3.c` preprocess to the same text for both. The assembly is read in the default ELF form, and the parser defines for itself what the macros of [asm/include](code/asm/include) mean. The proofs do not extend to options for these macros such as `-DFASTP_FENCE`, which on ELF inserts an `lfence` at the start of every x86-64 routine. After assembly the Mach-O form is checked against the ELF form.
- *Assemblers and linkers.* The claims about machine code cover the output of GNU as and ld 2.42. They do not apply where a linker drops unused sections (`--gc-sections`, the default of rustc) or fills gaps with other bytes (gold, lld), nor to the Mach-O form or the output of LLVM's assembler, which tests compare with the text.
- *Processors.* Speculation, data-dependent prefetching and power consumption lie outside the models.
- *Clearing.* The claims cover the registers cleared at exit, outputs after a failure, the local objects of the assembly targets' C, and the size and contents of the object cleared after a portable call. They do not cover variables and objects of up to eight bytes, what a routine leaves in its own 512 bytes of stack, whether the cleared object spans the frames as compiled, or whether the compiler keeps the stores of zeros. These are left to the residue and taint tests.
- *Addresses.* The last 4 GiB of the address space fall outside the claims on routines and on the stack. Because the models treat an address as a 64-bit number, where AArch64 ignores the top byte the claims cover pointers tagged in that byte, provided that a call reaches no byte under two tags; the proofs against Sail's model need one tag per writable page. Tagged pointers are [tested](code/README.md#tests). The processor's tag checks are not modelled.
- *Types.* The code casts precomputed keys from byte arrays to structures, and effective types are not modelled.

## Evidence that the statements have content

A true statement can still be vacuous. Three kinds of check guard against this.

### Controls and witnesses

The theorems in [Witness/](lean/Witness) are part of the build. They apply the definitions behind the claims to small programs and prove that the correct programs satisfy them and the faulty ones do not. Most controls on the contracts of ML-KEM and ML-DSA are stated for their [second form](#structure-of-the-proofs) and reach Spec/ via the equivalence. [Lifted](lean/Witness/Claims/Lifted.lean) transfers valid calls, names, sizes, the determined results of ML-KEM on encoded keys and the control on ML-KEM key generation to Spec/ explicitly. [Pins](lean/Witness/Claims/Pins.lean) ties c̃ of an accepted attempt, the first refused polynomial of z or r₀, and signing on μ with domain 1 to the algorithms of FIPS 204.

*Contracts.*

- Whatever the layout of keys and states, in a program that meets the 63 contracts each function has a valid call, and a function that does nothing or returns a constant fails its contract ([Kem](lean/Witness/Claims/Kem.lean), [Dsa](lean/Witness/Claims/Dsa.lean), [Sha3](lean/Witness/Claims/Sha3.lean)).
- Results are determined, for ML-DSA within the bounds of appendix C, where it may not fail on well-formed input; the leakage is that of the table, and the public hashes are among those it lists ([KemContracts](lean/Witness/Claims/KemContracts.lean), [DsaContracts](lean/Witness/Claims/DsaContracts.lean), [Sha3Contracts](lean/Witness/Claims/Sha3Contracts.lean)).
- The functions that the targets export are these 63, with the sizes and alignments of the headers, except that a hash state is taken as 220 bytes aligned to 8 ([Covered](lean/Witness/Claims/Covered.lean), [Names](lean/Witness/Claims/Names.lean)).
- There are round functions under which ML-DSA key generation and an ML-DSA-44 signature stay within the bounds of appendix C, one under which each ML-DSA sampler reaches its bound, and one under which ML-DSA-44 signing stops at the bound of the challenge sampler ([Reached](lean/Witness/Claims/Reached.lean)). Under one round function, ML-DSA-44 signing with one key and μ reaches 1,024 attempts for some random bytes and may not fail for others, and a string on which the matrix sampler reaches its bound lets signing or verification fail when it begins the key, but not when it begins the random bytes or the signature ([Bounds](lean/Witness/Isolated/Bounds.lean)).
- The parts of the inputs from which the matrix, the challenge and μ are computed, what an attempt shows, and the sizes that belong to the names of ML-KEM are pinned on Spec/ itself ([Places](lean/Witness/Claims/Places.lean)).
- Under Keccak, the witnesses for the contracts of ML-DSA signing use keys in which s₁ = s₂ = t₀ = 0; generated keys are covered by the test vectors.

*Routines and C functions.*

- `Acts` fails for routines with a secret branch, address or variable-time operand, an access outside the buffers, a changed register or mode, a wrong return or result, or no end ([X86](lean/Witness/Claims/X86.lean), [A64](lean/Witness/Claims/A64.lean)).
- `watched` fails for a load marked as public, for `fmov` under the standard rules alone, for an instruction with a meaning of its own and for forms of each kind outside its list ([Watched](lean/Witness/Claims/Watched.lean)).
- The statement on C functions fails for a secret branch, comparison, index, shift count or division, an access outside the buffers, a read of uninitialised memory, signed overflow, a wrong result, bytes left after a failure, or no end ([C](lean/Witness/Claims/C.lean)).

*The claims on targets.*

- `Joined` accepts a correct routine and rejects five faulty ones ([Join/Controls](lean/Witness/Join/Controls.lean)). Idle or missing functions fail, and the relations on keys and hash states, the contracts and the results whose existence the claims assert cannot be empty ([Joined](lean/Witness/Claims/Joined.lean), [Alone](lean/Witness/Claims/Alone.lean)). Contracts chosen by a secret are inconsistent ([Consistent](lean/Witness/Claims/Consistent.lean)). Nothing is assumed of an external call that misses its precondition ([Assumed](lean/Witness/Claims/Assumed.lean)), and a stand-in needs its routine ([Form](lean/Witness/Claims/Form.lean)).
- `Calls` admits a state at the highest addresses with any values in the other registers. `Returns` fails for a wrong return address, stack pointer, value or memory, a stray access, or a changed MXCSR. The side conditions fail for too many arguments, a label in two files, a `memcmp` that hides its strings or has too few results, a store to an object that is read-only or not passed, and a forged pointer. A `memcmp` of secrets fails `Joined` ([Convention](lean/Witness/Claims/Convention.lean)).
- Wherever `Calls` can be met, as `Joined` states, the premises of [`absent`](#the-calling-convention) can be met in memories of up to 2¹⁹ objects of up to 4 GiB without prescribed addresses, for any objects to which nothing points, and a state can be a call without an object while it fails `Calls` for the whole memory ([Join/Absent](lean/Witness/Join/Absent.lean)).
- Any function that returns 25 lanes is a round function. The contract of a routine has one signature, precondition and leakage for all of them, and each word of its result depends on fewer than 512 values of the round function ([Terms](lean/Witness/Claims/Terms.lean)).
- Consider a contract that shows the image of a secret bit under the permutation, together with a function that branches on the bit. Although its trace is a function of the leakage under each round function, it fails `Proved` and the portable claim if the contract lists no public hash or that of the empty string, and passes if the contract shows the round function itself. Contracts can be consistent for Keccak and inconsistent for another round function ([Blinded](lean/Witness/Claims/Blinded.lean)). Key generation and signing whose trace tells a bit of a secret fail both claims, as [described above](#assembly-targets).
- A function, routine, copy, relation for `memcmp` or sequence of bytes fails the statements if its trace is a function only of each call in isolation, or depends on other registers or on unspecified values ([Order](lean/Witness/Isolated/Order.lean), [Chosen](lean/Witness/Isolated/Chosen.lean), [Padding](lean/Witness/Isolated/Padding.lean), [Guesses](lean/Witness/Isolated/Guesses.lean)).
- A file with each form of code in the C model except `cont` (`continue`) and `unset` (no value) has the same result standalone and linked and, up to names and places, the same trace; private functions and data stay apart; signed sums, products and shifts wrap; and a function defined twice or a pointer in constant data fails the condition in `linking` ([Linking](lean/Witness/Claims/Linking.lean)). The half of the portable claim for Keccak fails for a secret branch and for an external call other than `memcmp` ([Blinded](lean/Witness/Claims/Blinded.lean)).

*Public functions, entry, exit and copy code.*

- Faulty dispatch and initialization code fails `api`, `init`, `prepared` and `hashing` ([Outer](lean/Witness/Claims/Outer.lean), [Sequences](lean/Witness/Claims/Sequences.lean)), while the correct functions next to it in [outer.c](lean/Witness/Claims/outer.c) satisfy the statement of `api` ([Exposed](lean/Witness/Claims/Exposed.lean)). Functions that lose a key, stand for another key or return a wrong pair fail the statements under `prepared` ([Uses](lean/Witness/Claims/Uses.lean)).
- The statements on entry, exit and copy code fail for routines that change another register, access other memory, do not return, leave the stack pointer moved, branch on a register that is no input, return or restore a fixed mode rather than the saved one, or copy wrongly when the buffers overlap ([Edges](lean/Witness/Claims/Edges.lean)). Copy routines that change MXCSR, FPCR or DIT and write the saved value back also fail, because the statement covers contents of these registers that no write restores ([Routines](lean/Witness/Isolated/Routines.lean)).
- `enter` or `leave` fails if any one instruction before the return is missing from the library's entry and exit code, other than landing pads (read as `nop`), fences, barriers and `vzeroupper` ([Omitted](lean/Witness/Claims/Omitted.lean)).

*Stack and local objects.*

- Programs that store below the stack pointer (on x86-64 below the red zone), change a mode, recurse or run too deep fail ([Stack/Faults](lean/Witness/Stack/Faults.lean), [Top/Frames](lean/Witness/Top/Frames.lean), [Framing](lean/Witness/Claims/Framing.lean), [Depths](lean/Witness/Isolated/Depths.lean)), as do entry and copy routines that satisfy their contracts but move the stack pointer more than 512 bytes down or change x18 in between ([Edges](lean/Witness/Claims/Edges.lean), [Handlers](lean/Witness/Isolated/Handlers.lean)). A store below the stack pointer and a faulty copy also fail with tagged buffers and at the highest addresses covered, the store also at the lowest ([Handlers](lean/Witness/Isolated/Handlers.lean), [Leaves](lean/Witness/Isolated/Leaves.lean)).
- `depth` measures an object in any position of the code, also in a function that is called ([Depths](lean/Witness/Isolated/Depths.lean)). Every program leaves a name for the inserted function. For portable key generation in ML-KEM-768 and ML-DSA-65, the conclusion fails for a bound below the size of the first object ([Probes](lean/Witness/Top/Probes.lean)).
- C that calls an external function other than `memcmp` and the routines fails `calls`, be it the entry or exit code ([Framing](lean/Witness/Claims/Framing.lean)) or a public function of `api.c` ([Labels](lean/Witness/Top/Labels.lean)).
- `Leaves`, the definition under `left_T`, fails for functions that leave a secret whole, in part, on an early return, in a callee, in one iteration of a loop or in an object of nine bytes, and for listed values that miss a byte. `Local`, the form of A5, fails for routines that depend on other memory, on earlier calls or on bytes past the end of a string. Key generation, encapsulation, decapsulation and signing that leave bytes of a secret fail the claim; a clearing without zeros fails `cleared` ([Left](lean/Witness/Claims/Left.lean)). The correct versions of these functions pass ([Tidy](lean/Witness/Claims/Tidy.lean)). Each of the 63 functions has valid calls ([First](lean/Witness/Claims/First.lean)), including signing with an empty context as `api.c` passes it.

*Machine code and the C parser.*

- The bytes of a small routine satisfy `executes`. Bytes with another register, a further access or shown operand, padding that depends on a flag, a hole over an instruction, a list of data other than that of the text or a missing fence fail it. Holes with the address of the data are accepted and others refused, on both architectures, and a store into the code separates text and bytes. Bytes that return another value, branch on or show the argument, change a saved register or store above the stack pointer fail `fetched` on calls where its premises hold, and a bare return fails `edges` ([Bytes](lean/Witness/Claims/Bytes.lean), [Fetched](lean/Witness/Claims/Fetched.lean)). The same bytes satisfy `moves`, which a `cmov` from memory or a byte that the decoder does not read fails ([Moves](lean/Witness/Claims/Moves.lean)).
- The parser gives programs written by hand for four short texts and refuses twelve, namely at the bounds on loops and nesting, for an unfixed order of evaluation, a narrow parameter, a trigraph, an open comment, a directive, a cut text, an open last line, a changing static object, an initialiser over padding and a cast to a stricter alignment ([Read](lean/Witness/Read.lean)).

### Test vectors

The contracts are compiled, with the algorithms of note 000014 under them, and run against the files in [vectors/](vectors/): 150 cases for ML-KEM, 166 for SHA-3 and 366 for ML-DSA. They also pass the complete published sets from which most of these cases are drawn, for totals of 1,986, 4,044 and 1,786 ([data](results/differential-lean.txt)). For ML-DSA the compiled round function is the one on lanes, [proved equal](lean/Proof/Twin/Sponge.lean) to that of Spec/. A case that calls a function on encoded keys is run through the contract of that function, which has to admit the expected result, rule out neighbouring results and allow failure only where the case expects it. None of the vectors reaches a bound of ML-DSA; a [test of the library](code/README.md#tests) reaches 1,024 attempts, on inputs found by search, with the extreme t₀ described under [Contracts](#contracts).

### Mutants

Each check plants one fault at a time and expects a test or a proof to fail; it also runs the unchanged text, which must pass. [results](results) holds each fault's outcome. The first four rows of the table change the statements, as listed in [mutants.txt](lean/mutants.txt); the [shared tool](../../tools/lean/README.md) runs them as [mutate.txt](lean/mutate.txt) directs ([results](results/mutants-lean.txt)). Since the controls for ML-KEM and ML-DSA are stated on the [second form](#structure-of-the-proofs) of the contracts, most edits are made twice: once in that form, where a control must fail, and once in Spec/, where the proof of the equivalence or a pin must fail. The scripts in the other rows mutate the code, and the last one also the definitions under `reading`. Notes 000014 and 000015 mutate their own definitions.

| list or script | changed text | check that has to fail | mutants | caught |
|---|---|---|--:|--:|
| part `standards` | the sponge, the use of the standards' algorithms, bounds and results in Spec/ | a test vector | 125 | 122 |
| part `contracts` | contracts, weakened: for SHA-3 in Spec/, for ML-KEM and ML-DSA in their second form | a control named in advance | 205 | 205 |
| part `ties` | contracts for ML-KEM and ML-DSA in Spec/, weakened | the equivalence of the two forms, or a pin in [Places](lean/Witness/Claims/Places.lean) | 186 | 186 |
| part `claims` | definitions in TCB/ and sequences of calls, weakened or changed | a control named in advance | 1,076 | 1,076 |
| [api_faults.py](lean/tools/api_faults.py) | `api.c`, `sha3.c` | comparison with the form that the proof covers | 55 | 55 |
| [kem_faults.py](lean/tools/kem_faults.py) | ML-KEM top-level C, four targets | [tree checker](#structure-of-the-proofs) | 44 | 44 |
| [dsa_faults.py](lean/tools/dsa_faults.py) | ML-DSA top-level C, two targets | tree checker | 64 | 64 |
| [kem_routine_faults.py](lean/tools/kem_routine_faults.py) | ML-KEM assembly routines | proof of the routine | 15 | 15 |
| [dsa_routine_faults.py](lean/tools/dsa_routine_faults.py) | ML-DSA assembly routines | proof of the routine | 12 | 12 |
| [sample_faults.py](lean/tools/sample_faults.py) | rejection samplers | sampler checker, with the certificate of the unchanged routine and with the one that a search finds for the mutant | 35 | 35 |
| [ball_faults.py](lean/tools/ball_faults.py) | challenge sampler, three targets | search or checker | 27 | 27 |
| [port_faults.py](lean/tools/port_faults.py) | portable target: routines for Keccak, ML-KEM and ML-DSA, samplers, top-level C | proof of the routine or function | 49 | 49 |
| [read_faults.py](lean/tools/read_faults.py) | `keccak_portable.c`, against the program of the unchanged text; the definitions of strings, arrays and tables under `reading` and the conversion of its result | the kernel's check of `reading` for that file; for the definitions, a result on six files or in the controls, computed by compiled code ([results](results/faults-read.txt)) | 65 | 65 |

No run ends at a limit of time or memory, which would not count as a catch. The three edits in `standards` that no vector notices change the bounds of ML-DSA on the context, the samplers and the signing attempts, which the next two parts also edit. The 11 mutants of the portable samplers show little, since the hand-written proofs of these samplers fail under any change of the text.

*Generated changes.* The shared tool also runs a sample of 320 small changes that it generates ([results](results/mutants-lean.txt)). Among them, 239 are caught, 75 fail to compile and six pass. The six change nothing that a claim reads or make a claim stronger or false for the code ([reasons](lean/survivors.txt)). Twelve of the 239 are refused only by a proof; the list also explains three of these, and under two the run on the test vectors meets a limit.

*Faults in the build.* Faults for the Keccak checker ([Keccak/Faults.lean](lean/Witness/Keccak/Faults.lean)) and for the checker of local objects ([Left/Faults.lean](lean/Witness/Left/Faults.lean)) run as part of the build. For the latter, each wipe in ML-KEM-768 and ML-DSA-44 on avx2 and neon is left out or shortened by 64 bytes. Of these 202 faults, 152 are refused; the other 50 concern bytes that by then are unused or have been overwritten with public streams.

*What a catch shows.* A proof can fail under a weakened definition although no faulty program satisfies that definition. More is shown for the 570 edits to the definitions on runs of the machine, the public functions, sequences of calls, the entry, exit and copy code and the stack.

- For 544 of them the control is a theorem in [Witness/Isolated](lean/Witness/Isolated) whose negation, after the edit, Lean proves from the three standard axioms. Most of these controls state that a small faulty program (dispatch code, a target under correct dispatch code, a routine or a C function) fails a definition on one or two given calls, which means the negation says that the program satisfies the weakened definition on these calls. Others, among them most of those for `frames`, cover all calls. Where an edit narrows the calls or functions that a definition covers, the negation shows only that those of the control are no longer covered. Some edits change a constant, a row of a table or a list of registers instead of weakening it, and show that the clause distinguishes two programs. Four controls instead state that a correct target satisfies the premise of `api`, `prepared` or `hashing`; a few restate, for a faulty program, a clause of `modes`, `fences`, `stack_x86` or `stack_a64`; 24 merely show that `prepared` no longer lists a function with its name, parameter set, contract and the place of its key, and six that it no longer calls a function that the library lacks; and one bears only on the relation of interrupted runs.
- For 25 edits, a check that the kernel evaluates on a concrete program gives the opposite result.
- One edit, to the memory outside the destination of a copy, is caught only by a lemma that mirrors the form of the definition, because this clause follows from the one on accesses.

Lean also proves the negation of a control after 16 edits to the order of choices in the claims on targets and machine code, and after three edits to the contracts of ML-DSA.

Lemmas that mirror a definition also catch the edits to some clauses and side conditions of `Joined`, nine edits to the claims on targets, four to the relation of calls on machine code, the widened lists of public hashes and the 25 edits to the rules of `Run`, the relation that underlies the claims on local objects. Such lemmas make up most of the pins in Places. The limits on the terms in a routine's contract are tested only at their bounds.

*Clauses without an edit.* A few clauses have none. Those that we know follow from others or have no effect, for example the size of memory after a call and the stack sizes of entry, exit and copy code.

## Reading guide

The statements span 2,506 lines across [Challenge.lean](lean/Challenge.lean) (185), [TCB/](lean/TCB) (1,654) and [Spec/](lean/Spec) (667). Within TCB/, Means.lean and Serves.lean define contracts and what it means for a C function to meet one; Joined.lean, Claim.lean, Portable.lean and Public.lean build the claims on top of those; Left.lean adds the claims on local objects and Bytes.lean and Moves.lean those on machine code. [Note 000014](../000014-standards) holds the standards, [note 000015](../000015-processor-model) and [base/README.md](lean/base/README.md) describe the models and parsers that underlie the statements, and [Gen/](lean/Gen) records which C and assembly files each target comprises. Nothing in Proof/ or Witness/ is trusted, although A5 refers to signatures defined in Proof/ and T5 to the statement of `absent` in Witness/.

## Running the checks

[check.sh](check.sh) has the [form common to the notes](../../tools/check/README.md), printing a line per stage and ending with `PASS`, `FAIL` or `INCOMPLETE`. [REQUIREMENTS.md](REQUIREMENTS.md) lists what each level needs. The proofs use Lean 4.34.1 ([lean-toolchain](lean/lean-toolchain)) and the Mathlib commit in [lake-manifest.json](lean/lake-manifest.json).

| level | what it runs | cost |
|---|---|---|
| `quick` | links in the text; the assembly and the Keccak schedules against the output of the [generator](code/gen); the [tests](code/README.md#tests) on all targets that the processor supports, for the assembly and for its [unscheduled form](code/README.md#reading-the-assembly); the tests of the Rust crate; the [stored records](../../tools/check/README.md#records) of results against the files | minutes, without Lean |
| `one` | build, [audit, replay](#audit) and [other kernels](#other-kernels) for one Keccak routine (`fastpq_keccak_one136_avx2`) | half an hour on 8 cores, 7 GB |
| `full` | `quick`; sanitizers, Miri and a minute of fuzzing; [taint tracking](bench/taint/README.md) and the checks for selects, link-time optimization, floating point and landing pads; the preprocessed C, the generated Lean modules and bounds.txt against the code; the build; the checks below; the machine code against the assembler and linked programs; routines under a linker's veneers; the test vectors on the contracts; the machine model against the processor at hand and the assemblers, and the C model against avx2 or neon and the portable target ([tests](lean/models/README.md#running-the-tests)) | build 105, replay 90 and other kernels 330 CPU hours |
| `mutants` | [mutations of the code](code/README.md#mutations) against the tests; the [mutants](#mutants) of code, contracts and claims against the proofs | an estimated 165 CPU hours after the build, besides the mutations of the code |
| `timing` | the [timing tests](bench/ct/README.md) on the processor at hand | under an hour on four idle cores |

The times are those of virtual cores of a Xeon at 2.5 GHz on a loaded machine. Besides those of lean/base and of notes 000014 and 000015, the build comprises 2,722 modules; the largest need up to 24 GB of memory each. A module is started once its memory is free, within the limits that the variables `GB` (by default the available memory) and `JOBS` set. The replay and the other kernels run one module at a time per 10 GB of memory, and `HEAVY` (2 by default) of the nine that need most.

### Audit

The [shared checks on Lean proofs](../../tools/lean/README.md) read the compiled modules without running their code and take the lists [claims.txt](lean/claims.txt), [basis.txt](lean/basis.txt) and [claims.lock](lean/claims.lock). They fail if

- a declaration depends on an axiom outside the three standard ones, which rules out `sorry`, `native_decide` and `bv_decide`, or a proposition of Challenge.lean has no proof under Solution.lean (`audit`);
- a claim reaches an opaque, partial, unsafe, external or `implemented_by` definition that basis.txt does not list, or its statement reaches a definition in Proof or Witness (`audit`);
- a statement reaches a recursion or loop on a number that basis.txt does not class (`basis`);
- a statement depends on a definition outside the modules that claims.txt names, these modules hold imports, syntax, instances or classical choices that basis.txt does not list, or nothing builds a type that a statement names (`audit/spec`);
- the hash of a statement with all definitions beneath it, those of notes 000014 and 000015 included, differs from claims.lock (`lock`);
- Lean's kernel refuses, on a second reading, a module of lean/ or one that these import from lean/base and the two notes (`replay`).

The stage `controls` plants faults for these checks. One check, [audit.sh](lean/tools/audit.sh), is specific to this note. It fails if a C or assembly file has changed since a module read it, if a stored program differs from a fresh parse of its file or a stored text from its file, or if `reading` does not pair each C program with the text of its file. [audit_controls.sh](lean/tools/audit_controls.sh) tests it on three sound inputs and nine faulty ones.

### Other kernels

In the stage `kernels`, [con-leche and nanoda](../../tools/lean/README.md#other-kernels), as shipped with Lean 4.35.0, check every declaration of the modules under the claims and controls, including those imported from notes 000014 and 000015, plus everything that they use from Mathlib and from Lean's library. Both accept all of them. The check goes slice by slice: a theorem is checked under the theorems that its proof names, and the program confirms that these all come earlier and are themselves checked. Numerals of more than 32,768 bits are written as sums of their halves. The check trusts the exporter, Lean's loader of compiled files and this test of order. Every run opens with 30 planted cases, sound and faulty, which the check has to judge correctly. con-leche runs for 230 CPU hours with up to 30 GB of memory for a slice, and nanoda for 100 hours with up to 10 GB.
