# Code

For each of ML-DSA-44, -65 and -87, Lean generates two binaries and C source from a single program. The theorems on machine code concern the bytes in `image.bin`. The compiled C and the shell have tests but no proofs. The program's Montgomery reduction, its constants and its formula for the high bits are those of the [CRYSTALS-Dilithium reference code](https://github.com/pq-crystals/dilithium).

Binaries and C share six [*entries*](#entries), each a form of an internal function of FIPS 204 with bounded loops. Applications call the *shell*, the unverified code around the entries. The shell draws randomness, builds M′, calls an entry and returns the entry's result, known as its *reply*. The [rules for shell and caller](#rules-for-shell-and-caller) set out the obligations of the shell and of its host.

| | |
|---|---|
| `44/`, `65/`, `87/` | what Lean generates for each parameter set: the binaries `x64/` and `a64/` (bytes, assembler source, header, offsets, [listing](#reading-the-binaries)), and C in `c/` |
| `shell/` | Algorithms 1 to 3 of FIPS 204, in C, on the binaries or the generated C |
| `ref/` | a second implementation in Python, for the tests |
| `tests/` | [tests and results](tests/README.md) |
| `tools/` | the chance that a loop bound is reached, and the terms of the [bounds on forgery](../README.md#the-game); Python 3 scripts, each with its output beside it (`empty-keys.py` needs numpy); terms.py takes the core-SVP estimates from a script of [note 000012](../../000012-pq-zcash/conventions.md#block-sizes) |

## Interface

`make -C shell` builds `libmldsa.a` from the binaries for the current machine; `make -C shell CODE=c` builds it from the generated C. The targets are Linux on x86-64 and on AArch64 (ELF, LP64, little-endian, the standard calling conventions), the only platforms where the shell builds.

[ml_dsa.h](shell/ml_dsa.h) declares `keygen`, `keygen_from_seed`, `sign`, `sign_mu` and `verify`, prefixed by `mldsa44_`, `mldsa65_` and `mldsa87_`. Keys and signatures are FIPS 204 byte strings. A context must be 255 bytes or shorter, and a message shorter than 2³¹ − 257 bytes. Signing is hedged unless the flag `MLDSA_DETERMINISTIC` is set (rnd is 32 zero bytes). It is *quiet*, revealing one value per attempt, unless `MLDSA_QUICK` selects the *quick* form, which aborts an attempt early and reveals more. HashML-DSA and verification from μ are not part of the interface.

A call returns 0 on success and −1 on failure, so a signature is accepted only when `verify` returns 0. A call fails on arguments out of range, if the reply of the entry is empty, if memory or stack is short, or if signals cannot be blocked; `verify` then fails on a valid signature as on a bad one. On failure the shell fills signatures and secret keys with zeros and public keys with 0x55, since a public key of zeros accepts forgeries ([S3](#s3-integrity)); a seed that it writes is still a secret. Without randomness from the kernel the shell aborts.

## Entries

The entries keep no state. Each takes a table of callbacks, a workspace and four byte strings (inp, msg, priv, coins); strings not named below are empty. An entry calls `reveal` where values become public and `reply` once, at the end, with a public and a private part. Where this section differs from the Lean [specification](../lean/65/Signer/Spec.lean), the Lean text holds.

| entry | inputs | reply |
|---|---|---|
| `keygen` | coins = ξ | pk, and sk as the private part (Algorithm 6) |
| `sign`, `quick` | msg = M′, priv = sk, coins = rnd | σ (Algorithm 7) |
| `sign_mu`, `quick_mu` | msg = μ, else as above | σ (Algorithm 7 without line 6) |
| `verify` | inp = pk, msg = M′, priv = σ | one byte: 1 if Algorithm 8 accepts within the bounds below, else 0 |

When sk, μ, pk or σ has the wrong length, the entry reveals nothing and its reply is empty, or 0 for `verify`. The same holds for the empty M′ at ML-DSA-87, because tr ‖ M′ would be as long as c̃. This departs from Algorithms 7 and 8, but Algorithms 2 and 3 never form an empty M′. When a sampler exhausts its bytes or all attempts end in rejection, the reply is again empty, or 0 for `verify`. The entries do not check the length of coins, and they read any string as long as sk as a key.

| | 44 | 65 | 87 |
|---|---|---|---|
| bytes of pk, sk, σ | 1,312; 2,560; 2,420 | 1,952; 4,032; 3,309 | 2,592; 4,896; 4,627 |
| bytes read, at most, for an entry of A, a polynomial of s, and c | 1,008; 512; 256 | 1,008; 512; 256 | 1,008; 512; 384 |
| attempts of signing, at most | 1,024 | 1,024 | 1,024 |
| bytes of the binary, x86-64; AArch64 | 32,608; 26,768 | 32,176; 26,704 | 32,624; 27,248 |
| workspace, x86-64; AArch64 | 51,168; 51,120 | 79,456; 79,408 | 122,272; 122,224 |
| stack of the binary, x86-64; AArch64 | 16,752; 16,960 | 16,752; 16,960 | 16,752; 16,960 |
| stack of the generated C in signing (estimated, tested) | 57,920 | 85,376 | 126,864 |
| log₂ of the chance that `keygen` replies empty (computed) | −542.9 | −300.9 | −541.1 |
| the same for signing, mean over sampled keys (estimated) | −382.4 | −319.7 | −436.4 |

`tools/streams.py` and `tools/empty-keys.py` print the last two rows. The estimate assumes that attempts are independent and omits the test on ct₀, which can fail only at ML-DSA-44.

The entries reveal the following values. All inputs of `verify` count as public, and so do M′ and μ in signing.

- `keygen`: ρ; for each of the k + ℓ streams of ExpandS, which half-bytes are accepted; then the rest of pk, unless a stream of ExpandA or ExpandS ran out.
- `sign`, `sign_mu` (quiet): ρ, and nothing more if ExpandA ran out; one value for each attempt (accepted, rejected, or SampleInBall ran out, which ends the loop); after an accepted attempt c̃, z and h.
- `quick`, `quick_mu` (early abort): ρ as above; for each attempt c̃ and, unless SampleInBall ran out, the outcomes of the tests on r₀, on z and on the hint (‖ct₀‖ < γ₂, at most ω ones) up to the first that fails; after an accepted attempt z and h.
- `verify`: σ.

## Rules for shell and caller

The [security games](../README.md#the-game) of the forgery theorems cover only the calls and leaks within their steps. These rules are meant to meet their premises. No theorem says that they suffice, and a breach can give the key away. They bind in full. The shell meets the parts named after *Shell*. Everything else falls to the *host*, meaning the caller and its system. A program that calls the entries itself also takes the part of the shell.

### S1: seeds and coins

ξ is fresh, uniform and secret. ξ and its sk are used with one parameter set and with these entries only; the theorems do not apply to keys from other sources or to keys shared with another protocol. The adversary chooses rnd, M′ and μ in the game, hence none of them may be derived from ξ or sk. The variant of the theorem with [Keccak as a random permutation](../README.md#the-hash-assumptions) does not extend to a shell or a generator that uses Keccak.

*Shell:* draws ξ and rnd from `getrandom` and accepts no rnd from the caller.

*Host:* a generator that is not cloned with its machine; the origin and the set of every seed and key it passes in.

### S2: messages

M′ is formed following Algorithm 2 or 3, and μ equals H(H(pk, 64) ‖ M′, 64) for an M′ of that form and this key's pk. Each counts as signed once it is sent for signing, also through others, whatever the reply, if any. Calls on ξ or sk serve only requests that are authenticated, unchanged, not replayed, and approved by the owner for this key, call and input.

*Shell:* constructs M′, and none of its exported calls takes a raw M′.

*Host:* the requests; the origin of μ, since `sign_mu` signs for any M′; keeping raw entries away from applications; other verifiers, which fix the set together with the key and apply Algorithm 3 to the message itself, under a context they fix per use.

### S3: integrity

All of sk, its public parts included, and a stored ξ stay unchanged, and only bit-exact code signs with them. Otherwise a single y can be used with two challenges ([Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355)). A verifier likewise keeps pk as `keygen` gave it: only its length is tested, and a public key with t₁ = 0, such as one of zeros, accepts forgeries.

*Shell:* in its default mode signs with a fresh rnd; this mitigates faults in signing but is no substitute for the rule.

### S4: calls

Every call of a binary is prepared as [Call.Ready](../lean/common/Processor/Call.lean) requires ([Shell.Ok](../lean/common/Processor/Stmt.lean) requires this for all calls). The following also holds, for the generated C as well.

- *Memory.* ξ and rnd are 32 bytes long, other strings no more than 2³¹, and every pointer is non-null. Strings, workspace, stack, callback table and code do not overlap, and while the call runs, nothing other than the call modifies any of them. No workspace is used by two calls at the same time. Addresses, including those on the heap or stack, never depend on a secret.
- *Registers.* At the call, the context word that the entry hands the callbacks (`ctx` in the table of callbacks) holds no secret, nor does any register that a binary does not clear, and no callback leaves one there. These are the registers that a call preserves, and on x86-64 the bits above 128 of vector registers, xmm16 to xmm31 and the masks, on AArch64 x18, all of v8 through v15, the bits above 128 and the predicates. Callbacks leave the mode (DIT, MXCSR, FPCR) as they find it.
- *Callbacks.* `reveal` and `reply` lie outside the binary at different addresses, also where a linker folds equal functions. They return, read no secret but their arguments, call no entry and take a time that shows no secret. They write nothing through their arguments (a changed verdict can release the z of a rejected attempt), and only `reply` writes at all, outside the memory of the call. Their frames fit into the stack that is wiped, which leaves them 16 KiB in a binary. In generated C they share a margin of 8 KiB with the compiler's own spills.
- *System.* Either signals are blocked, or their frames likewise fit into that stack and, once the registers are cleared after the call, the stack below the caller is wiped again. Cancellation is disabled. Other threads do not fork unless the child calls exec immediately and the memory it drops is wiped. The call is not sampled by any profiler or tracer.

*Shell:* copies every input, provides the workspace and the callbacks, and blocks cancellation and every signal that can be blocked.

*Host:* the lengths of all arguments, and outputs that overlap no other argument; no party writing to an argument during the call; preserved registers, addresses, forks and tracers; and a stack of 32 KiB (generated C 128 KiB, at ML-DSA-87 160 KiB), any part of which a call may overwrite.

The host owes this stack regardless, because the shell tests for less and some stacks escape it. The shell asks the C library for the bounds of the stack once per thread and misses coroutines, signal handlers and any limit lowered later. A call on too short a stack crashes without a wipe.

A system-call filter must allow `rt_sigprocmask`, `getrandom` and the allocator's calls. If it refuses what `pthread_getattr_np` calls (`sched_getaffinity`; on the main thread `prlimit64` and reading `/proc/self/maps`), the shell proceeds without its test of the stack.

### S5: secrecy

ξ, sk, a drawn rnd, workspace, stack and buffers stay secret except for reveals and public replies, also from the timing of shell, callbacks and caller. After a call or a copy, and before signals are let in, they are wiped from registers. After a call they are wiped from all copies but the owner's store of ξ or sk and its backups. An empty reply counts as an error.

An entry wipes its workspace and stack (proved for the binaries on calls that keep S4, tested for generated C) but not its inputs or coins. A binary clears the [free registers](../SOUNDNESS.md#terms) but for the return address and resets the flags, whereas compiled code leaves secrets in registers. If a kill, abort or crash cuts a call short, the process wipes memory and registers after the call has stopped running (a timeout does not stop it). Where the process cannot do this, it terminates and the system wipes its memory.

*Shell:* clears every general, vector and mask register that a call may change, wipes 12 KiB beneath its own frame, where the C library and the dynamic linker leave registers, and afterwards unblocks signals. Every block it frees has been wiped. The shell processes M′ and μ while signals are unblocked.

*Host:*

- its own copies;
- secrets on the heap: glibc's `free` of a neighbouring block runs in a time that depends on the first 32 and the last 8 bytes of a block ([note 000004](../../000004-fast-frodokem/writeup/5-constant-time.md)), so a stored ξ needs that much unused space before and after it, and sk, which begins with ρ, 8 bytes after it;
- swap and core dumps (the shell does not lock any memory);
- calls cut short, where a kill or an abort wipes nothing;
- x87, APX, AMX and SME state, SVE predicates, the flags on AArch64 and x18 on Android.

### The processor

The processor executes the instructions the way the model does, permits unaligned accesses and reads from code pages, and takes a time that depends only on what [our observer](../SOUNDNESS.md#assumptions) shows. Vendors promise such timing for the instructions they list, in certain modes ([ours against the lists](../lean/models/README.md#timing); the rotation of Keccak is not on Intel's list). Every claim about leakage and timing rests on these modes, also for the generated C.

*Shell:* on AArch64, sets DIT when the kernel reports it and then issues `sb` (or `dsb nsh` and `isb`); on x86-64, sets MXCSR to 0x1FBF and places `lfence` after the write and before the restore.

*Host:* speculative store bypass disabled (SSBD) on every processor that has it ([reasons and limits](../lean/models/README.md#timing)); DOITM on Intel cores that support it (user code cannot set it); DIT where the kernel does not report it; function pointers that are not signed; neither faults nor leakage through power, radiation, transient execution, silent stores or data-dependent prefetching.

### Control-flow protection

Each entry of the binaries begins with a landing pad, calls are paired with returns, and the object files are marked for IBT and shadow stacks on x86-64 and for BTI on AArch64. Callers may sign their return addresses. The model does not cover these protections; the [test stage](tests/README.md) `guards` tests them on every entry.

### Builds

Compilers can insert branches on secrets. Generated C and the shell process secrets only in builds that have passed [taint.sh](../bench/ct/README.md#taint-tracking), which also checks for secrets left in memory, and the shell only in builds that have passed the [test stage](tests/README.md) `shell`. Those two pages list the builds that passed: the generated C under gcc and clang, with the flags that `shell/Makefile` sets for it (`-O2 -ffreestanding -fstack-clash-protection -fPIC`), and the shell under gcc only. Another compiler version or flag counts as another build. Any other build first runs these tests, along with the stages `vectors` and `same` for bit-exact output. For other targets (`MLDSA_ANY_TARGET`), the generated C may branch on secrets.

In every set the entries carry the same names `mldsa_*`. The Makefile keeps them local, which lets one program link all three sets. Other builds must do likewise, across shared objects as well; otherwise the code of one set can overrun another set's workspace. The libraries on the binaries and on the C export the same names, so a process holds only one of them.

Any change to the program requires regenerating the code and rebuilding the proofs.

## Reading the binaries

`listing.s` shows each binary in the syntax of its vendor ([x86-64](65/x64/listing.s), [AArch64](65/a64/listing.s) for ML-DSA-65). The statements of the generated C appear as comments at the start of their code, with the registers that hold their variables. When the code does not follow the text line by line (loops in vector lanes, words read or written in one access), the text comes first. Instructions that address memory name the array, table, variable or argument, when it has a name. On x86-64, procedures reload pointers, counters and arguments from the frame through xmm15, to avoid [a timing effect on Zen 3 and Zen 4](../lean/models/README.md#timing). On AArch64, secrets of less than 8 bytes are loaded through v16.

    #   if (z < 8380417 && n < 256) {   [z=rsi n=rax]
    cmp rsi, 8380417                             # 25245
    ...
    #     a[n] = z;   [a=r13 n=rax z=rsi]
    mov dword ptr [r13 + 4*rax], esi             # 25281 a

LLVM disassembles `image.bin`. The places and names come from `image.map`, which the compiler writes by following the steps of the validator beside the statements of the program ([ToolList.lean](../lean/common/Small/ToolList.lean)). [listing.py](../lean/tools/listing.py) joins the two. It fails unless each procedure shows the statements of its function in the C, all and in order, and the GNU assembler, run on the text, reproduces `image.bin`. It does not check the places and names that it takes from the map. The comments are a reading aid; no theorem depends on them.

    python3 ../lean/tools/listing.py 65/x64 65/c/mldsa.c      # prints 65/x64/listing.s

The table gives the sizes of the program, the compiler and their output.

| ML-DSA-65 | lines, rounded |
|---|--:|
| the program: [Code](../lean/65/OnProgram/Code.lean), [Fast](../lean/65/OnProgram/Fast.lean), [Routines/Code](../lean/common/Routines/Code/), [KeccakProg](../lean/common/Lang/KeccakProg.lean) | 960 |
| the lowering, without its proofs: Lower, LowerStmt, VecDef, WideDef | 790 |
| the validator, without its proofs: Walk, Num, Norm, Glue, TopDef | 770 |
| register allocator, encoders and files, untrusted: ArmEnc and Tool\* but ToolList | 1,440 |
| map and listing: ToolList, listing.py | 350 |
| generated C | 1,240 |
| listing for x86-64 (6,069 instructions); for AArch64 (6,155) | 7,560; 7,640 |
