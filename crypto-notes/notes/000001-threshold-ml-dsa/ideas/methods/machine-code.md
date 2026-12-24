# Security proofs down to machine code

This page carries a forgery bound down to the bytes that a processor runs, in a game that includes timing and the memory a call leaves behind. Start with [the page on formal verification](formal-methods.md). [The proof file](../../proofs/machine-code.md) has the statements, plus a list of everything that is trusted.

Refinement proofs go no further than source code. They say which values a program computes and are silent on how long it takes, on what it leaves in memory, and on what the compiler emits from it. These gaps matter with a shared key. A coalition that holds $`f`$ shares is only one share short, and that gives a small leak at one honest party real weight. If the game shows the adversary what the processor shows, and the proof checker takes the compiled bytes as its input, a security theorem can cover the binary. The rest of the page builds that link, beginning with the smallest case.

## A branch introduced by the compiler

Shares are added modulo a prime $`p`$, and a sum $`x \lt 2p`$ is reduced branch-free, by subtracting $`p`$ and adding it back under a mask computed from the sign bit. The source language, which the next section describes, expresses this as:

```
proc j_csub (x : u64) (p : pub u64) : u64 {
  let c : u64 := x -% p;
  return c +% (p & (0 -% (c >> 63)));
}
```

The operators `-%` and `+%` wrap modulo $`2^{64}`$. A printer emits Rust for such programs line for line, and the output passes a proof about values. The compiler sees through the mask all the same. With rustc 1.99 at optimization level 2, one such subtraction in the key generation of [a form of majority Moulin](../test-hidden/moulin-quorum.md) at ML-DSA-87 becomes a jump:<sup>[measured](../../machine/model-tests/results.out)</sup>

```
add rsi, rax      ; the sum of two shares
mov rax, rsi
add rax, rdx      ; less p
js  .LBB116_18    ; jump on the sign
```

From the jump one can tell whether a sum of shares of key material was at least $`p`$. In this build the jump falls in the scalar tail of a vectorized loop and runs twice in a key generation,<sup>[measured](../../machine/quorum-87/README.md#compiled-rust)</sup> and [the compiler flag that our crates set](../../code/README.md#how-do-i-run-it) gets rid of it. [Experiments on compiled Rust](../../code/experiments/attacks-general/compiled.py) find the same for a norm and, for a selection from a table, an address that depends on the key. A test, on the other hand, covers one build and the paths it executes, and a different compiler release may put such a branch somewhere else ([Pornin, 2025](https://eprint.iacr.org/2025/435), section 2). A theorem needs to cover all paths through the bytes that run.

## Leakage in the game

The first step is at the level of source code. The parties are written in a small language embedded in Lean that provides unsigned words, arrays, bounded loops and non-recursive procedures. The inputs to a call are byte strings. One of them is the party's *store*, made up of a public part and a secret part. The semantics assigns each call a list of *events*:

| Event | What it holds |
|-|-|
| leak | what time can depend on: branch conditions, loop bounds, indices, lengths, shift amounts, operands of divisions, and upper halves of 64-bit factors, since some multipliers end early |
| hash | the lengths of input and output of a hash call |
| reveal | values that the program makes public on purpose |
| commit | the new store |
| reply | the message that leaves |
| fault | an overflow, or an access out of bounds |

The forgery game runs these calls where it would otherwise run an ideal party. Every event goes to the adversary except the secret parts of stores and replies, and a fault is scored as the adversary's win.

That puts simulation of the leakage among the proof's obligations, and a type system keeps it cheap. Every variable carries one of two labels, public or secret, and a leak is never allowed to depend on a secret. Secrets become public solely at points the program declares, through a `reveal` or inside a commit, for instance when a party branches on whether a tag was valid. In a well-typed program all secrets can be set to zero, with the public value from the real run supplied at each reveal or commit. If the real run hits no fault, the resulting *erased run* follows the same branches and reads the same indices.<sup>[Lean](../../machine/shared/all/lean/Lang/Erase.lean "Threshold.Lang.eraseEntry_follows")</sup> The adversary can compute the erased run unassisted, by making some hash queries, which leaves the leaks with nothing to tell it beyond reveals, commits and replies.

This is where a theorem and a timing test part ways. A test takes the programmer's word that values marked public are public. In the game the adversary is handed every revealed value, and the simulator has to come up with it without the key, so nothing the code declares public is left out of the bound. This puts a constraint on the code. The Moulin programs read field elements as digits of a hash block rather than through a rejection loop whose iteration count would be visible, and [the small bias](../../proofs/moulin-quorum.md) that results costs a factor of 1.05 on classical queries.

## The processor model

The second step swaps the program for bytes. The processor is the model of [note 000015](../../../000015-processor-model/README.md), which has registers, flags, memory addressed by byte and decoders for x86-64 and AArch64, and is proved there to refine the Sail models of both architectures. On top of it, [one file](../../../000007-verified-ml-dsa/lean/shared/Machine/Step.lean) gives a step under the calling convention and [another](../../machine/shared/all/lean/Processor/Call.lean) a call, 192 lines together. A call receives its byte strings, a stack, and a *workspace* that holds its arrays. It fetches, decodes and executes, raising events of the same kinds as a program does:

- An instruction discloses its address, the addresses it reads or writes, which way a branch went, the operands on which the model lets time depend, and any value it pushes.
- A call out to the calling program (for a commit, a reveal or a reply) discloses the flags and the general and 128-bit registers that the convention names.
- The return discloses these registers, the stack and the workspace.
- An instruction outside a list of forms, an access outside these memory ranges or an incorrect return is a fault.

The rule for the return follows [Arranz Olmos et al., 2024](https://eprint.iacr.org/2023/1713) and makes erasure of secrets part of the game. A share left behind in a register, on the stack or in the workspace goes to the adversary, so no proof exists for code that fails to erase it there. Another theorem says that what is left there is all zeros, apart from the registers that belong to the caller.<sup>[Lean](../../machine/quorum-65/lean/MoulinBinary/End.lean "Threshold.Moulin.On.carried")</sup> The inputs, and a store held in memory, stay where they are and are not disclosed.

Each move also lets the adversary choose the processor and where code, stack and arrays are placed, out of the layouts that keep these ranges disjoint. It also decides what the call will find in free memory and free registers, and this may be any function of the call's inputs, including the secret ones.

## An untrusted compiler with a proved validator

A compiler in three parts produces the bytes. One part, a proved function, lowers each procedure to structured code that works on words and flat memory. Another, an unproved tool, allocates registers and emits bytes accompanied by hints. The third part, a proved *validator*, decodes the bytes with the model's decoders and checks them against the structured code. It reasons on a small machine of eighteen operations, and [a theorem](../../proofs/machine-code.md#5-the-proof) makes each of its steps a step of the model. As one step of the proof, Lean's kernel runs the validator over the entire binary (457 kB for a party on a quorum, on x86-64). If the tool's bytes or hints are wrong, the proof does not go through. The checked bytes for the subtraction of $`p`$ above contain the mask as the source has it:<sup>[computed](../../machine/model-tests/results.out)</sup>

```
sub rax, r11      ; less p
mov rdx, rax
shr rdx, 63
xor ecx, ecx
sub rcx, rdx      ; the mask
mov rdx, r11
and rdx, rcx
add rax, rdx
```

Each proved part returns a *leakage transformer* too, in the style of [Barthe, Grégoire, Laporte and Priya, 2021](https://eprint.iacr.org/2021/650). It receives the layout and the lengths, reads the leaks of the source in sequence, and outputs those of the target. An index 7 into an array of 8-byte words at address 4,096 is mapped to the address 4,152, and a branch bit to the addresses of the instructions on the matching side. The transformer has no access to the contents of a store or a message.

The step from binary to program is then a short reduction. The wrapped adversary passes each move of the inner adversary to the game on the program and runs the answer through the transformer, and it wins whenever the inner one does. Hence, on layouts that keep the ranges disjoint and for inputs of up to $`2^{31}`$ bytes, the binary satisfies the bound of the program, with no loss in probability or queries. As a control, a small program compiled in this way, with a smaller stack, meets the theorems on leakage and wiping in single calls, and its binary fails them once a few changed bytes put a branch on a secret in the place of a conditional move or drop one wipe.<sup>[Lean](../../machine/shared/all/lean/MoulinBinary/Controls.lean "Threshold.Processor.Control.Twin.holds, branch_fails, wipe_fails")</sup>

## Results

Two forms of majority Moulin with [short online phases](../test-hidden/moulin-quorum.md) are the main cases. *Chained Moulin* needs answers from all signers of a batch. *Moulin on a quorum* makes do with answers from any sufficiently large set of the holders of the batch, $`T`$ of them approving.

The adversary controls the network and the coordinator. It holds as many as $`f`$ parties of each committee, chosen at the start. It may also clone or reset a bounded number of honest parties (past that number nothing is claimed, under any key). Everything the processor model shows is visible to it. A party's first answer as an approver of a request counts as its approval.

The probability that a message gets a signature although no $`T - f`$ honest parties of the same committee approved it does not exceed [the bound of the program](../../proofs/moulin-quorum.md). That bound reduces to MLWE, SelfTargetMSIS and ML-KEM in the random oracle model, and it also needs a premise about the largest probability of a single ML-KEM ciphertext.<sup>[Lean](../../machine/chained-65/lean/MoulinBinary/End.lean "Threshold.Moulin.On.secure"), [Lean](../../machine/quorum-65/lean/MoulinBinary/End.lean "Threshold.Moulin.On.secure")</sup> On a quorum, [adaptive forms](../../proofs/moulin-quorum-adaptive.md) let the adversary corrupt parties between two calls. Four qualifications follow, on termination, hash functions, correctness and crashes.

### Termination

A run is [a relation that counts no steps](../../proofs/machine-code.md#6-runs-without-a-count-of-steps). A call that never ends counts as a fault, and a fault is a win for the adversary. The theorems on single calls exclude faults, which gives termination and no useful bound on time. A game needs the call as a program that asks oracles, and takes one that is chosen to give the events of the call. The main bounds hold for each program that gives the events of the calls that end.<sup>[Lean](../../machine/shared/quorum/lean/Steps/End.lean "Threshold.Moulin.Free.secure"), [Lean](../../machine/shared/chained/lean/StepsChained/End.lean "Threshold.Moulin.Free.secure")</sup>

### Hash functions

The binary contains ML-KEM. Its code, including the Keccak it contains, runs instruction by instruction in the game, so the proof trusts no ML-KEM library. Hash calls other than those of ML-KEM are the random oracles of the proof, taken to be independent of that Keccak. On entry to such a function, the model queries the oracle, writes the answer and returns. A theorem about individual calls lets the bytes run the hash code they carry at those points. The outputs are the same as with SHAKE as the oracle, and nothing leaks except addresses and lengths.<sup>[Lean](../../machine/quorum-65/lean/MoulinBinary/End.lean "Threshold.Moulin.On.carried")</sup> [A further link](../../proofs/sponge.md) handles classical forgery on a quorum by running the sponge code in the game itself, on a random permutation, which adds terms and one more premise about ML-KEM.

### Functional correctness

A program that refuses all calls would satisfy every bound on forgery. Hence further theorems state that the binaries follow the specification call by call, which excludes a party that refuses, and that a signature they assemble verifies unless a sampler of the verifier exceeds its bound.<sup>[Lean](../../machine/quorum-65/lean/MoulinBinary/End.lean "Threshold.Moulin.On.joins, assembles")</sup> By a third theorem, a response that passes the tests of assembly gives a signature, which rules out an assembler that refuses.<sup>[Lean](../../machine/quorum-65/lean/MoulinBinary/Signs.lean "Threshold.Moulin.Hon.Bin.asm_returns")</sup> Runs with no cheater and no [blank ML-KEM key](../../proofs/moulin-quorum.md#9-attacks-outside-the-premises) are proved to terminate, outside listed events, on the parties' programs and with a coordinator written as a function.<sup>[Lean](../../machine/shared/quorum/lean/Honest/Check.lean)</sup> The yield of a batch is [measured](../../benchmarks/designs/moulin-quorum.md).

### Crashes

The Moulin programs keep their stores in memory, and their calls run to completion: an interrupted call ends its process, by a rule for the caller. The memory of an interrupted call is not shown.

### Programs covered

Table 1 lists the programs.

| Program | ML-DSA | x86-64; AArch64 | Games on the binaries |
|-|-|-:|-|
| chained Moulin | 44, 65 | 438; 321 kB | forgery and sound shares; secret shares at 65 only; static |
| Moulin on a quorum | 65, 87 | 457; 334 kB | forgery and sound, secret shares; static or [adaptive](../../proofs/moulin-quorum-adaptive.md); forgery also with the sponge |
| its coordinator's decisions | 65, 87 | 442; 325 kB | [on true inputs and ideal links](../../proofs/moulin-quorum.md#6-an-outcome-and-no-false-name), no honest party is named, and a quorum of honest holders who are ready and answer each call before the next deadline, $`T`$ of them approving, brings one phase to its result, which need not be a signature; static, classical, one phase at a time on a batch, clones within the bound, no claim of constant time |

**Table 1.** All rows use one language, one model and one validator. The parties run [a lighter layer](../test-hidden/moulin-lighter-layer.md) of Moulin's signing steps. The single ML-DSA signer of [note 000007](../../../000007-verified-ml-dsa/README.md) uses a smaller form of them, with no store, on the same step of the processor model. Sizes are at ML-DSA-65, and the coordinator's row adds two binaries. A phase is the run of one request. Shares are [sound](../../proofs/moulin-quorum.md#4-keys-shares-and-disputes) if they match one key. Rows that list forgery have it for classical and quantum queries under static corruption, and it means a signature on a message that was not signed. [The proof file](../../proofs/machine-code.md#4-games-on-binaries) links the theorems.

## Comparison with the proofs from Rust

The two routes to code reach different results, and neither subsumes the other.

| | From Rust | Down to the binary |
|-|-|-|
| reaches | most crates, in whole or in part | the rows of Table 1 |
| source | Rust, through two established translators | a language of our own, printed also as C and Rust |
| trusted below the source | translators, compiler, ML-KEM library | the processor model, a script that compares bytes, linker and loader; printer and compiler for the calling program |
| time, and wiping of registers, stack and workspace | tested | in the game |
| running time of the reductions | [counted in Lean](../../lean/GUIDE.md#counted-reductions) for some games | read and not counted; run literally, static and adaptive ones alike take exponential time; [by our reading](../../proofs/moulin-quorum-adaptive.md#6-the-work-of-the-solvers), the main classical ones on a quorum run 4 to about 260 honest calls for each call if tables are drawn as they are read and values kept |

The programs of Table 1 have their own bytes and rules. No theorem here covers a crate of [the code folder](../../code/README.md) or the specification of majority Moulin, and a build from the printed C or Rust again trusts the printer and compiler.

The bounds for Moulin are weaker than those of [its model](../test-hidden/moulin-majority.md#security) in four respects.

- *Loss.* Over ideal channels the model loses roughly half a bit relative to the lattice problems for one key; it also reduces to key-only forgery of ML-DSA-65. The programs at ML-DSA-65 lose a factor of 1.6 to 1.8 (from the constants [on a quorum](../../proofs/moulin-quorum.md#2-assumptions-and-counts) and [in chains](../../proofs/moulin-quorum.md#10-chained-moulin)), times the number of starts and clones of key generation at all parties. That number is at most $`N`$ for one clean attempt; on a quorum [a second form](../../proofs/moulin-quorum.md#fewer-guesses-and-one-oracle) counts it as one, among committees of a single size. The step to SelfTargetMSIS with one oracle, made on a quorum, raises the factor on that problem to 2.05, or 2.24 for quantum queries; a second classical form keeps the factor at the price of a further term. Quantum queries under adaptive corruption also incur [a guess of the corrupt sets](../../proofs/moulin-quorum-adaptive.md#quantum-queries-by-a-guess).
- *Notion and channels.* Approvals from several requests accumulate, which is [a weaker notion of forgery](../../proofs/moulin-quorum.md#1-the-game). At ML-DSA-65 the channels use ML-KEM-768 in place of ML-KEM-1024.
- *Key lifetime.* The forgery games end at $`2^{59}`$ adversary moves, which falls short of a long-term key. The bounds on the crate reach [about 2<sup>63</sup> signatures](../test-hidden/moulin-majority.md#from-the-model-to-the-code), under the sealed layer only where nothing is cloned, no draw repeats and callers cap the starts of runs, with the reduction's work not counted.
- *Queries.* Chained Moulin stops at $`2^{120}`$ hash queries. With the search among challenges priced in at uncapped depth, and a thousand starts of key generation, the static bounds for quantum queries are trivial from [$`2^{91}`$ at ML-DSA-44](../../proofs/moulin-quorum.md#10-chained-moulin), and from [$`2^{107}`$ at ML-DSA-65 and $`2^{122}`$ to $`2^{123}`$ at ML-DSA-87](../../proofs/moulin-quorum.md#8-concrete-bounds).

## Performance and size

A few loops in the binaries use 128-bit lanes, and nothing uses wider vectors. With packed batches of 32 that are used up, a party signs at 17 of 25 in [0.07 s on a quorum and 0.09 s chained](../../benchmarks/designs/moulin-quorum.md); [packed Moulin's crate](../test-hidden/moulin-packed.md) does so in [0.06 s](../../benchmarks/README.md). Over a batch at that size, chained Moulin's binary is slower than gcc's build of the printed C by a factor of 1.3, and slower than clang's build with AVX2 by a factor of 2.3.<sup>[measured](../../machine/chained-65/moulin/tests/times-x64.txt)</sup>

For Moulin on a quorum the forgery statement grows from 793 lines of this note for the program to [954 for the binaries](../../machine/statements/quorum-65-secure.txt). The second draws in turn on lines of four other notes, which [the proof file](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) counts, among them 4,792 lines of note 000015. A reader who trusts Sail's models and note 000015's patches to them [can skip most of these](../../proofs/machine-code.md#9-the-models-origin-gap-evidence). The reductions and the leakage transformers, which must be read to judge their running time, add 7,023 and 1,904 lines beyond that statement; the transformers' lines also lie beyond the statements on single calls.<sup>[computed](../../machine/statements/counts.out)</sup>

## Trusted components

- **The calling program.** It stores shares, draws random coins, collects approvals, prepares each call, and erases coins, inputs, discarded stores and the registers that the code cannot name. A party of Moulin on a quorum runs [626 lines of C](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) as its caller. No proof covers that text. A second, proved program supplies its hashes and most of its byte tests. The coordinator's row trusts additional C.
- **Timing as modelled.** Vendors guarantee data-independent timing only for listed instructions in special modes. Read strictly, Intel's list lacks the rotations of Keccak ([Arranz Olmos et al., 2025](https://eprint.iacr.org/2025/759), section 4.2). Our caller enables Arm's mode where the system offers it. It does not set Intel's, which requires a privileged write. [Note 000002](../../../000002-fast-p521-p384/writeup/13-constant-time.md) measures differences of a handful of cycles that depend on loaded values, on Ice Lake, Zen 3 and Zen 4. That is why the x86-64 binaries load most words of eight bytes through a vector register. On most of Intel's cores the caller also asks the kernel to disable speculative store bypass, which stops the prefetcher of Emerald Rapids and Granite Rapids in the runs of that note; on the other cores the operator disables it. Without this, [a probe](../../bench/ct/README.md#secret-words-as-addresses) that plants addresses in secret words finds them used in transient execution on eleven cores, and followed by the trained prefetcher of Emerald Rapids and Granite Rapids. With it, the probe finds none in entire calls on ten of the cores, but on Zen 2 most cases persist. No theorem covers these measures. In the modes that the caller sets, [timing tests](../../bench/ct/README.md#the-proved-binaries) on twelve server cores find no difference in entire calls, and up to 1.2 cycles in four procedures on Zen 5. Speculation, data-dependent prefetching, power and faults are not modelled.
- **The processor model and the call.** Note 000015 proves that its decoders and steps refine the Sail models, tests them against processors and QEMU, and [lists what stays trusted](../../../000015-processor-model/SOUNDNESS.md). Across all distinct instructions in our binaries, its decoder matches LLVM's disassembly and its steps match a processor.<sup>[measured](../../machine/model-tests/results.out)</sup> Our model of the call sits on top of it (conventions, memory ranges, calls out, hash functions as oracles and the return). Its composition with runs of Sail, whose theorems have conditions that ours do not state, is not proved ([the evidence](../../proofs/machine-code.md#9-the-models-origin-gap-evidence)).
- **Steps argued on paper.** The games do not run the hash code behind the oracles (save for the sponge), memory left behind by other calls, or failed writes. The first two are covered on single calls by [Theorem 2](../../proofs/machine-code.md#3-single-calls), a failed write by no theorem, and [the step to the games](../../proofs/machine-code.md#7-joins-on-paper) by an argument on paper.
- **The standards.** These theorems use FIPS 202 to 204 and SP 800-185 as defined in [note 000014](../../../000014-standards/README.md), which tests its definitions against the published vectors. The verifier and ML-KEM are rewritten as programs that query oracles and read bounded streams. The verifier is [proved to return the standard's value](../../proofs/machine-code.md#9-the-models-origin-gap-evidence) unless a stream runs out or, at ML-DSA-87, $`M'`$ is empty. ML-KEM is [tested](../../machine/kit/kem.py) through the printed code, on NIST's vectors and against a stock library. SHAKE, cSHAKE256 and the verifier are [proved equal](../../machine/bridge/README.md) to [the transcription used by the other proofs](formal-methods.md#fips-204-in-lean), the verifier at its bounds on streams and except for the empty $`M'`$ at ML-DSA-87.

## Related work

Games that expose leakage, and the route from a secure specification through correctness and non-interference down to machine code, are the work of [Almeida, Barbosa, Barthe and Dupressoir, 2013](https://eprint.iacr.org/2013/316) and [2016](https://eprint.iacr.org/2015/1241). The 2016 paper emulates leakage by dummy executions (sections 4.4 and 5) and outlines leakage that is simulated from public inputs and outputs (section 8), the idea of our erased run. Their work builds on the program counter model of [Molnar, Piotrowski, Schultz and Wagner, 2005](https://eprint.iacr.org/2005/368). [Barthe et al., 2020](https://eprint.iacr.org/2019/926) establish that a C compiler preserves constant time. Arranz Olmos et al. (2024) carry out erasure as a pass in the [Jasmin](https://doi.org/10.1145/3133956.3134078) compiler (Almeida et al., 2017), and type systems like ours are used for Jasmin code. Validating an untrusted register allocator after the fact follows Rideau and Leroy (CC 2010) and [CryptOpt](https://doi.org/10.1145/3591272) (Kuepper et al., 2023).

A different line of work joins security proofs to code. [Affeldt, Nowak and Yamada, 2009](https://eprint.iacr.org/2009/322) play the game of a pseudorandom generator on its MIPS assembly (section 3.2), and [Ye et al., 2017](https://arxiv.org/abs/1708.08542) compose game, C program and compiler in Coq for HMAC-DRBG. Jasmin implementations of [encryption from AES](https://eprint.iacr.org/2023/185) (Haselwarter et al., 2024), [ML-KEM](https://eprint.iacr.org/2024/843) (Almeida et al., 2024) and [hash-based signatures](https://eprint.iacr.org/2026/134) (Barbosa et al., 2026) are connected to machine-checked proofs. For ML-KEM, [Arranz Olmos, Barthe, Blatter et al., 2025](https://arxiv.org/abs/2511.11292) prove in Rocq that Jasmin's compiler preserves IND-CCA security, within a general framework for games under compilation. For ML-DSA, [Libjade](https://github.com/formosa-crypto/formosa-libjade) pairs Jasmin code with an EasyCrypt specification and proves that specification unforgeable for hedged signing with leakage. Also for ML-DSA, [note 000007](../../../000007-verified-ml-dsa/README.md) proves a single signer unforgeable on its binaries, with a smaller form of our language, call and compiler, on the same processor model. [OwlC](https://eprint.iacr.org/2025/1092) (Singh, Gancher and Parno, 2025) compiles protocols along with their proofs, and lets code declassify only values that are public in the proved protocol (section 5.2). [CatCrypt](https://eprint.iacr.org/2026/604) (Spitters, 2026) goes from Rust code to security proofs in Lean, and threshold ML-DSA appears in its list of covered protocols. [AlphaProof Code](https://google-deepmind.github.io/code-verification/) (Google DeepMind, 2026) verifies, on machine code, that Signal is secure. [Erbsen et al., 2024](https://doi.org/10.1145/3656446) and [mldsa-native](https://github.com/pq-code-package/mldsa-native) prove code correct on decoded bytes. [Conoly, Erbsen and Chlipala, 2025](https://arxiv.org/abs/2504.15550) and [Mazzucato et al., 2025](https://arxiv.org/abs/2505.14348) prove constant time on machine code, and [CryptoBap](https://arxiv.org/abs/2308.14450) (Nasrabadi, Künnemann and Nemati, 2023) extracts models of protocols from binaries for ProVerif and CryptoVerif. The work described here takes security proofs to threshold signers, down to the bytes.

## Further material

[Statements, route of proof and trusted parts](../../proofs/machine-code.md), [the sponge](../../proofs/sponge.md), [the language](../../machine/LANG.md), and [the folder containing Lean, programs and binaries](../../machine/README.md).
