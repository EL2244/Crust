# Chained Moulin at ML-DSA-44

This folder has the program of [chained-65](../chained-65/README.md) at the parameter set ML-DSA-44: [chained Moulin](../../ideas/test-hidden/moulin-quorum.md#chained-moulin) on [the lighter layer](../../specs/moulin-lighter-layer.md), with binaries for x86-64 and AArch64 and Lean proofs about program and binaries. Committees, batches of 32 nonces, online phases, resharing and ML-KEM-768 match chained-65, while check fields, tags, late coins and the rows of the conversion of the key stay the same size. The layer takes its constants from `row44p` in [Rows44p.lean](lean/Model/Lighter/Rows44p.lean).

This folder reuses the pages of chained-65: [the guide](../chained-65/README.md), [the theorems](../chained-65/THEOREMS.md), [the rules](../chained-65/RULES.md), [the specification on bytes](../chained-65/moulin/SPEC.md), where the numbers of both parameter sets appear, and [the page on the calling program](../chained-65/moulin/caller/README.md). The sections below cover what differs. The differences that matter most are a larger statistical term in the bound on forgery, the lack of a theorem on found shares, and a rule for compiling the printed Rust.

## Theorems

The Check files for [the program](lean/Moulin/Check.lean), [the binaries](lean/MoulinBinary/Check.lean), [honest runs](../shared/chained/lean/Honest/Check.lean) and [the forms on the relation of runs](../shared/chained/lean/StepsChained/Check.lean) print the axioms behind the central theorems among the 239 listed, while [claims.txt](../claims.txt) names all of them. The theorems match those of chained-65, minus `hidden`, `On.hidden`, `Free.hidden` and the controls of their game, plus two extra lemmas on the layer.

### Bounds

The games, the caps $`q_H \le 2^{120}`$ and $`n \le 2^{59}`$, and the form of the bounds are unchanged from chained-65. The values below change in [Stmt](lean/Moulin/Stmt.lean), [QStmt](lean/Moulin/QStmt.lean), [Clock](lean/Moulin/Clock.lean), [ClockQ](lean/Moulin/ClockQ.lean) and [Sound](lean/Moulin/Sound.lean), while all other terms stay the same. The symbols follow [the proof file](../../proofs/moulin-quorum.md#10-chained-moulin).

| | chained-65 | chained-44 |
|-|-|-|
| MLWE and SelfTargetMSIS: $`\eta`$; $`\zeta`$ | 4; 724,481 | 2; 350,209 |
| factor $`L`$ on the lattice advantages, classical | 1.52 | 1.35 |
| factor $`L_Q`$, quantum | 1.54 | 1.37 |
| term of the layer for each of $`g`$, classical; quantum | $`2^{-195}`$; $`2^{-194}`$ | $`2^{-131}`$; $`2^{-130}`$ |
| constant term $`\delta_0`$, also in `sure` | $`2^{-200}`$ | $`2^{-278}`$ |
| entries of $`\mathbf{s}`$ in `sure` | $`[-4, 4]`$ | $`[-2, 2]`$ |
| distance of a sampler, for each draw, at which $`2^{81}`$ draws reach the term of the layer (in no statement) | $`2^{-276}`$ | $`2^{-212}`$ |

The term $`g\,2^{-131}`$ counts each start or clone of a key generation at each party, and stopped runs are no exception. With the factor 1.05 applied, it goes above $`2^{-128}`$ starting at $`g = 8`$, and the term $`g\,2^{-130}`$ of `secureQ` does the same starting at $`g = 4`$. One key generation among 25 parties leads to around $`2^{-126}`$ ($`2^{-125}`$ for quantum queries), and one among 128 to about $`2^{-124}`$.

A search among the $`2^{192.8}`$ challenges falls within the advantage against SelfTargetMSIS. Under [the prices of THEOREMS.md](../chained-65/THEOREMS.md#1-forgery-keys-and-shares) it exceeds the layer's term once there are $`2^{62}`$ classical queries, with $`2^{33}`$ counted per move, or by $`2^{31}`$ quantum queries. From $`2^{93}`$ queries at $`g = 25`$, below the cap, it makes the bounds for quantum queries trivial.

### Found shares

There is no theorem bounding the chance that a share is found. At ML-DSA-65, from a found share of $`\mathbf{s}_1`$ the reduction obtains a forgery: the signature with nonce 0. Here $`39 \cdot 4096`$ is larger than $`\gamma_2`$, so hints may be needed for this signature. That at most 80 are needed is guaranteed only when $`\mathbf{t}`$ satisfies a condition over all challenges, and we have no quick test for that condition. Accordingly, the secrecy of shares is proved only to the extent that `secure` implies it. The clauses in the model that deal with found keys and shares are valid only under this condition ([`Key.Hinted`](lean/Model/Vault.lean)), and the final theorems make no use of them. The modules [Iface](lean/Model/Iface.lean), [Problems](lean/Model/Problems.lean), [P44](lean/Model/P44.lean), [Sign/Bounds](lean/Model/Sign/Bounds.lean), [Sign/Assemble](lean/Model/Sign/Assemble.lean) and [PF/FilterB](lean/Model/PF/FilterB.lean) also hold definitions for ML-DSA-65, to which no final statement refers.

### Honest runs

According to [`Hon.honest_signs`](lean/Honest/Signs.lean), Assemble returns a signature that verifies if ExpandA does not run out, $`\mathbf{z}`$ is short, 80 hints at most are set (55 at ML-DSA-65) and the size of $`c\mathbf{t}_0 - \mathbf{y}_2 - c\mathbf{s}_2`$ is at most 94,953 (261,120). Key generation forms the key from triples of bits rather than pairs, so here the exception is a shortage of triples, and [`Hon.chances`](lean/Honest/Chance.lean) sets the law of the key against the uniform law on $`[-2, 2]`$. Its bounds coincide with chained-65's.

Some exceptions are not rare, and their rate has no bound in any theorem. In the tests, 1 of 400 key generations stops, and by the law of the noise no nonce is accepted in 1.5% of online phases with three nonces and in 25% of those with one (3% and 32% at ML-DSA-65). Assemble declines 4 to 7% of the responses (5 to 8%), and the noise can exceed the bound 94,953. [RULES.md](../chained-65/RULES.md#the-coordinator-and-rates-of-failure) contrasts further failure rates, and [the tests](moulin/tests/README.md) report the measured values.

### Binaries

On x86-64 the binaries are 437,904 bytes, and on AArch64 321,152 (73,281 and 65,702 instructions in 446 functions, not counting the entry code). The workspace is 1,139,056 bytes, and the stacks do not differ from chained-65's.

## Rules

[RULES.md](../chained-65/RULES.md) is binding on this program and gives its clauses in parallel with those of chained-65. A summary follows.

- **D1.** The secret is marked `44 chained`. Tasks use the kind bytes 15 to 17 and draws use 15, 17 and 18, new kind bytes go above 18, and the customization string of cSHAKE256 differs from the strings of ML-DSA-65 and -87. Stored shares of the other parameter sets come in other lengths. No game of this program involves keys of other programs.
- **D10.** The printed Rust, which the calling program does not use, is usable by a party only under [the conditions of D10](../chained-65/RULES.md#d10-code): a fresh x86-64 build with no rustc wrappers, overflow checks, PGO or LTO of any kind; level 2, `-C codegen-units=1` and `-C llvm-args=-x86-cmov-converter=false`, each as the last setting of its option, whenever rustc is called; and clean results for static reading, taint, residue and stack depth on code identical to the linked code. Values that compiled Rust leaves in registers come under this rule, and the operator is responsible for such builds.
- **Audit and conversion.** The rounding audit binds as little as in chained-65. Errors it lets through damage signatures but leave unforgeability intact. If corrupt parties convert the key falsely, the conversion is accepted with chance up to about $`2^{-147}`$ in a key generation (the term $`g\,2^{-146}`$ in `sure`), and in that event the stored shares are spoiled but unforgeability is not. If the changes made by the false conversion cancel out, the stored shares satisfy `sure`.
- **Stack of the printed C.** About 1 MB is needed, and the wipe in `step` covers 1,024,305 bytes. [The tests](moulin/tests/README.md) list the builds and entries whose depth was measured against the wipe ([depth.sh](moulin/tests/ct/depth.sh)), and no others are covered. The gcc -O3 build for x86-64-v3 reaches beyond it, as in chained-65. The binaries themselves wipe their stack and workspace.

### Printed Rust

If the flag that retains conditional moves is not set, rustc compiles the carry of a sum of shares in key generation (`j_keyTrip`) to a jump, including at the level that Cargo.toml sets (cf. [Pornin, 2025](https://eprint.iacr.org/2025/435), section 2). The jump may cover all triples, and [cmov.sh](moulin/tests/ct/cmov.sh) shows such a jump on a sample. The flag keeps conditional moves on secrets in place.

[.cargo/config.toml](moulin/.cargo/config.toml) sets the two flags for cargo only when it is started in moulin/ or a directory below it, and `RUSTFLAGS` and `CARGO_ENCODED_RUSTFLAGS` take priority over it. On a sample, [cmov.sh](moulin/tests/ct/cmov.sh) checks whether the second flag reaches rustc. The timing of the printed C and Rust is backed by the relational theorems, the type check, and tests on named builds.

## Building and tools

    for s in build audit basis lock replay generated signs; do ../check.sh $s WORK chained-44 || break; done   # 2,478 modules
    make -C moulin/binary OUT=DIR
    make -C moulin/caller GEN=../gen OUT=DIR
    moulin/caller/demo.sh DIR WORK

Commands, requirements and layout are as described for [chained-65](../chained-65/README.md#building-and-running). The calling program and the coordinator are different in the following respects.

- The public part of a stored share is 4,460 bytes and is what the coordinator receives as `KEY`. A signature is 2,420 bytes.
- In key runs a store uses between 1.5 and 2.6 MB (5.0 MB at $`N = 128`$ and $`f = 1`$), and for a batch 11 to 63 MB (18, 29 and 54 MB with 100, 25 and 5 parties).

The Python in [moulin/ref](moulin/ref) is chained-65's, set to the numbers of this parameter set. The program uses these same numbers, so the Python is not an independent reading of them. The constants of the layer are in [row.py](moulin/ref/row.py), and [margins.py](moulin/ref/margins.py) simulates the proportion of responses with more than 80 hints. [The tests](moulin/tests/README.md) target what is specific to ML-DSA-44, and their results are given for [x86-64](moulin/tests/results-x64.txt) and [AArch64](moulin/tests/results-a64.txt).

## Limits

[The limits of chained-65](../chained-65/README.md#limits) are in force here. Beyond them, for one key among 25 parties the layer's term leaves roughly $`2^{-126}`$, and the bounds for quantum queries end by $`2^{93}`$ queries. No theorem bounds a found share.
