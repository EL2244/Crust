# Lean proofs

The Lean 4 files here check proofs from [note 000012](../README.md). Roughly 9,600 files and 1.4 million lines cover around 200 of [the technical pages](../notes/README.md). Most results fall into five groups.

- **Standalone mathematics**, often checked in full: [proximity tests for Reed–Solomon codes](short-proofs/reed-solomon-polynomial-multipliers/), [sponges](quantum-proofs/sponge-quantum-indifferentiability/) and [random oracles](quantum-proofs/quantum-oracle-kit/) under quantum queries, and [Gaussian sums over lattices](shared/gaussian-sums/).
- **Hash-based signatures**: bounds on forging two of our schemes with an ideal hash, and [lower bounds](signing/plain-signature-floors/) on what stateless ones must cost.
- **Proof systems**: round-by-round soundness for many of our interactive proofs, and for some also hiding, or extraction from classical or quantum provers.
- **Ledgers and wallets**: reductions that extract a hash collision or a forgery from a chain on which money is created, spent twice or stolen, along with privacy games and wallet games. The largest development is [a model of a whole shielded ledger](shared/recursive-ledger/README.md). Most of the reductions assume that the witness behind every proof is extractable. [Two validators](../lean-index.md#a-validator-written-in-lean) start from the bytes of blocks and need no such assumption. They are for the first stage of [the logged design](../notes/systems/logged-design.md), an experimental ledger that keeps on chain the digests from which each proof's challenges are derived, so that no circuit has to derive a challenge. That stage does not merge proofs, and the results are for classical attackers, with challenges taken from a random oracle.
- **Lattice constructions**: mostly lemmas, with the security theorems on paper.

A good place to start is [the polynomial-multiplier test](short-proofs/reed-solomon-polynomial-multipliers/README.md), which shortens hash-based proofs by making each of the verifier's spot checks count for more. Its main theorems are gathered in one file, [`Statements.lean`](short-proofs/reed-solomon-polynomial-multipliers/Statements.lean). [The Lean index](../lean-index.md) lists the main theorems with their hypotheses; each folder's README describes its model, names its main theorems and states their assumptions.

## What the proofs rest on

Lean's kernel checks every theorem from its three standard axioms. Because the theorems concern models, in which a hash might be a random function or a symbol that never collides, taken alone they give no security level for an implementation. Costs are measured in queries and reruns rather than in time. There is no processor model, and nothing is proved about the prototypes' source code.

The proofs do not show that the definitions agree with the written designs, the standards and the prototypes. Their agreement depends on reading and on tests, like those of [the hash definitions](shared/hash-vectors/README.md) and [the signature definitions](shared/standard-vectors/README.md). Most theorems about a circuit take as a hypothesis that the circuit is correct or that a checking program accepts it, and most of these checkers run as compiled code. Some theorems check matrices, parameters or vectors exported from the prototypes and take the export on trust. What is assumed and trusted is listed in [SOUNDNESS.md](../SOUNDNESS.md).

Besides the library that comes with Lean, the dependencies are Mathlib, the packages Mathlib pulls in, and [note 000014](../../000014-standards/), whose definitions of Keccak, SHA-256, BLAKE2b, AES, ML-DSA and SLH-DSA the theorems name through [short adapters](shared/standards/). All other definitions and proofs belong to this note, including the hash BLAKE3 and the models of quantum attackers, one in each of several folders. Some files contain generated data or test vectors from other implementations. Where a theorem restates or adapts a published result, the technical pages cite it.

Four other notes have their own quantum models; [a table](../notes/quantum-proofs/quantum-oracle-kit.md#k9-extensions-and-a-conjecture) places their oracle lemmas next to ours. [Note 000222](../../000222-security-games-against-vcvio/Games/N000012/README.md) relates the models under the hash signers, privacy, the sponge and the oracle lemmas to that of note 000005; no theorem connects the others.

## Layout

The folders mirror the pages. For example, [`commitments/lattice-value-commitment/`](commitments/lattice-value-commitment/) has the Lean for the page [`notes/commitments/lattice-value-commitment.md`](../notes/commitments/lattice-value-commitment.md). A few folders have names of their own, and their READMEs name the page. A folder may also hold lemmas beyond those that its page uses, or a `tools/` subfolder with input lists and scripts that compute constants. Libraries and models that several pages use are in [`shared/`](shared/).

[`builds.txt`](builds.txt) has a line for each folder or subfolder that builds as a unit. The folders that it imports from follow a bar:

    delivery/ticket-kem | commitments/lattice-value-commitment

Lines that begin with `../code` are for programs that run these models beside a prototype. Each import comes from the first folder on the line that has a module of that name, with `shared/standards` and note 000014 searched last. So a folder can study a variant of another's model by supplying only the modules that differ.

## Building

[REQUIREMENTS.md](../REQUIREMENTS.md) lists the tools. The files `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` pin Lean 4.34.1 and a commit of Mathlib. From the folder above this one:

    ./check.sh one                                # the polynomial-multiplier test
    FOLDERS=delivery/ticket-kem ./check.sh one    # folders as builds.txt names them
    JOBS=16 ./check.sh full                       # all the proofs, after the dynamic tests of ../code

The script fetches the compiled Mathlib, compiles the files and runs [the checks that the notes share](../../../tools/lean/). Every declaration, named in a README or not, must depend only on Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. That excludes `sorry`, `native_decide` and `bv_decide`. Lean's kernel replays each compiled module; the full check adds two other kernels, nanoda and con-leche. Three lists serve the main theorems:

- [`claims.txt`](claims.txt) names them, with instances and broken variants.
- [`claims.lock`](claims.lock) holds a hash of each statement with the definitions under it.
- [`basis.txt`](basis.txt) lists each opaque constant and each recursion on a number under these statements, with its kind, such as a count or [a bound on steps](../SOUNDNESS.md#loop-bounds).

The full check covers about 9,700 files, those under `../code` and 59 of note 000014 included. They give about 11,750 compiled modules, since some files are compiled against several variants of a model. Build and replay use roughly 100 processor-hours, or two and a half hours with 44 jobs, and 27 GB of disk. Allow 4 GB of memory per job, and 32 GB at least: the modules listed in [`heavy.txt`](heavy.txt) need 10 to 20 GB each, and the script runs few of them at a time.

The two other kernels, and an exporter that writes proofs for them, ship with [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0); the variable `LEAN435` points to the unpacked release. In many small exports they check every declaration not marked unsafe or partial, and everything it uses in Mathlib and Lean's library. An `example` leaves no declaration, so only the build checks it. This stage needs roughly 110 processor-hours and at least 64 GB of memory, since a single kernel can use 17 GB.

To compile without the checks, run `lake exe cache get` once in this folder, and give [`build.py`](build.py) folders or single files:

    python3 build.py -j 4 commitments/lattice-value-commitment
    python3 build.py short-proofs/reed-solomon-polynomial-multipliers/Statements.lean

For a single file it prints what Lean reports, such as the output of `#print axioms`. Compiled modules are kept in `_build`, and only what has changed is compiled again.

## Running a model

Some files have a `main`, which runs a model on examples. Such a run is a test and proves nothing. For instance, `EmptyStartRun.lean` takes the ledger model from an empty chain through a deposit, a shielded payment and a withdrawal, taking their proofs as accepted. It runs for about ten minutes:

    python3 build.py --run shared/recursive-ledger/EmptyStartRun.lean

Any arguments go after the file name, and the file or its folder's README lists them. Searches, and tests with real signatures, are slow in the interpreter. With `--exe` in place of `--run`, the program is compiled to native code first, and kept under `_build/bin`:

    python3 build.py --exe shared/recursive-ledger/LaneNetTest.lean

The first such program that imports Mathlib also compiles Mathlib's own code, which takes about an hour of processor time.

[`runs.txt`](runs.txt) gives a command for each of these programs, and [`runs/`](runs/) holds what they print. `python3 runs.py` repeats them all and compares the outputs, as the full check does. It can also do single runs:

    python3 runs.py AttackTraces-all JoinRun
