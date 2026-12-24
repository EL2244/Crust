# Proofs of the Go implementation

Most of the [exported functions](#exported-functions) for P-384 and P-521 in the [Go implementation](../../../go) of [this note](../../../README.md) come with proofs that they compute ECDSA and ECDH as the standards define them and generate keys by rejection sampling. Verification is proved up to a fallback, `standardVerify`, which defers to the standard library when a check is inconclusive, and key generation is followed through three draws. For the calls listed, the functions are also proved to clear their *workspace*, the scratch memory that a call obtains from a `sync.Pool`. The theorems apply to the default build for Linux on amd64 and arm64, outside FIPS mode, within the bounds given in the table of exported functions.

The proofs come in [four layers](#four-layers-and-their-join): `Math` for a model of the method, `Trace` for the calls the Go code makes, `Words` for its word-level code and `Asm` for its assembly routines. `Seam` joins the last three: whenever the calls of word-level code and of assembly are runs of their Go source text or of their machine code in memory, the results, and the zeros in the field elements of a workspace, hold, subject to [the exceptions listed](#four-layers-and-their-join) for `Seam`.

The proofs of constant time go layer by layer. They cover the functions on words and the assembly routines that Go calls, apart from the exceptions named below. They also cover the [sequence of calls](#sequence-of-calls) over those functions, up to rejections and repeated draws. For timing, the layers are tied together by a trusted table of the names, sizes and overlaps in the calls between them ([below](#the-interface-between-layers)). There is no theorem of equal [timing traces](../../../writeup/14-assurance.md#the-correctness-statement) for an entire exported function, nor any such proof for compiled Go. The parts with [tests only](#only-tested) are listed below.

Lean's kernel accepts every theorem without compiled evaluation and without axioms other than the standard three. The main [trusted](#trusted) parts are the terms of the statements for the curves and schemes, the standards of note 000014 to which theorems tie them, the definitions that join the layers, [the processor model](../Machine/README.md), our semantics of Go with the two *printers* that write Go code out for Lean, the compiler, the runtime and named parts of the standard library. The results of the routines, other than `drainSlowly` (a loop of zero stores), are [carried over](../../sail/README.md) to two public Sail models in patched form, under assumptions about the system; timing and [a few other points](../../sail/README.md#what-is-not-proved) are not covered. The layers above `Asm` rely on the routines' contracts as stated in our model, not in Sail's.

Lean reads the Go code as Go's own tools present it (go/ssa for `Trace`, syntax trees typed by go/types for `Words`). For the assembly, it reads a disassembly of the bytes that Go links. Reading Go this way is useful beyond these curves, but our definitions cover only the forms and callees that the package uses.

The docstrings of the main theorems begin with `STATUS`. [`statements.txt`](statements.txt) collects their statements together with our definitions beneath them, other than the programs that are read (the four statements of [`Asm/Text.lean`](Asm/Text.lean) appear cut or by hash only), and [`check.sh`](#the-check) rebuilds everything from the package.

## Four layers and their join

The model that `Math` proves correct has [signed combs](../../../writeup/05-fixed-base.md#signed-combs) for G and for points whose tables are kept, the [comb with one sign per base](../../../writeup/04-variable-base.md#one-sign-per-base) for a point used once, and the first candidate nonce of RFC 6979. The keys in `Math/Witness.lean` are the test keys of that RFC (A.2.6 and A.2.7). `Trace` shows that the package makes the calls of that model, and `Words` and `Asm` prove the callees.

| directory | input | result |
|---|---|---|
| `Math` | no code, only a model of comb.go and nonce.go (`Check/Model.lean` on `../SmallBase/Check/Rows.lean`, `Math/Nonce.lean`) | for the comb [layouts](../../../writeup/04-variable-base.md#additions-on-and-off-the-chain) in use (how each comb arranges its tables, teeth and columns), the model, given the arithmetic modulo n, computes ECDSA (verification up to [the fallback below](#exported-functions)), ECDH and the first candidate nonce of RFC 6979; no secret scalar results in an addition with equal x-coordinates |
| `Trace` | the package in go/ssa form, run on public numbers with words treated as opaque | the calls a function makes to field, scalar and hash functions agree with the model, respect the bounds the callees require and are made without a panic; `Trace/Link` rephrases the requirement on each callee on words as the relation proved in the next two layers |
| `Words` | the word-level code as Go's parser and type checker give it, for amd64 and arm64 | each such callee computes its function on numbers; branches, addresses, shift counts and divisions are independent of data; exceptions below |
| `Asm` | linked bytes, read through objdump | each routine computes its function, with branches and addresses that do not depend on data, on [the listed arguments](Asm/README.md#theorems) and under the processor model of [note 000015](../../../../000015-processor-model/README.md), whose modules are named `Isa`; the exceptions are given below |
| `Seam` | the calls of `Trace`, the texts of `Words`, the code of `Asm` | the results of `Trace`, and the zeros that it shows in the elements of a workspace, hold where each callee runs as text or machine code on any [admitted layout](#the-interface-between-layers) (placement of data and of *cells*, the words of a workspace) in memory, the routines that an inversion calls included ([`Seam/All.lean`](Seam/All.lean)); exceptions below |

The last three rows have these exceptions:

- `Words`. For `touch`, which reads ahead the entries that a public lookup will need, it is shown only that it ends and writes nothing. There is no theorem on timing for it, for the inversion of public numbers or for DER. Timing may depend on the digit, which is public, in the table lookups `pick` and `entry`. For the Go code around the routines of an inversion, the statement on timing assumes that the routines write only into the objects passed to them (`Tame`, a premise that [`Words/Tame.lean`](Words/Tame.lean) shows can be met).
- `Asm`. No theorem covers `cpuModel` or `implementer`. The statement on branches and addresses leaves out the inversion of public numbers, and shift counts are not observed.
- `Seam`. Go's operators, `copy`, `clear` and `make` keep their plain meaning. The hash function, `standardVerify` and the pool are assumed. Stand-ins (functions that the theorems use in place of a callee, as for `xorPad`) and the functions read as empty, such as those that [only clear](#functions-that-only-clear), are not run. Nothing is carried over on timing, DIT, the [pinning of the goroutine](#dit-and-pin) or [garbage](#garbage), the objects that the package allocates.

[`Trace/Standards.lean`](Trace/Standards.lean) relates the terms used in the statements to SP 800-186, SEC 1, RFC 6979, RFC 2104 and FIPS 180-4 [as note 000014 defines them](../Protocol/Standards/README.md). Some statements on signing and nonces also admit a key that is zero or not below n. The documents define no signature for such a key, and these theorems do not tie that case to them. DER is defined in [`Protocol/Der.lean`](../Protocol/Der.lean) and [proved equal](Trace/Standards.lean) to the encoding by X.690 in that note, for numbers of at most 800 bits.

## Exported functions

Each row holds for eleven configurations of the default build for Linux, with FIPS mode and BoringCrypto disabled. A configuration pairs a curve with a backend, the arithmetic for one kind of multiplier (`field` in the code). Both curves have five: the portable backend (selected on amd64 when AVX2 is absent), AVX2, IFMA with four-lane multiplications, IFMA with eight-lane multiplications, and a single configuration for NEON or SVE2. P-384 adds the backend in 64-bit words for Apple's cores.

The package is read with a function set by `AroundSecrets`. `pin` calls this function after the goroutine is [pinned](../../../go/README.md#pinning-the-goroutine), which means that the runtime does not stop it, and `unpin` calls it before the goroutine is released. When no function is set, which is the default, [`Trace/Unhooked.lean`](Trace/Unhooked.lean) reads `pin` and `unpin` alone and shows that they pin and release the goroutine.

| functions, called in sequence | statement ([`Trace/Says.lean`](Trace/Says.lean)) | left to the standard library |
|---|---|---|
| `NewPublicKey`, `PublicKey.VerifyRaw`; the function `VerifyRaw` | the ECDSA verification result, for digests of 128 bytes or fewer (an empty digest is rejected); the fallback is reached only if the private key is one of at most 240 values determined by the digest and signature (4·columns·tables of G's layout; 4·columns, at most 32, for a key used once) | that the key is a point, `standardVerify` |
| `VerifyBytes` | the same, for every byte string as the key: anything but the uncompressed encoding of a point is rejected | `standardVerify` |
| `VerifyASN1` (method and function) | for the same digests, the result on r and s for the DER encoding of two numbers; every other byte string is rejected | as for `VerifyRaw` |
| `ParsePrivateKey`, `SignRaw` | for digests of up to 128 bytes, the ECDSA signature under the first candidate nonce of RFC 6979 with 32 additional random bytes; no error unless the key or the candidate is out of range, the digest is empty, or r or s is zero | the block function of SHA-2 and its saved states (the chaining value is bytes 4 to 67), crypto/rand |
| `ParsePrivateKey`, `Sign` with a source of randomness and no options | the signature of the row above in DER, for digests of up to 128 bytes | as for `SignRaw` |
| `ParsePrivateKey`, `Sign` with a source and the curve's hash function (SHA-384, SHA-512) as options | the same, and an error for a digest of another length up to 128 bytes ([`Trace/Signer.lean`](Trace/Signer.lean)) | as for `SignRaw`; `crypto.Hash.Size` |
| `ParsePrivateKey`, `Sign` without a source and with the curve's hash function | the same without additional bytes, and an error for a digest of another length up to 128 bytes | as for `SignRaw`; `crypto.Hash.Size` |
| `ParsePrivateKey`, `ECDH`; `NewPeer`, `ECDHWith` | the x-coordinate of the scalar multiple, for every choice of the 32 bytes drawn for the [random scale](../../../writeup/04-variable-base.md#random-scale) of the peer's tables, which hold a point (x, y) as (xF², 2yF³) for an F that depends on these bytes | that the key of the peer is a point, crypto/rand |
| `ParsePrivateKey`, `ECDHBytes` | the same, for every byte string as the peer: anything but the uncompressed encoding of a point is rejected | crypto/rand |
| `ParsePrivateKey`, `PublicKey`, `Public` or `PublicKeyBytes` | the encoding of [d]G is passed to crypto/ecdsa, or returned (for `Public`, from a workspace that is clear) | parsing the encoding |
| `ParsePrivateKey`; `NewPrivateKey`, `Bytes` | precisely the scalars in [1, n − 1] are accepted (by `ParsePrivateKey` as bytes of the right length); after `NewPrivateKey`, `Bytes` returns the scalar and the key yields the candidate nonce of `SignRaw` | for `NewPrivateKey`, that the public key is a point, and [three functions of math/big](#the-standard-library); SHA-2 as for `SignRaw` |
| `GenerateKey` | the first draw whose low bits are in [1, n − 1]; the proof follows three draws, from the system's `rand.Reader` and from a replaced one (assumed to fill the bytes and do nothing else); the key is as in the row above and holds the encoding of [d]G | crypto/rand; SHA-2 as for `SignRaw` |
| `Equal` | false for a key of another type (shown for a key of crypto/ecdsa) or curve, otherwise whether the scalars are equal | |
| keys on P-256, peers on the other curve | rejected, except by the function `VerifyASN1`, which passes them on (not covered) | |
| `Sign` with options other than the curve's hash function, or with neither a source of randomness nor options; `Implementation`, `AroundSecrets` | not covered | |

Two choices are invisible to `Trace`, and the routines are proved for all values of both. One is the choice between NEON and SVE2. The other is `pace`, a public argument of the IFMA routines. It paces them by fences, and its top bit makes the IFMA routines of P-521 end in stores of zero.

For `VerifyRaw`, `SignRaw` and the public key, the tables of G are built in the same execution, before the call. The statements for `VerifyBytes`, `VerifyASN1`, `Sign` and `GenerateKey` have the tables among their premises (for the method `VerifyASN1`, those of the key too). The same is true of those for the internal functions (`signWith`, `makePoint`, …). Separate statements establish that `newComb`, for a point that is kept, and `seen`, for a point used once, build such tables, [`Trace/Started.lean`](Trace/Started.lean) that the premises on those of G can be met, and [`Trace/VerifyMet.lean`](Trace/VerifyMet.lean) the same for verification with per-key tables (for the key G).

### Sequence of calls

In the rows that involve secrets (key, nonce, drawn bytes, a peer's random scale), the sequence of calls depends on them only through rejections and repeated draws. No secret is passed to a variable-time call, except in the calls of [math/big](#the-standard-library) in `NewPrivateKey`, whose time follows the length of the scalar. These properties are checked on the tree of calls, which forks at each branch on an unknown value (`Check/TraceActs` and `Check/TraceSecret`, and `Link/Digits` for `pick`, `entry` and `touch`). For every tree that passes these checks, [`Trace/Spine.lean`](Trace/Spine.lean) proves that all executions that are not rejected make the same calls: for `Sign`, in the tree cut before the encoding in DER, and for `GenerateKey`, after the same number of draws. `Equal` has no branch on unknown values. For `SignRaw` this part is stated with the tables of G given.

The calls treated as constant-time, *quiet* calls in the docstrings, are given by a list of names, which `Link/Timed` sorts into functions that `Words` proves constant-time and calls that lead to assembly routines. Calls of the hash function, `copy`, `clear`, `make`, `len` and Go's operators on words are on the list without a theorem. A signature counts as public once `sign` has returned it, and it has to be returned or encoded ([the lint](#the-check) `gate/lint.go`, a check of the package's source text, holds the hash of `sign`).

Two further points concern the measures against prefetchers. Secret digits carry the [tag bit](../../../writeup/13-constant-time.md#apple-m2), bit 15, which is meant to stop four small digits in one word from passing for an address. Each table that ECDH scans is computed from at least one drawn byte.

### DIT and pin

DIT is requested and the goroutine pinned during calls to field, scalar and hash functions, to `copy`, `append` and `bytes.Clone`, and during loads of entire arrays, structures and `words` (a number in nine words), whenever these take the key, the nonce or the random bytes of a signature. Comparisons with a number and copying a finished public key are exempt. The functions of math/big that `NewPrivateKey` calls are not read; they run before the pin, `FillBytes` with DIT requested.

### Clearing

When `SignRaw`, `Sign` with the curve's hash function as options, `ECDH`, `ECDHWith`, `Public`, `PublicKeyBytes`, `GenerateKey` or the internal `signWith` or `makePoint` has returned, the workspace is zero where it holds elements, spills of the routines, the table of a peer used once (for these, `Link.zeros`), digits, HMAC arrays and random bytes. In the vector backends, any value that has been written to its other cells is zero (`Stays`). The extent of a workspace is taken from the [dumped constants](#constants), as `Trace/gen.py` reads them, and in those constants the other backends have no cells of this kind. The statements on signing and those that begin with `ParsePrivateKey` start from a workspace that is clear.

`NewPrivateKey` clears the bytes into which it reads the scalar. `ECDHBytes`, `PublicKey` and `Sign` with a source and no options have no statement that the whole workspace is cleared. The workspace of `newComb` is left uncleared, and nothing derived from the key or the nonce is passed to it (`Spares`, `SparesAll`).

A call never modifies the caller's bytes, a key or a peer, apart from the public key of a private key, which is set once. Every returned slice but a signature in DER, whose spare bytes are zero, spans the whole of its underlying object (the model gives `bytes.Clone` no spare capacity; Go's adds some, all zero, to the result of `PublicKeyBytes`).

### Garbage

Garbage here means objects that the package creates by `make`, `new`, `append`, `bytes.Clone`, a slice literal or `&` of a literal, arrays that were sliced (other than `words` sliced for `clear`), and anything these point to. No garbage keeps a value computed from an accepted key, the nonce or the random bytes of a signature, except for the result, the raw signature that `Sign` encodes, the key and the pooled workspaces. `Equal` is not checked for this (the lint holds its hash). Values are traced through calls, though not through branches.

### Location of the theorems

The theorems are kept in [`Trace/Files`](Trace/Files), split into separate files by configuration and statement, and those on verification again in [`Trace/Ends`](Trace/Ends), for runs without a bound on their length. The results in `Trace/Files` are stated over the contracts of the callees. One theorem per configuration (`onMemory`) carries them to runs in memory; [`Seam/Real.lean`](Seam/Real.lean) writes this out for three statements on verification.

## Only tested

Tests, but no proofs, cover the following:

- all that the tables of [exported functions](#exported-functions) and of [files](#files) mark as not covered, and the builds other than the default that [modes.sh](../../../go/testdata/modes.sh) runs (for macOS, Windows, FreeBSD, Android, s390x, riscv64 and wasm it runs `go vet` alone);
- whether variables that the compiler moves to the heap leave secrets in garbage (what rejected keys and draws and a peer's random scale leave there has neither a test nor a proof);
- that the stack, including the few words the assembly routines use, and anything the hash function holds besides its state and input are erased;
- whether a single secret byte or word is loaded, or a secret stored, outside `pin` and `unpin` (TestDumps sees only what a goroutine dump prints; the lint lists the statements outside modulus.go that name `limbs`, the form in which a key holds its scalars);
- that the registers are cleared at each call of `clearRegisters` in the source (the routines behind it are proved);
- that the signal stack is cleared;
- the placement of the nonce generator and of frames on the stack, and the depth below the methods that [do not check the stack](#compiler-and-runtime);
- that the tables of a peer are exactly at the scale that was drawn;
- the [alternating-bit mask](../../../writeup/13-constant-time.md#apple-m2) in the inversion, which is meant to prevent small limbs in memory from resembling addresses, the [zeros behind the numbers](../../../go/README.md#data-dependent-prefetchers) of `mul` and of the end of the IFMA inversion, the stores of zero that end routines on Zen 4, the store that precedes each read of MXCSR, the condition under which `drainMore` calls `drain`, whose stores of zero are meant to push secrets out of the store queue, the condition under which `drainSlowly` takes the place of `drain`, and the effect of requesting DIT and of pinning.

## Files

The table gives, for each file of the package outside its tests, the layer that reads it, if any, and the parts that no theorem covers.

| file | covered by | not covered |
|---|---|---|
| comb.go, field.go, forms_amd64.go, forms_arm64.go | `Trace`; `digits` and `touch` by `Words` | `orders`; `work.pick`, `frame.clear`, `apart` and `farther`, which are empty and never called; the branch of `unnamed` for types made by tests |
| ecdsa.go, ecdh.go | `Trace`; `leftmost` (1 to 128 bytes) by `Words` | what [the table of exported functions](#exported-functions) marks as not covered, `standardVerify`, `newCurve`, the branches for `standard` (all work on points left to the standard library) |
| der.go | `readDER` and `writeDER` by `Words`, for numbers of up to 66 bytes and DER input of any length; the rest by `Trace` | |
| nonce.go | `Trace`; `xorPad` (for the two pads of HMAC) by `Words` | `newHash`, `init`, `stateKnown`, `drainMore`; the generator's method `drain` and its field `slowly`, whose texts are compared with copies in `Trace/printer` |
| frame.go, frame_amd64.go, frame_other.go, reader.go, standard.go | their texts are compared with copies in `Trace/printer` | all; `nonce` and `secretSum`, which on amd64 may first call themselves to move down the stack, are read as one call of `derive` and of `sum`, and `systemReader`, which only `generateKey` may call, as either value |
| modulus.go, division.go, division30.go, invert_arm64.go, invert_other.go | `Words`; the choice of the inversion by `Trace` | `newModulus`, `wordsOf`, the set-up of a modulus for the routines, the Go reference functions for the amd64 inversion routines (`divideGeneric`, `updateGeneric`, `divide30Generic`, `update30Generic`) |
| p384.go, p521.go | elements by `Words`, backends by `Trace` | `newField384`, `newField521` |
| planes.go, avx2_amd64.go, trios_arm64.go | `split`, `merge`, `entry` and `woven` by `Words`, the other methods by `Trace` | `newField`, the selection by processor |
| words_arm64.go | `Trace` | `newWords384` |
| \*.s | `Asm`, all routines ([details](Asm/README.md)) | `cpuModel` and `implementer`, whose instructions are compared with a copy |
| ifma_amd64.go, cpu_amd64.go, division30_amd64.go | | all; a test compares the configurations with `ifmaFormats` for Intel, AMD and another vendor, on every model of extended family 0 and a sample of other values, and a backend's `pace` and pointers to routines with those of its format (`Trace/dump_amd64_test.go.txt`) |
| noerase.go | `Trace` | |
| pin.go | `pin` and `unpin` by `Trace`; its text is compared with `Trace/printer/pin.go.txt` | `AroundSecrets` |
| signals_linux.go, signals_other.go | the text of the first is compared with `Trace/printer/signals_linux.go.txt`; the lint holds the hash of the second | all |
| erase.go, boring.go, notboring.go, purego_amd64.go, secrets.go, the other \*_other.go, _asm/ | | all |

## Trusted

The theorems on code are about printed forms of the source and the linked bytes. Applying them to a running program rests on the points below, on [those for the assembly](Asm/README.md#trusted), and on the components listed [at the end of this section](#lines).

### The interface between layers

For the results and the zeros in the elements of a workspace, the interface is a set of definitions. `Trace` works on a separate memory made of cells. In `Seam` the arguments of a call are handed to the declaration that go/types prints, or to a wrapper whose body is that one call (`Bind`). Cells and data are laid out in a memory of bytes, the text or, under ABI0, the machine code runs there, and cells and results are read back (`Memory`, `Spec`). The assembly routines that an inversion calls run on copies of their objects (`Serving`). `Seam/Real` shows that each call that `Bind` hands on in a run names a function of the package or a wrapper, which ends and changes nothing but its objects and its stack.

We trust these definitions. We also trust that a name means the same function in go/ssa, in go/types and in the linked code, and that Go's layouts are among the admitted layouts (`Laid`, `Enter`: cells separate from each other and from data, and 64 bytes of free stack). Each call has its own layout, and the code above the calls stays on cells. A definition that admits too few layouts can pass every check, and [`Seam/RealLayout.lean`](Seam/RealLayout.lean) shows `Laid` for only one real layout, the layout of a table scan on arm64.

The statements on timing rest on a reading of `plan` in `Link/Plan.lean` and `texts` in `Link/Tie.lean` (names, sizes, overlaps), whose numbers of words `Link/Sizes` compares for most calls; for results in memory this table is a step of the proof. `Link/Met` and `Link/MetTied` show that the premises on memory and arguments of `ActsOn`, the form of most theorems of `Words`, can be met by calls that run; conditions on the values passed are shown to be met for three calls.

Narrower points:

- The curve, modulus, layout or format in a call is required to be the one that the package creates for it, and `driver.go`, `vectors_*.go` and `units/` pass every word-valued field of it to `Words` but `pace` and `sve` (the word that selects SVE2), which the parser does not read. `Bind` matches such a variable by the curve in its name and a few fields (of a modulus, m alone); that the other fields are those of the running program is tested. `mul`, `reduce` and `inRange` are proved for the modulus in the state it has before `useUnits`, the set-up for the routines, which changes no field that they read.
- For the arm64 assembly routines of the backend in 64-bit words (`mulWords` … `stepsWords`) the interpreter of `Trace`, our Lean semantics of the package in go/ssa form, requires all pointers to lie in the workspace of one pool, which has only one array of elements.
- `put`, which writes an element into a table, receives longer slices than its theorems cover; `put_blind` states that its source does not inspect their length.
- On arm64 `Seam` may run an assembly routine in the program where SVE instructions fault; `run_masked` ([`Asm/Either.lean`](Asm/Either.lean)) carries such a run to the full program.

### Evaluation and step bounds

Compiled code merely searches and precomputes, and Lean's kernel checks each step. An execution is given as a relation (`Follows`, `Run`, `Edge.Runs`, `Edge.Ran`) or, in `Asm`, as a number of steps whose existence is established.

One bound on steps limits what is read: `GenerateKey` is followed through three draws. Fewer than one in 2^193 of the possible draws is rejected (`refusals_rare`).

The text sets no bound on the final loop of `VerifyRaw`. `Trace/Ends` therefore states the results of verification over `Run` ([`Trace/Run.lean`](Trace/Run.lean)), the execution along the path that the data take, which has no depth and is unique (`Run.unique`). These results follow from the statements in `Trace/Files`, which read verifications through 20 nested branches on unknown values and guarantee that executions terminate earlier. A different depth gives the same result (`Follows.same`). The theorems enter the package through *drivers*, the Go functions in `drivers.go.txt` that they name, each of which calls the package on the interpreter's behalf. `Follows.unique` proves that each driver except the drivers for verification has a unique tree of calls.

Three recursions in the model of the combs and one in the map that holds variables take a number of turns, which theorems show to be enough. Checkers inside the proofs count steps and decline once the count is exhausted; their soundness is proved for every count (`basis.txt` here and [in `scripts`](../../scripts/basis.txt)).

### The form that is read

The text must mean the same thing to go/ssa as to the compiler. `gate/lint.go` names each spot where Go does not fix the order of a read and a call. An explicit `panic` halts the reading. The statements show that the covered calls do not reach one.

The printers turn a form they do not recognise into one that the interpreter or the parser refuses. The printer of `Trace` rejects code that might run at start-up without being read (except two functions `init`, the files whose text is compared, and `errors.New`, `sync.OnceValue`, `sync.OnceValues` and `fips140.Enabled` in initial values). That of `Words` rejects what varies across targets, apart from tests for arm64 and the files of the architecture being read.

### Functions that only clear

`clearRegisters`, `drain` and `wipeSignalStack` are read as empty, and `drainMore` as `drain`. `Trace` shows that `drain` receives a word that is zero, and `Asm` that the assembly routine leaves it zero and otherwise writes only its own frame (on amd64; elsewhere `drain` is empty). The nonce generator's method `drain` calls either `drain` once or `drainSlowly` three times, of which `Asm` shows the same, according to a field `slowly` that frame_amd64.go sets from the core and the number of random bytes. The printer of `Trace` compares the method, the field and that assignment with copies, reads the method as one call of `drain` and leaves the field out; any other use of the field or of `drainSlowly` is rejected. The lint lists where registers, the stack and scalars are cleared, apart from `wipeStack`, where it holds the hashes of the function and of its caller `erasing`.

### Constants

The compiled package, without its tests, prints the values that `newCurve`, `newModulus`, `orders` and `init` compute and the initial values of the package's variables, and these are read back in as literals, which the theorems check. We assume that every execution computes the same values and does not overwrite them, and that the tables of G are `newComb` applied to the coordinates of G. `drivers.go.txt` builds `curve.first`, the HMAC states under the key of zeros, the way `newCurve` does. A test compares it with the value in the running program.

### Compiler and runtime

We trust the compiler, the linker and the runtime, and assume `int` of 64 bits, Go's control bits in MXCSR, and that `sync.Pool` does not give one workspace to two goroutines at once. Six methods of the IFMA backend do not check the stack (`go:nosplit`) and reach the assembly routines through indirect calls, where the linker stops adding up frames; we assume that the stack has room below them (TestNoSplitDepth measures the depth, and the lint holds their hashes).

The statements on results assume nothing about a workspace returned by the pool beyond the zeros that each covered call is shown to preserve. The theorems on the assembly routines of the NEON and SVE2 backends also assume that its word `sve` keeps the value it was given, and an IFMA backend is read with the pointers to routines that `newField` gave it (the lint lists stores to them).

### The standard library

The standard library is trusted where [the table of exported functions](#exported-functions) names it, by way of the stand-ins in `drivers.go.txt` and `dump_test.go.txt`, with `sync.Once`, `sync.OnceValue` and `subtle.WithDataIndependentTiming`. `errors.New` and `bytes.Clone` are built into the interpreter, and `Words/go.txt` stands for the functions of math/bits and encoding/binary. `xorPad` is read through a stand-in that repeats what `Words` proves of it; no theorem joins the two. The numbers in the library's keys are assumed to be non-nil.

`NewPrivateKey` reads the scalar through `Sign`, `BitLen` and `FillBytes` of math/big. The theorems leave the bytes arbitrary but fix sign and length to six pairs on both sides of each bound, of which two are for a positive scalar that fits (`Copies`) and four are refused (`RefusesKey`). It is trusted that these six stand for all scalars. The trust is based on a rule of the printer of `Trace`, under which sign and length are each asked for at one place and each decides one branch by an order comparison with a constant or with a member of the `curve` structure.

`runtime.LockOSThread`, `UnlockOSThread` and the functions that `pin` and `unpin` call (`procPin` and `procUnpin` of the runtime, and the function passed to `AroundSecrets`) are assumed to leave every value as it was. `pin` and `unpin` are required to alternate, and neither a pool access nor a random draw nor a stand-in for crypto/ecdsa or math/big may come between them. Locking and unlocking of the thread alternate: if `rand.Reader` is the system's, a key is drawn under the lock, and the lock is released under the pin.

### Lines

The Lean definitions underlying the statements, not counting the programs that are read, fill [roughly 10,700](expected.txt) lines in 214 modules. The counts in the table cover whole files from [`TRUSTED.txt`](../../TRUSTED.txt). They omit files in which only some definitions are trusted, as well as `Trace/{Files,Ends,consts}`, `Words/units`, `Words/*.calls`, `Protocol/Standards/Link` and the files of note 000014 (among them its fields and curves). The statements also use some definitions from files not named here; `statements.txt` has them all.

| component | files | lines |
|---|---|--:|
| terms for the curves, schemes and encodings | `Spec/{Params,Curve,Short,P384,P521}`, `Protocol/{Der,Ecdsa,EcdsaExec,Ecdh,Rfc6979,SignExec,Sha2,Bytes,Encoding,EncodingExec}`; `Tables` and `Starts` in `Math/Comb`, `suspects` in `Math/Ecdsa`; for `Trace/Standards`, `Protocol/Standards/Link` and the definitions of note 000014 | 1,400 |
| the interpreter of `Trace`, its statements and drivers | go/types and golang.org/x/tools/go/ssa; the printer `Trace/printer`; `Check/{Tree,Ssa,SsaMemory,SsaRun}` (the steps), `Check/Trace{Acts,Fields,Secret}`, `Check/{Vector*,WordUnits}`, `Trace/{Meaning,Ideal,Says}`, the definitions in `Trace/Run`, the statements in `Trace/VerifyMet` and `Trace/{Signer,Spine,Started,Unhooked}`, `Use` in `Check/TraceExpect`, `Trace/{Forms,Files,Ends,consts}`, `Isa/Sym/Trie`, `drivers.go.txt`, `dump*_test.go.txt`, `gen.py` | 4,770 |
| the link between layers | `Seam/{Bind,Memory,Serving,Spec,Targets,Ends}` and the statements in `All`, `Same`, `Real` and `RealLayout`; `Trace/Link/{Impl,Plan,Runs,Fine,Served}`, `sound` in `Witness`, `texts` and the statements in `Tie*`, `Timed`, `Planes`, `Pairs`, `Trios`, `Units`, `Digits`, `Met`, `MetTied`, `Sizes` and `Start` | 1,030 |
| the parser of `Words`, its statements and wrappers | go/parser, go/types and `go list`; the printer `Words/dump`, `dump.sh`, `Check/ReadWords`, `Words/{Spec,VectorSpec,Served,ModulusSpecs}.lean`, `go.txt`, the definitions in `Words/{BitsBase,PlanesBase,BitsShapes}` that statements name, the statements in `Words/*Main`, `*Read` (but `KernelRead`), `ElementsScans`, `Entries*`, `Woven`, `Time`, `UnitsTime` and `Tame`, the jobs in `*Code` (each names a function and the shapes of its arguments), `Edge/{Core,Wp,QuietDef,Sym/Rel}`; `driver.go`, `calls_elements.go`, `planes_calls.go`, `vectors_*.go`, `units/`, `*.calls` | 3,120 |
| the processor model, and the statements and scripts of `Asm` | [listed there](Asm/README.md#trusted), less `Spec/Params` | 6,390 |
| Lean's kernel with its three axioms; its elaborator, for what the statements and the printed programs say | | |

## The check

`bash check.sh [PACKAGE]` does its work in a fresh copy, which includes notes 000014 and 000015. It identifies these notes, the proofs and the package by the hashes of their trees, and it runs five stages. `bash check.sh STAGE` runs one stage, in place; `report` needs `lean` before it, and `replay` and `refused` need `report`. [SOUNDNESS.md](../../../SOUNDNESS.md#running-the-checks) gives the cost.

The first stage depends on Go, GNU binutils for amd64 and arm64, qemu-aarch64 and a core with AVX-512 IFMA; `refused` needs the same except binutils, and `report` needs Go. `replay` needs `python3 tools-machine/second.py build` and the variable `RELEASE` ([requirements](../../../REQUIREMENTS.md)).

| stage | what has to hold |
|---|---|
| `go` | the files taken from the package are written again (`tools-machine/verify.sh match` compares these files with the committed ones); the assembly routines are the same at GOAMD64=v3 and GOARM64=v8.2; the amd64 instructions outside the extract of Intel's list are [those named](Asm/README.md#timing-of-instructions) |
| `lean` | the functions and [certificates](../../../writeup/14-assurance.md#verified-checkers), lists of steps that a verified checker replays, for `Words` and `Asm` are found again; all modules build from scratch, on Mathlib as pinned |
| `report` | the three reports below pass |
| `replay` | leanchecker and [two other kernels](../../tools-machine/second/README.md), lean4lean and nanoda, accept each module of this folder and each module of `NistP` and of notes 000014 and 000015 that it imports; con-leche, another kernel for Lean, accepts the theorems with everything they build on, Mathlib included |
| `refused` | the comparisons with compiled Go below hold. The following are rejected: the faults in `gate/mutants.txt`, which `gate/mutate.py` injects into the package; the faults of `Seam/faults.py`, except [one](#tests-of-the-interpreter-and-the-parsers); the controls of `basis.py` (small theorems with a faulty basis); and four instructions offered to `Asm/listed.py`. For the faults in `gate/mutants.txt`, a trial in compiled form (`Trace/try.py`) that has not ended after an hour counts as a rejection and is printed as `no end`; none of these faults needs this |

The three reports come from these programs.

- `Asm/gate.py`: each assembly routine but `cpuModel` and `implementer` has a theorem, built from the files as they are.
- `scripts/basis.py`: the theorems rest on `propext`, `Classical.choice` and `Quot.sound`; no module has an axiom or `sorry`; no statement reaches a `partial`, opaque, unsafe, `implemented_by` or `extern` constant of ours; each recursion on a number, those by `partial_fixpoint` apart, is explained in `basis.txt`; no statement names a value that compiled code wrote out; the report and the statements are those of `expected.txt` and `statements.txt`.
- `gate/lint.go`: files, directives, names of other packages, conditions on GOARCH, reads whose order Go does not fix, stores to constants, and the hashes of what is not read or not entered are those of `gate/lint.txt`. The lint works on types. Stores through copies of pointers or slices are invisible to it. In code that is read the interpreter rejects them, and the printer admits only loads from the copy of `pace` in a pooled IFMA backend.

### Tests of the interpreter and the parsers

The interpreter and the parsers have tests but no proofs. They are compared with compiled Go (`Trace/record.py`, `Words/compare.py`, `Words/refused.py`, all run in the stage `refused`). Each small text in `Words/refused.py` has to be refused, get stuck or give Go's value. The other two require that:

- in one successful run per configuration of hand-written counterparts to 22 of the 44 drivers (none with DER), the calls of field, scalar and hash functions that compiled Go makes are those on a path of the interpreter's tree;
- on random arguments and for amd64 only, the functions that `Words` reads, other than DER and the Go code of the inversions that call assembly, give the same values compiled and parsed.

They are also subjected to injected faults: `check.sh` runs `Words/faults_der.py` and `Seam/faults.py`, and `tools-machine/controls.sh` the other `Words/*faults*`, `Words/modulus_seeded.sh` and `Asm/seeded.sh`. `Seam/faults.py` changes the table between the layers, the contracts or the definitions of `Seam`, in two cases also the Go text; every change has to be refused but one, to a form that no call has. `Trace/faults.py` changes one line of the Go text at a time, prints what refuses each change, if anything, and gives no verdict.
