# Tools for the translation of the Rust implementation

The programs here generate and check [`Fastp`](../Fastp), the Lean translation of the crate of our [Rust implementation](../../code/small/rust/README.md) of P-384 and P-521 in [this note](../../README.md); the crate lies in `code/small`. That translation underlies [the proofs of its results](../NistP/Small/Aeneas/README.md). The crate expresses its point and scalar operations as *bytecode programs*: lists of instructions drawn from a set of 33 with no data-dependent branch. Its [portable bytecode interpreter](../../code/small/MACHINE.md) executes them without assembly.

Because the two translators, Charon and Aeneas, are among the [trusted components](../../SOUNDNESS.md#t13-charon-and-aeneas), their output is tested. The [recorded run](tested.txt) shows three things.

- In every test case the translation gives the same outcome as the crate compiled by rustc. The 32 kinds of cases include whole calls on the portable interpreter: the main calls, which also run once per curve under each other method and layout, and the further calls. The comparison covers the choice of backend (the arithmetic code for one kind of multiplier) and of routines, the table layouts (how each backend stores table entries in memory) and the programs of every backend, [method and layout](../../code/small/C.md#other-methods-and-layouts), on x86-64 and on AArch64. The further programs are compared except on ifma128. The cases run no assembly.
- The translation's definitions are identical across eight configurations of target and features, up to which of the crate's modules, `arch` or `other`, supplies the functions that are modelled by hand in Lean.
- Every fault injected by controls.sh is detected.

The [port](#the-port-of-the-library) of Aeneas's Lean library to Lean 4.34.1 is independent of the crate; it also replaces proofs that trusted compiled evaluation (`bv_decide`) and with it Lean's compiler.

## Running

Of these programs, building the proofs needs only `library.sh`. Translation calls for Charon and Aeneas, and `tools.sh` builds both using curl, Python, rustup and Nix. The environment variables `CHARON` and `AENEAS` give their paths ([REQUIREMENTS.md](../../REQUIREMENTS.md)). In `proofs/`, after a build, with `DIR` a directory for intermediate files:

    bash tools-aeneas/cosim.sh ../code/small DIR/other cases    # on AArch64; copy DIR/other to the x86-64 host that runs the rest
    bash tools-aeneas/tested.sh DIR
    make -C ../code/small build/programs
    for s in test translate build record; do python3 tools-aeneas/seeded.py $s DIR/seeded; done
    bash tools-aeneas/replay.sh
    lake env lean tools-aeneas/Models.lean

## Files

| File | What it does |
| --- | --- |
| library.sh, lean-4.34.1.edits | download Aeneas's Lean library at a pinned commit, check its hash and port it to this version of Lean (below); some lines of the port are read from a later pinned commit |
| tools.sh, aeneas.nix | build Charon b104e24 and Aeneas 86158eb from their public sources |
| aeneas.edits | two changes to Aeneas: where two paths join with a shared loan (borrow) on one and a mutable loan on the other, the shared one is ended (loops over carries need it); `KEEP_CALLS` turns off the merging of equal calls, for `translate.sh --check` |
| translate.sh | writes `Fastp/{Types,Funs,Steps}.lean` from the crate, without `store_bypass`. Run with `--check` on x86-64 Linux, it compares these files with a new translation, and compares their definitions with the definitions for seven other configurations of target and features |
| steps.py | copies the table `STEPS` of chains.rs, which is too long for Aeneas, into `Steps` (trusted; cosim.sh compares each entry) |
| source.py, source.txt, translated.txt | reject, by matching patterns in the text, a list of words (cfg, macros, modules, destructors, paths, raw strings) that could give another program under other targets or flags, except on listed lines (which include the cfg `fastp_method` of the tests). The files that choose by target, and chains.rs, are pinned by their hashes. When `--tied` is given, the sources and `Fastp/{Types,Funs,Steps}.lean` must have the hashes stored in translated.txt, a record that `--write` renews without translating |
| subset.py, names.py | the subset of Rust that translate.sh accepts, read from Charon's output (LLBC), and the names in the generated Lean that it accepts |
| items.py | lists the definitions of a translation, for the comparisons |
| cosim.sh, Cosim.lean, native.py, more.rs, more.py, draws.rs | add the cases of more.rs and the inputs of draws.rs to copies of rust/src/cases.rs and public.rs (the further calls), run the result once as rustc compiles it with overflow checks and once as translated and compiled by Lean, and compare the outcomes. native.py compiles and links the C that Lean wrote for the imported modules of Aeneas's library and Mathlib. The run needs AVX-512 on x86-64, and DIT and SB on AArch64 |
| elab.sh, Elab.lean | compare `Funs`, as Aeneas's `do` elaborates it, with its elaboration by Lean's own `do`, except for five definitions, which cosim.sh covers instead |
| Models.lean | lists the definitions of Aeneas's library and of `FunsExternal`, our hand-written models, that the translation calls |
| shadow.py | writes `Writers/Shadow.lean` under `NistP/Small/Aeneas`, the functions that write the bytecode programs, restated on natural numbers in place of machine integers, with their lemmas (not trusted) |
| shadow_extra.py | the same for the programs of public.rs, in `Extra/Shadow.lean` |
| replay.sh | replays the proofs (all that [`Audit`](../NistP/Small/Aeneas/README.md#checking) imports), the translation and the library through leanchecker |
| seeded.py, seeded.txt | injected faults, and the record that the program writes. The 254 faults that alter a result, a rejection or a panic within the theorems on the translation, and the 10 that change a statement, must be detected; 46 are harmless or outside the theorems |
| controls.sh | injected faults that `translate.sh --check`, elab.sh and cosim.sh have to detect |
| tested.sh, tested.txt | runs `translate.sh --check`, cosim.sh (also on the other architecture's cases in `DIR/other`, if that exists), elab.sh and both halves of controls.sh (`rust`, faults in the crate, and `lean`, faults in the Lean files), and keeps their output |

## The port of the library

The port brings the library to the Lean and Mathlib that this note uses. Apart from `Formatter` and a coercion written out in `Slice.clone`, no change modifies the definition of any model, meaning any Lean definition that represents a Rust type or function. This claim comes from reading [the edits](lean-4.34.1.edits) ([edit.py](../tools-machine/edit.py) prints them as a diff), which does the following.

- It adds reducibility attributes, renames or removes three lemmas that this version of Lean provides, and updates tactic code and proofs.
- It proves 30 lemmas without `bv_decide` and makes `bv_tac` fail, in order that no proof trusts compiled evaluation.
- It redeclares the axiom `Formatter` as an opaque type and supplies linear-time code for compiled `ListN`.
- It deletes the library's tests that call `bv_decide` or `bv_tac` and leaves out three test files that depend on how a message is worded or on attributes.
