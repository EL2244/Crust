# Stage files

Stage files are inputs to the proofs of [this note](../../README.md) on P-384 and P-521. They concern the [C and Rust](../../code/small/README.md) implementations, with the [routines](../NistP/Routines/README.md) that belong to them, and the [Go](../../go/README.md) implementation. A *stage* is a piece of assembly, or a *word function*, that computes formulas on field elements. A word function is a function on 64-bit words, given as text or derived from assembly by the *symbolic executor*, the checker of [note 000015](../../../000015-processor-model/README.md) that executes assembly on symbols. A *stage file* records where the elements are stored, which ranges they have and which formulas are computed. `stage.py` finds the [certificates](../../writeup/14-assurance.md#verified-checkers), lists of steps that a verified checker in Lean replays, and writes the theorems. The script itself is untrusted, since Lean checks the certificates. The ranges, the formula and the *contract* (the locations of operands and results, the memory that the code may touch, alignments and fixed registers) that `stage.py` writes into a theorem are steps of proofs, and [need no trust](../../SOUNDNESS.md#t3-statements-and-specification) either. [Chapter 14](../../writeup/14-assurance.md#ranges-and-polynomials) describes the method and walks through a short stage.

## Running

    lake build symx symx64 stagex lanex svex
    python3 tools-machine/stage.py check X.stages [NAME..]      # prints a report
    python3 tools-machine/stage.py lean X.stages -o DIR         # DIR under NistP

Run these commands from `proofs/`, where the Lean modules are under `NistP`. The first command builds the programs that `stage.py` calls: symx and symx64, which run the symbolic executor on x86-64 and AArch64, and stagex, lanex and svex, which search for certificates. The last command writes DIR/X.lean and DIR/x/, and, unless the stage file is on a table (word functions given as text, line `table` below), also DIR/XCode.lean with the assembly program as Lean parses it and the contracts. Each stage gets `inp`, `out`, `chain` (the stage's computation as a chain of formulas), `steps` (that chain as equations), `holds`, `refines` and `computes`, with `routine` added for a whole function. `inp` and `out` give the elements and the ranges. `holds` states that the word function meets the stage's specification `spec`, `refines` states that it keeps the ranges and acts as `chain` on residues, and `computes` states the same for the assembly under its contract. The exceptions are these.

- A stage without formulas has `prog`, the inferred program, in place of `chain` and `steps`.
- A stage with `by` (a specification proved by hand) has only `spec` and `holds`.
- Stages on a table have no `computes` and no `routine`.
- Stages marked `whole` (for these the program svex finds the certificates, see below) and stages on halves of words (`WORDS.lo` and `WORDS.hi` under `lanes`) lack `holds` and `computes`.

Several lines of the format below, including `stop`, `region`, `align` and `ptr`, are written as in a [job file](../../../000015-processor-model/lean/Isa/Sym/Jobs.lean) for the symbolic executor, the input that tells it which code to run.

## Format

```
file PATH.S ..          assembler files, with paths resolved from the directory of the stage file; or:
table PATH.fn           word functions written as text, accompanied by
code MODULE NAME          the Lean module and the name of the table that define them
namespace NAME          of the Lean files that are written (by default the module name)
fmt NAME W0 W1 ..       weights of the limbs; rK (weights 2^(K i)) is built in. Numbers: 12 0xff 3*(2^58-1) p521
rng NAME R0 R1 ..       ranges LO..HI, limb by limb; RxN repeats R N times
seg NAME LABEL .. end   a segment that only the symbolic executor uses (lines of a job file; quiet X: X names its contract with no input marked public)
merge NAME LABEL .. end like seg, covering both outcomes of a branch on public data
entry NAME SYMBOL ARGS .. end   a System V function (job file), defining the functions NAME_1 and NAME_2
kernel                  write modules that Lean's kernel checks as they stand (see below)
## text                 the doc comment of the next stage's theorem
stage NAME LABEL        or: stage NAME =FUNCTION, for a function defined above (words referred to by number)
  stop, region, align, ptr, const, use, ..   lines of a job file; use also applies an earlier stage via its specification
  by MODULE SPEC PROOF  the specification is the Lean term SPEC, proved by hand by PROOF (also as the first line of a merge)
  opt ..                options for the search for the certificate
  lanes                 lanex is the program that finds the certificate; words may be the signed halves WORDS.lo and WORDS.hi (Arith/Lanes.lean)
  whole                 svex finds the certificate (columns summed twice, modulo 2^64 and rounded from the top, as in SVE2); without lanes, it is checked on the function
                        with saturating instructions replaced by their results and assertions (Arith/Whole)
  given                 the search does not infer the program (how results depend on inputs modulo mod) and follows the lines below
  mod p521|p384|n521|n384|0|w30|w576|w700      (wK means 2^K)
  in  X FMT WORDS.. : RANGES     an element whose words are X.0, X.1, ..; FMT*C and FMT/C scale the weights;
                                 FMT@fE: the words are double-precision numbers in units of 2^E (E0,E1,..: limb by limb)
  in  s word WORDS.. : RANGES    words not forming an element
  in  b bit WORD | b mask WORD   an element that is 0 or 1, with the encoding 0/1 or 0/all ones
  in  tie LO..HI : POLYNOMIAL    a relation among words, e.g. 0..0 : s.0 - X.0 - X.1
  in  bound X LO..HI             the range of the integer represented by the words of X
  in  dvd D : X Y.3 ..           D divides each listed word (where X means all words of X)
  in  cong D : POLYNOMIAL        D divides a polynomial in words and elements, as in p521 : D4 - 2^192 D
  out ..                results, in the form of the in lines; ranges that are not given are inferred
  A B C = call FORMULA(e1, e2, ..)   a formula from the formula catalogue, formulas/ (its inputs 1/2 and 1/3 are filled in when left out)
  T = EXPRESSION        + - * ^ ( ), juxtaposition, / with a numeric divisor, sel(b, u, v)
end
```

Modules from a stage file without the line `kernel` request compiled evaluation. The stage files under `NistP/Routines` are the only ones without that line, and [`intree.py`](../tools-kernel/README.md) rewrites their modules for Lean's kernel.

WORDS follow the notation of [job files](../../../000015-processor-model/lean/Isa/Sym/Jobs.lean) (`[rsi]x11:32`, `[rsp+8]`, `v3.1`, `v3x4`, `rax`; addresses in terms of the registers at entry) or, for a table, are input and result numbers (`i0x9`).

In a stage that names its computations (the lines with `=` in the format), every result element must carry the name of an input or of a line. A stage that has none of these lines leaves its program, the computation of its results from its inputs, for the search to infer and print in NAME.spec.

When the code is compared with the formulas, each non-linear line becomes a fresh indeterminate, so that degrees do not multiply along the chain. Ending a line with `flip` reverses this choice; after a call, `flip` is followed by names of lines of the formula.
