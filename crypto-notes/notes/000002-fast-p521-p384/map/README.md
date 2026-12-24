# The concept map

The map is an index, kept as data, of the ideas of [this note](../README.md) on constant-time scalar multiplication for P-384 and P-521. Each idea has one record in [concepts.json](concepts.json): a name, a statement in one sentence, the obstacle it addresses, how it works, where it applies, its gains and costs with their conditions and sources, prior work, and links to other ideas. The chapters hold the explanation, while a record adds the parameters and formulas of one idea and points to its section, formula, theorem, code and data. Two appendices are generated from the records: [C](../writeup/C-dead-ends.md) covers the techniques that lose or that no main call, routine or further call of our [C, Rust and Go implementations](../code/small/README.md) uses, and [G](../writeup/G-prior-work.md) covers prior work.

Opening [viewer.html](viewer.html) in a browser, from a copy of this directory tree, displays the map. The viewer lays out the ideas in reading order, by layer (a topic such as doubling or inversion, given by the first part of each record's `id`) or by recurring technique. It fetches nothing.

<img src="../figures/00-map.png" width="540" alt="A matrix whose rows and columns are the fifteen chapters in reading order. Below the diagonal, blue squares count the ideas of the row's chapter that depend on an idea of the column's chapter: the first column is full, and most other squares lie near the diagonal. Above the diagonal, orange discs count pairs of ideas that use the same technique in two chapters: they are spread over the whole triangle, the largest between the two field arithmetic chapters (scalar and vector), between variable-base multiplication and signature verification, and between microarchitecture and search and measurement. The area of a mark gives the number of links, with a legend at 1, 5 and 20.">

*Links between ideas, aggregated by chapter; dependencies on a later chapter, which are few, are not drawn.*

## A record

| field | meaning |
|---|---|
| `id`, `name`, `kind` | layer and short name; technique, formula, lemma, finding and so on |
| `level`, `parent` | 1 for a headline, 2 a section, 3 a paragraph, 4 a detail, which the viewer hides at first; the idea it is explained under |
| `idea`, `obstacle`, `explain`, `detail` | a one-sentence statement of the idea; the problem it tackles; how it works and why; the precise formulas and parameters |
| `curves`, `backends`, `ops` | where it applies: curves; multipliers, each named by [its backend](../writeup/01-problem.md#multipliers-and-backends) even where the idea does not run there, with `fma` for double-precision floating point, or `all`; operations |
| `defines`, `uses` | terms that it introduces, and terms that it takes from other records |
| `moves` | which of the eight [recurring techniques](../writeup/15-worth.md#recurring-techniques) it employs |
| `status`, `status_note` | described below; `brief` and `reason` supply the cells of [appendix C](../writeup/C-dead-ends.md) |
| `worth` | gains and costs, each with `how` it is obtained, its [source](#sources-of-figures) and, for a timing, its processor |
| `basis` | the sources of the other figures and of statements about tests, measurements and speed, each with the words `of` the record that it backs |
| `told`, `formula`, `proof`, `code` | the place where the text explains it, or `map only`; its files in the [formula catalogue](../formulas/README.md), the [Lean proofs](../proofs/README.md) and the code |
| `prior` | works from [papers.json](papers.json) and the relation of each to the idea, with `via` for a work cited by way of another paper; papers.json gives the `url`, if any, of a work not on ePrint |
| `edges` | links to other ideas |

The `status` of an idea records its standing in the code of the note, and `status_note` identifies that code. For techniques and formulas in use, and for ideas that lose or are left out, it begins with the first [kind of code](../writeup/01-problem.md#implementations) in the following list that carries out the idea: main calls, routine, further call, other method or layout, experiment, test kernel, or count only. The first three count as use. A method of measuring, testing or proving is in use if the note's programs and proofs follow it. An idea may be in use for public data only, as [floating point](../writeup/10-field-vector.md#double-precision-floating-point) is.

| status | meaning |
|---|---|
| `used` | in the main calls wherever it applies |
| `used-in-part` | in the main calls of some implementations, backends or cores, or only in routines or further calls |
| `not-in-the-code` | correct, and left out of the main calls, routines and further calls, although other code may run it |
| `loses` | slower than what the code does, on an operation count or a timing, or impossible |
| `observation` | a fact that was measured or proved |
| `background`, `open` | material already known; a question still open |

The field `how` tells where a number comes from: `harness` for complete calls in [the benchmark program](../bench/README.md); `dev` for timings taken outside it (of routines, handlers, experiments or test kernels on the named processors), which are suitable for ratios; and `count` for a number obtained by counting or from a model.

An edge is of kind `needs` (ideas that must be introduced first), `builds_on`, `enables`, `answers` or `killed_by` (the fact or idea it loses to), or of one of three symmetric kinds: `alternative_to`, `rhymes_with` (the same technique, applied elsewhere) and `trades_against`.

## Sources of figures

Each figure in a record, and each statement that something was measured, tested or is faster, is sourced from `worth` or `basis`, or is the cost of a formula named in the record.

| field | meaning |
|---|---|
| `file`, `rows` | one or more files of the note, with the heading for a Markdown file; in other files, words that select the lines with the values |
| `count` | a regular expression whose matches in the file are counted |
| `calc`, `note` | the arithmetic that leads from numbers of the file or of the record to the figure, with `M` and `S` for multiplications and squarings; what the numbers are |
| `work` | the work in papers.json that gives the figure |

The check (`check.py`, [below](#programs)) searches the selected lines for each figure, or evaluates the arithmetic. It does not recognise fractions or numbers above twenty written in words. Operation counts come from [kernels.csv](../bench/results/tuning/kernels.csv) for the shared assembly of C and Rust and from [designs.csv](../bench/results/tuning/designs.csv) for vector test kernels.

## Programs

Nothing beyond Python 3.9 is required.

| program | function |
|---|---|
| `build.py` | reads the records and [told.json](told.json), which places each idea under a heading of the text, rewrites concepts.json in tidied form, writes [outline.json](outline.json), the viewer and appendices [C](../writeup/C-dead-ends.md) and [G](../writeup/G-prior-work.md), and finally runs the check |
| `check.py` | searches for dangling links, cycles in `needs`, ideas with status `loses` or `not-in-the-code` that lack `brief` or `reason`, status notes that do not say where an idea runs or that contradict the status, ideas explained twice or never, and figures without a source ([basis.py](basis.py)); it counts but does not reject ideas placed before an idea or a term that they need, and the option `--ahead` lists them |
| `links.py` | checks that each file, heading and formula linked on any page of the note or in the map exists, that the theorems named in links to Lean files and in the records exist (also in other notes and the shared tools of the repository, if their folders are next to this one), and that each figure is on a page, and it rejects a cited theorem if [THEOREMS.md](../proofs/THEOREMS.md) lists it with anything other than the two sets of axioms named there; the option `--claims` prints the sentences of the README, the chapters, the appendices other than C and G, and SOUNDNESS.md that use words such as "proved" |
