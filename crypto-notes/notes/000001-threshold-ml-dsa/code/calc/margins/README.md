# Margins

Programs in this directory estimate the cost of the hard problems that our theorems name, then substitute those estimates into the theorems' bounds to obtain the security level and margin of each design. The method, with the tables, is set out in [the file on margins](../../../security/margins.md). From the stored estimates, `tables.py` reproduces those tables here.

## Recomputing the estimates

All estimates can be recomputed, for example after adding a file of instances or theorems or after changing a count, with:

```sh
F="_data/yardstick.json _data/hidden.json _data/rime-gyre.json _data/short-keys.json _data/aggregates-seeds.json _data/explored.json _data/further.json _data/widths.json $(ls _data/quoted/*.json)"
python3 _price_spec.py $F new.json
SECONDS_PER_ATTACK=2400 PYTHONPATH=ESTIMATOR sage -python _price_estimator.py $F new.json
python3 _collect.py $F new.json
python3 _margins.py $F gyre@17/25 Qs=40
```

Here `new.json` stands for an added file of instances, and is left out if there is none. The commands run one after another:

1. `_price_spec.py` gives core-SVP costs following the method of the round-3 specifications, along with Arora-Ge costs for many samples.
2. `_price_estimator.py` obtains costs from the [lattice estimator](https://github.com/malb/lattice-estimator), at commit `53da5982597709ba0fdf94ea37a84d822310fd84` and under SageMath. `ESTIMATOR` denotes the path to that checkout. The stored estimates come from passagemath 10.8.13, the pip distribution of SageMath (`pip install passagemath-standard==10.8.13`, then `python` for `sage -python`). This step needs roughly 60 core-hours, which `PART=i/n` splits across n machines, whose folders `prices/` are then joined. On a wide secret the estimator's dual hybrid can end at different points from run to run. The instance `table-mlwe-all-live` gave 216.3 and 217.6 bits, well above its least price; the lower figure is stored.
3. `_collect.py` merges all estimates into `_data/prices.json`.
4. `_margins.py` prints the entries with a tag containing one of the given words (in the example, `gyre`, at 17 of 25 and 2^40 signatures). Every entry is printed with its level, margin, dominant term, the work at which the bound reaches 1, the next term, the online error and the plateau.

The estimating programs make a folder `prices/` and cache their results there. The stored estimates are the merged file `_data/prices.json`.

`checks.py` calibrates the cost estimates against the block sizes of the round-3 specifications, the lattice estimator's example for Arora-Ge, and NIST's gate counts for collision search and key search. After that it recomputes all core-SVP costs and runs control checks.

## Files

| File | Contents |
|-|-|
| `tables.py`, `_pages.py` | Print the tables from the stored estimates and fill them into `security/margins*.md`; `_pages.py --check` tests that the pages agree with `tables.out` |
| `fixed_work.py` | The work behind each line of [Table 13 on margins](../../../security/margins.md#the-work-of-the-reductions), and plateaus at other counts |
| `other_counts.py`, `single_terms.py`, `quoted_levels.py` | Margins, single terms and levels quoted in the text beside the tables |
| `lasting_levels.py`, `glaze_lasting_terms.py` | The same for Glaze on a lasting engine key |
| `stateless_masks.py`, `stateless_seven_masks.py` | The number of messages that the masks of the stateless signers can support |
| `cap_moulin.py`, `cap_glaze.py`, `cap_pingo.py`, `cap_lasting.py` | The bounds beyond 2^180 hash queries (`proofs/hash-query-cap.md`) |
| `_entries.py` | Individual entries at other counts or with modified terms |
| `checks.py` | Calibration and control checks, as described above |
| `many_samples.py` | The long-term instances of Glaze on a lasting engine key: their room over ML-DSA-65, and a floor on the cost of Arora-Ge at 2^180 samples |
| `_data/yardstick.json` | The instances of the standards, and the bound for one ML-DSA-65 key |
| `_data/hidden.json`, `rime-gyre.json`, `short-keys.json`, `aggregates-seeds.json`, `explored.json`, `further.json` (loaded together with its parts `further-1.json` and `further-2.json`) | Instances, the bound of each theorem as data, and the table rows |
| `_data/index.json` | The forms that use the row of another design or have no row, with the reason |
| `_data/widths.json` | Keys and masks at further widths, which `masks.py` and `level_rule.py` read |
| `_data/quoted/` | By topic: instances that the text quotes and no table needs, and keys and masks of further forms, some of them copies of rows of Table 14 |
| `_data/prices.json`, and `_counted.json` beside the scripts | The stored estimates, and the counted work of the reductions themselves |
| `_coresvp.py`, `_algebraic.py`, `_price_spec.py` | Core-SVP costs by the method of the round-3 specifications, and Arora-Ge costs for many samples |
| `_price_estimator.py` | Costs from the [lattice estimator](https://github.com/malb/lattice-estimator), at the commit above |
| `_collect.py` | Merges all estimates into `_data/prices.json` |
| `quoted.py` | Prints the costs of the quoted instances |
| `bkw.py`, `arcs_bkw.py`, `_bkw.py` | An idealized count of coded BKW, on Graupel's lock and generators |
| `rings.py`, `_modules.py` | Graupel's rings, and the prediction for module-lattice reduction |
| `masks.py`, `curve.py`, `level_rule.py`, `narrow_keys.py`, `narrow_half_rows.py` | Gaps, curves and rules that the proofs read from the stored estimates |
| `side_rime_range.py` | Rime's margin at 3 of 5 with quantum queries, under the coarser term for small ranges |
| `_model.py` | Reads instances and converts them into inputs for the estimates |
| `_margins.py` | Levels and margins |

## Data format

Three kinds of record make up the data files: instances of hard problems, entries that each state the bound of one theorem, and rows that select what the tables print.

### Instances

An instance is of one of these kinds:

- MLWE: k by l ring elements of degree n;
- LWE;
- LWR, whose rounding is costed as noise uniform on the narrowest cell;
- MSIS: rows by cols ring elements, the identity block included, with a norm and a bound (`self_target` adds the search over the challenge);
- STD: a standardized scheme, costed by the attacks that the model prices;
- SYM: a key search or a collision search over a given number of bits.

In the Gaussian case, `sigma` is the standard deviation. Under `cited`, a quoted instance lists the files that quote it. `yardstick` marks a published parameter set and keeps the figures straight from the estimator.

### Entries

An entry is one theorem, given as a design, a security notion, an oracle model, cells (T, N, f and constants of the cell) and counts. A count is either a switch or a base-2 logarithm (Qs signatures, K keys, G key generations started, and others named by the entry). The program sets Qh, the number of hash queries, and D, their depth. Counts listed under `online` are the attacker's queries, which the program caps at Qh.

A term is written 2^loss Adv(2^runs W)^power. Each part of the loss is an expression in bits, listed under the name of its cause. The other fields are read like this:

- Items under `hash` name no problem and grow with the attacker's queries.
- The online error is built from the items under `stat`, and the plateau from those under `fixed_work`.
- In an entry with `renyi_fn` (log2 of the factor R at order a), items marked `under_renyi` become (R 2^loss_in x)^((a-1)/a) at the best order.
- Items marked `root` stand outside a square root: the bound is (sqrt(A) + sum of sqrt(x))^2.
- A `design:ID` term treats another entry as a black box, with the counts given under `with`.
- The names under `let` are shorthand for expressions.
- `src`, on an item or on its entry, points to the place in the proof.
- `dropped` names the small terms that the entry leaves out, and `unpriced` the premises that lack a cost estimate. `overhead` describes what the reductions do apart from running the attacker once.

### Rows

A row names an entry, a cell and counts. Its text is what the tables print. The further counts or entries that it may name cover fewer signatures, restarts, a stricter notion, adaptive corruption, and premises that a switch turns off. A row prints quantum figures only if it has the field `quantum`, taken from the entry of model QROM under its id.
