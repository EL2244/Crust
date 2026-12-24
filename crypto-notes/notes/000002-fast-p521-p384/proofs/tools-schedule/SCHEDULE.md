# Layout files

A layout records which multiples of one point a scalar multiplication adds, and in which order; the tools and the Lean development call it a schedule. The directory `schedules/` holds 39 layout files, for combs and windows on P-384 and P-521 as [this note](../../README.md) describes them. The layout checker handles all scalars together. It either rejects a layout or lists the scalars for which incomplete addition formulas meet an exceptional case ([chapter 6](../../writeup/06-exceptions.md#the-layout-checker)). Below are the layout file format and the statement proved about such files.

The layout checker in Lean, `Schedule.accepts`, is proved sound in `Schedule.accepts_sound` and `Certified.sound`, both stated for a point of finite order n in any abelian group (the second with n odd for most recodings). For each accepted layout, the theorem `NAME.spec` (`FixedSpec` or `VariableSpec` of `NistP/Scalar/CombSpec.lean`) asserts three things. Under the group law the result is `[k]G` or `[k]P` after the final negation that the recoding asks for. Unless `k` is among the scalars listed under `except`, no step meets an excluded pair of points, i.e. operands on which that step's formula fails (the excluded pairs are given below, by kind of step). Each listed scalar does meet one. Code that follows the layout has to treat those scalars separately. For the four near misses of `catalogue.py`, layouts on which a named scalar fails, the theorem is `NearMiss`, stating that the value is correct while that scalar fails.

These theorems concern the layout, with tables that hold the named multiples. The checker's model covers neither common denominators nor idle lanes ([see below](#common-denominators)). A common denominator is the shared [scale](../../writeup/03-addition.md#scales-and-isomorphic-curves) at which many points add like affine points, and an idle lane is a slot of a vector register whose result is not used. How the files relate to the code is described in [chapter 6](../../writeup/06-exceptions.md#routines-and-other-methods).

## Running

`schedule.py` checks a layout and prints it as Lean data. Its check is quick and gives diagnostics, but it is not trusted.

    python3 schedule.py check  FILE.json      # exceptional scalars, by step and relation
    python3 schedule.py lean   FILE.json      # Lean file on stdout

`check` begins with a search-free test (`exact.py`; in Lean, `Schedule.exceptions` of `NistP/Scalar/ExactScalars.lean`), which lists the exceptional scalars of a comb exactly. If that test does not apply, `check` searches for scalars that meet an excluded pair, as the Lean layout checker `Schedule.accepts` does.

The name of a file in `schedules/` gives the curve and the [multiplier and vector width](../../writeup/01-problem.md#multipliers-and-backends) for which the layout is intended (`portable` for compiled code); it contains `mul` when the layout is for [k]P, and files whose names lack `mul` are for [k]G. `large` marks larger tables, `x8` marks a batch with one scalar per lane, and `gnr` (Granite Rapids) and `zen5` mark a core. The backends with matching names use other layouts, which are in [layouts.c](../../code/small/c/layouts.c). `regen.py` writes Lean files for the layout files and for the runs of the exact test; called with `--check`, as the note's `check.sh quick` does, it writes nothing and fails if a Lean file differs. The Lean files for the comb layouts of `combs.py` are written by `catalogue.py`. On small group orders, `selftest.py` checks the Python checkers against exhaustive enumeration. `make check-layouts` in code/small writes [further files](../../code/small/tools/schedules.py) for the layouts in layouts.c (the stored combs that the programs of the C and Rust implementations read under secrets and that do not [start at 2P](../../writeup/06-exceptions.md#starting-from-2p)) and runs the check of `schedule.py` on them.

## JSON

    { "name": "p521_ifma256_base",            a Lean identifier
      "doc": "one or two sentences",
      "curve": "p521" | "p384",
      "recoding": R,
      "zero": false,                          true: k = 0 is included (default: 1 <= k <= n-1)
      "except": [],                           scalars k that are known to be exceptional (code has to select their result with a mask)
      "tables": [ {"top": M, "low": [M, ...]}, ... ],
      "steps": [ S, ... ],                    step i defines register i
      "out": i }

* `M` is a multiple of G (of P in a layout for [k]P), given as an integer or as a string, for instance "2^520", "-3*2^40", "2^16/2", "2^520/149 - 1/63". Such a string is a sum of products of integers and powers, each possibly with a denominator prime to n. Multiples must not be reduced modulo n. The tool writes them over one integer denominator D and computes with H = G/D.
* A table with t - 1 low teeth, the multiples listed under `low`, has 2^(t-1) entries. Entry i is top + sum_j (bit j of i ? +low[j] : -low[j]). The odd multiples 1, 3, .., 2^w - 1 of B make up the table with top 2^(w-1) B and low B, 2B, .., 2^(w-2) B. A lone stored point is a table with low = [].
* `R` fixes the number x whose bits give the signs (a set bit means sign +):
  * {"kind": "odd", "digits": L}: K = k if k is odd. Otherwise K = n - k and the result is negated afterwards. x = (K >> 1) | 2^(L-1), and K = sum_{i<L} +-2^i. The layout computes [K]G.
  * {"kind": "odd", "digits": L, "triple": p}: as in the previous kind, but digit p carries the weight 3 * 2^p. x is derived from s = (K >> 1) | 2^(L-1). It equals s + 2^p when bit p of s is set and s - 2^p when it is not.
  * {"kind": "high", "digits": L}: like "odd", but K = n + k when k is even and K = 2n - k (negated afterwards) when k is odd.
  * {"kind": "avoid", "digits": L, "bad": "n - 102"}: as for "odd", but K = bad becomes 2n - bad and the sign is flipped.
  * {"kind": "half", "digits": L}: x = k + (2^L - 1 - n)/2, which makes sum_{i<L} +-2^i = 2k - n. The teeth are 2^i/2, and the result is [k]G.
  * {"kind": "offset", "c": c}: x = k + c, and the layout computes [k]G.
  * {"kind": "shift", "digits": L, "c": c}, with c even: K is whichever of k - c and k - c - n is odd, and x = (K + 2^L - 1)/2. The tables add c, and the result is [k]G. An asymmetric table c + (+-t_0 +- .. +- t_j) is entered as {"top": c, "low": [all teeth]} with top sign "+", the sign `top` of its "look" steps (below).
* A sign is written 17 (bit 17 of x), "~17" (the complement of that bit), "+" or "-".

### Steps

The kinds of step are those in the table below. Only the step `out` may carry a trailing "z". It allows the result to be the point at infinity (for k = 0), and the formula must then return the point at infinity. A trailing "opp" on a "dbladd" says that its formula is also right for T = -R.

| step | value | excluded |
|---|---|---|
| ["look", tab, top, [low..]] | the entry with index bits (low[j] == top), negated if top is - | O |
| ["neg", a] | -A | nothing |
| ["dbl", a] | 2A | 2A = O |
| ["add", a, b], ["sub", a, b] | A + B, A - B | A = O, B = O, A = B, A = -B |
| ["dbladd", r, t] | 2R + T = (R + T) + R | R = O, T = O, R = T, R = -T (not with "opp"), 2R + T = O |
| ["quadadd", r, t] | 4R + T by one formula | 2R = O, T = O, 2R = T, 4R + T = O |
| ["add3", a, b, c] | (A + B) + C | the exclusions of both additions |
| ["col", r, a, b] | (R + A) + (R + B) | the exclusions of all three additions |
| ["lin", [[c, a]..], [[[c, a]..]..]] | sum c A | each listed combination = O (for experiments; `NAME.spec` does not allow it) |

Steps are written lane by lane, and independent steps may appear in any order. A doubling and then an addition must appear as "dbl", "add", because "dbladd" is a combined double-and-add formula, and its excluded pairs differ. 8R + T becomes three "dbl" and an "add", or two "dbl" and a "dbladd", whichever matches the code.

Two layouts may differ in the order of steps, in signs and in the base point and still fail for the same strings of signs. This holds if each point that either layout requires to be non-zero is, viewed as a function of the signs and up to factors prime to n, either the base point or a point that the other layout requires to be non-zero. [`sameRelations`](../NistP/Scalar/SameRelations.lean) tests this condition and tests that the results are proportional; it is proved sound, but no file is run through it.

### Common denominators

Denominators are outside the checker's model. Additions that share a common denominator fail together: if one fails, all do. Hence dummy additions must be listed too if they contribute to a common denominator, even though nothing uses their results. None are listed in the files in `schedules/`.

A common denominator is non-zero when none of its additions is exceptional: `levels_of_safe` ([IdleThm.lean](../NistP/Scalar/IdleThm.lean)) proves this for levels of additions (a [level](../../writeup/03-addition.md#levels-and-trees) is a set of independent sums computed at one new scale) whose idle lanes are harmless. `code384_inLevels` and `code521_inLevels` ([IdleInstances.lean](../NistP/Scalar/IdleInstances.lean)) apply it to every file in `schedules/`, split into levels arranged for the proof. These theorems say nothing about the lanes that code leaves idle. Showing that those lanes do no harm is left to the proof of each [routine](../../code/small/MACHINE.md#routines), a whole `[k]P` or `[k]G` in assembly; that routine's theorem gives its result.
