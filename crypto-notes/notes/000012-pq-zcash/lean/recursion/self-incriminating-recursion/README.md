# Self-incriminating recursion

These files prove the deterministic core of [self-incriminating recursion](../../../notes/recursion/self-incriminating-recursion.md), in which an accepted object with a bad witness yields the evidence of one forged layer, and the counting that turns it into a loss of $T$. Names below are given relative to the namespace `ViolationRecursion`.

Decryption, hashing, the verifier of headers and the homomorphic evaluation of the templates are abstract. The theorems take what they need from three hypotheses. `DecExact` is exact decryption (Lemma 1). `WF` says that true openings are accepted, that the wires are laid out as in Section E.2, and that the two output wires compute $V$ and $`\mathsf{Rec}_2`$. `Closed` is the closure of the invariant system.

## The core: `ConstructionCore.lean`

| Theorem, in `SelfIncriminating.Sys` | What it says | On the page |
|-|-|-|
| `tableau_iff` | An array meets all constraints exactly when it is an accepting run of the record circuit | Lemma 5 |
| `wire2_local` | The wires of $`\mathsf{Rec}_2`$ depend on the table only through $U_0$ and $U_2$ | A step in Lemma 6 |
| `one_inst_local` | With a bad child and the true entry, one instance makes its three new cells meet its constraint | Lemma 7, first part |
| `one_inst_false` | With a bad child, binding and a violating claim at $g$, instance $g$ is unsatisfiable | Lemma 7, second part |
| `one_inst_complete` | On valid children, the witness that a hop builds passes every instance, for any evaluation functions and randomness | Theorem 1, for the instances |
| `hop_records` | Given closure, if a hop on valid children makes a bad payload, its array decrypts to a record | The invariant of Section G |
| `check_gives_record` | From a valid bad object, the reduction computes a one-layer break | The step in Theorem 3(2) |

## Entries: `PageEntries.lean`

The model's `Entry` has no operand that the type does not read. `Raw` is the entry of Section E.2 with its five fields; `Raw.parse` reads it as an `Entry`, and `Entry.canon` returns the canonical fields. This needs operands that can name every bit of the key string and of a root (`Fits`).

| Theorem, in `SelfIncriminating` | What it says |
|-|-|
| `parse_canon`, `con_parse` | Parsing inverts the canonical form, and keeps the constraint |
| `viol_canon` | If roots are opened to canonical forms, a claim on five fields is violating exactly when the model's claim is |
| `bind_canon` | A root that binds five fields at $g$ binds the model's entry |
| `raw_opening_differs` | If roots are opened to the fields as given, two claims with the same `Entry` can differ in being violating |

The toy below satisfies the hypotheses of the second and third rows (`opens_canon`); `odd_gate_violates` is an instance of the last. The page opens canonical forms because of the last row: `WF` asks that $`\mathsf{Rec}_2`$ depend on a claim only through its `Entry`.

## The probability bounds: `ErrorEventBreaks.lean`

A probability is a monotone subadditive set function, one for each game, and every finite measure gives one (`SubP.ofMeasure`). Every run is under the extraction setup (`Run`): the system is closed at the key, and $`c^{*}`$ encrypts 1. The error of each tool is a hypothesis about an event, and so is the binding of an aimed hash key. The reductions to the tools and their running times are on paper only.

| Theorem, in `Bridge` | What it says | On the page |
|-|-|-|
| `one_layer_prob` | A break has probability at most $`\varepsilon_{ci}+T(\varepsilon_h+\varepsilon_i+\varepsilon_{ss})`$ | Lemma 8 |
| `false_record_prob` | A break has probability at most $`T(\varepsilon_h+\varepsilon_{snd})`$ | Theorem 5, soundness |
| `valid_bad_prob` | A list with a valid bad object is no likelier than a break, if the header and claim are those that the reduction makes from the first such object | The step in Theorem 3(2) |
| `maps_closed` | Witness-preserving maps give a closed system | Section E.1 |
| `Run.trapdoor_closed` | An encryption of 1 closes the simulator's branch | A step in Lemma 8 |
| `Run.hop_holds` | A hop on valid children has a witness | The set $\mathcal{K}$ of Theorem 5 |

## A toy instance

`SelfIncriminating.WiredExample` meets the hypotheses with 128 wires, a one-bit key and a deliberately unsound verifier, so that a forgery exists. It has no security: its evaluation functions hold the key.

- In `nonvac_one_inst`, a hop on a forged child passes every instance and writes a record, and the instance that the forgery names is unsatisfiable.
- `binding_needed` and `bad_child_needed` each exhibit a violating claim at a satisfiable instance, the first in a case where the hash does not bind and the second in a case where both children are good.
- In `Bridge.toy_game` every output is accepted. It is a forgery with probability $10^{-6}$ and otherwise an honest hop. The hypotheses of both bounds hold, with $10^{-6}$ as the soundness error and the other errors zero.

## Names

| In Lean | On the page |
|-|-|
| `s` | the key string $\kappa$ |
| `Wir` | the table $\mathsf{Tab}$ |
| `dg`, `dgs` | $\gamma$, $`\gamma^{*}`$ |
| `ys`, `hs` | the children's payloads and roots $\chi$ |
| `RecNu` | $`\mathsf{Rec}_2`$ |
| `Sat` | being a record |
| `leafT`, `nodeT`, `cellT`; `Ev` | the three templates; their evaluations |
| `Passes`, `OneInst` | the checks of one instance of the step circuit, and its satisfiability |
| `hopArray`, `hopWit` | the array and the witnesses that $\mathsf{Maul}$ builds |
| `B` | the reduction $\mathcal{X}$ in the proof of Theorem 3(2) |
