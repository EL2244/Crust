import Aggregate.Outer.Statement.Oracle
/-! # The query bound for labelled hash inputs

This module fixes the labels, fields and constants of a query bound for a random oracle such as the outer hash
(section 3 of specs/aggregate-proof-system.md). It states the facts that a system of hash inputs and chains must meet
(`MeetsFR`), the counts that follow from them (`CountsFR`), the database measured after a compressed-oracle run
(`measured`), and the bounds `ampFR`, `zFR` and `yFR`. Its statements bound the chance of the bad set `S.sys.PP` for a
program with at most q quantum calls in at most d layers and at most h classical calls. They also give the classical
case q = 0, with one term for the event `SysFR.Str` that a new value meets the key of an older input of its label or a
field for its label in an older input. The module speaks of any family of chains, and the inputs of the outer proof
are built elsewhere. -/
open Compressed

open Classical

namespace Aggregate.Iop.Chains

open Aggregate.Iop.Oracle

/-- The kind of a label. The constructor `digest` is a tree digest, `cv` is the chaining value of a round, and `kd` is the
key digest. -/
inductive LKind
  | digest | cv | kd

/-- What the bound reads of the hash's inputs and chains. The types `Label`, `Key` and `Ch` hold labels, keys and chains;
`label` gives an input's label, `key` the key that its value gives, and `lkind` the kind of a label. `field` gives the
key that an input holds for a label (at most one), `last` a chain's last input, `rd` the set of inputs a chain reads
in a database, and `bad` whether the chain is bad in it. -/
structure SysFR (C V : Type) where
  (Label Key Ch : Type)
  label : C → Label
  key : C → V → Key
  lkind : Label → LKind
  field : C → Label → Option Key
  last : Ch → C
  rd : DB C V → Ch → Set C
  bad : DB C V → Ch → Prop

variable {C V : Type}

/-- The system of the general model that underlies `S`, used for clashes (`ST`), `PP`, `Edge` and `lastChance`. The kind
of an input comes from the kind of its label: `digest` gives `tree`, `cv` gives `round` and `kd` gives `msgList`. It
copies `Label`, `Key`, `Ch`, `label`, `key`, `last`, `rd` and `bad`, and it drops `field` and `lkind`. -/
def SysFR.sys (S : SysFR C V) : System C V where
  Label := S.Label
  Key := S.Key
  Ch := S.Ch
  label := S.label
  key := S.key
  kind c := match S.lkind (S.label c) with
    | .digest => .tree
    | .cv => .round
    | .kd => .msgList
  last := S.last
  rd := S.rd
  bad := S.bad

/-- The constants of the bound. `κ` bounds the chance of a last input, `cc` is 2^-c for chaining values and key digests,
and `r2` is 2^-sigma for digests. `β` bounds the digests an input holds, `R` counts the rounds of a transcript, and
`nb` its positions. -/
structure NumsFR where
  (κ cc r2 : ℚ)
  (β R nb : ℕ)

/-- The constants are admissible: `κ` and `cc` are non-negative, `cc` is at most `r2`, and `β` is at least 2. -/
def NumsFR.Ok (N : NumsFR) : Prop := 0 ≤ N.κ ∧ 0 ≤ N.cc ∧ N.cc ≤ N.r2 ∧ 2 ≤ N.β

/-- The bound on the chance that a value meets a fixed key, by the kind of its label. It is `r2` for a digest and `cc` for
a chaining value or key digest. -/
def NumsFR.bits (N : NumsFR) : LKind → ℚ
  | .digest => N.r2
  | .cv => N.cc
  | .kd => N.cc

/-- The constant lam' = β r2 + cc. -/
def NumsFR.lam' (N : NumsFR) : ℚ := N.β * N.r2 + N.cc

/-- The constant lam = lam' + 2 r2. -/
def NumsFR.lam (N : NumsFR) : ℚ := N.lam' + 2 * N.r2

/-- The constant n = nb + R + 1. In `MeetsFR` it bounds the inputs that a bad chain reads in a database with no clash. -/
def NumsFR.n (N : NumsFR) : ℕ := N.nb + N.R + 1

/-- The facts that a system `S` must meet under the constants `N`. `keys` bounds the chance that a value meets a given key
by `bits` of its label's kind; `fields` allows at most `β` digest fields and at most one other field in an input;
`own` forbids a field for an input's own label; `inside` makes the last input of a bad chain a round input in its read
set, with every read input filled. `lemmaL` says that, in a database with no clash, dropping an input outside a
chain's read set changes neither its badness nor its read set; `last` bounds `lastChance` at an empty input by `κ`;
`held` says that, for a bad chain with no clash, the key of each filled read input other than the last sits in a field
for its label of some filled input. `labels` makes the labels in a bad chain's read set distinct and `size` bounds
that set by `n`, both when no clash holds. `removal` takes a bad chain of a clash-free database and an empty input,
and bounds the chance that a new value leaves no clash and puts that input in the read set by `r2` for a digest label
and by 0 otherwise. -/
structure MeetsFR [Fintype V] (S : SysFR C V) (N : NumsFR) : Prop where
  keys : ∀ j k, chance {u | S.key j u = k} ≤ N.bits (S.lkind (S.label j))
  fields : ∀ c, Set.encard {p | S.field c p ≠ none ∧ S.lkind p = .digest} ≤ N.β ∧
    Set.encard {p | S.field c p ≠ none ∧ S.lkind p ≠ .digest} ≤ 1
  own : ∀ c, S.field c (S.label c) = none
  inside : ∀ D ch, S.bad D ch →
    S.last ch ∈ S.rd D ch ∧ S.lkind (S.label (S.last ch)) = .cv ∧ ∀ c ∈ S.rd D ch, D c ≠ none
  lemmaL : ∀ (D : DB C V) ch j, ¬ S.sys.ST D → j ∉ S.rd D ch →
    (S.bad (D.drop j) ch ↔ S.bad D ch) ∧ S.rd (D.drop j) ch = S.rd D ch
  last : ∀ (D : DB C V) j, D j = none → S.sys.lastChance D j ≤ N.κ
  held : ∀ (D : DB C V) ch j u, ¬ S.sys.ST D → S.bad D ch → j ∈ S.rd D ch → j ≠ S.last ch →
    D j = some u → ∃ c, D c ≠ none ∧ S.field c (S.label j) = some (S.key j u)
  labels : ∀ D ch, ¬ S.sys.ST D → S.bad D ch → Set.InjOn S.label (S.rd D ch)
  size : ∀ D ch, ¬ S.sys.ST D → S.bad D ch → (S.rd D ch).encard ≤ N.n
  removal : ∀ (E : DB C V) ch j, ¬ S.sys.ST E → S.bad E ch → E j = none →
    chance {u | ¬ S.sys.ST (E.put j u) ∧ j ∈ S.rd (E.put j u) ch} ≤
      if S.lkind (S.label j) = .digest then N.r2 else 0

/-- The number of cells recorded in `D` whose input has a field for the label `p`. -/
noncomputable def SysFR.count (S : SysFR C V) (D : DB C V) (p : S.Label) : ℕ :=
  Set.ncard {c | D c ≠ none ∧ S.field c p ≠ none}

/-- The weight of the edge from `D` at cell `j` for the chain `ch`. If `j` is the chain's last cell, the weight is `N.κ *
x / (x - 1)`. Otherwise it is the count of fields for `j`'s label in `D`, times 2^-(bits) of that label's kind, times
an extra factor `x` when the kind is `cv`. -/
noncomputable def weight (S : SysFR C V) (N : NumsFR) (x : ℚ) (D : DB C V) (ch : S.Ch) (j : C) : ℚ :=
  if j = S.last ch then N.κ * x / (x - 1) else
    (if S.lkind (S.label j) = .cv then x else 1) * S.count D (S.label j) *
      N.bits (S.lkind (S.label j))

/-- The classical mark of cell `j`. It is the number of cells in `before` that have a field for `j`'s label, times
2^-(bits) of that label's kind. -/
noncomputable def mark (S : SysFR C V) (N : NumsFR) (before : Set C) (j : C) : ℚ :=
  Set.ncard {c | c ∈ before ∧ S.field c (S.label j) ≠ none} * N.bits (S.lkind (S.label j))

/-- The event that value `u` at a new cell `j` meets an older cell of `D`. Either some recorded cell has `j`'s label and
the same key, which is a clash, or some recorded cell holds a field for `j`'s label that equals the key of `j` under
`u`. -/
def SysFR.Str (S : SysFR C V) (D : DB C V) (j : C) (u : V) : Prop :=
  ∃ c v, D c = some v ∧ ((S.label c = S.label j ∧ S.key c v = S.key j u) ∨
    S.field c (S.label j) = some (S.key j u))

/-- The counts that the extraction argument takes. `measure` bounds the chance of an edge at `j` that does not end a chain
by the count for `j`'s label times 2^-(bits). `row` bounds a bad chain's sum of weights by `N.κ * x / (x - 1)` (only
if its last cell is counted) plus x s 2^-c plus `N.lam'` times s. `column` gives positive weights and bounds each
cell's column sum by 1. `clashes` and `str` bound the chance of a clash and of `Str` by s r^2. `marks` bounds a bad
chain's marks by h times `N.lam'` and its length by `N.n`. `enters` says that, outside `Str`, a database enters `PP`
only through an edge at a chain's last cell. -/
structure CountsFR [Fintype V] (S : SysFR C V) (N : NumsFR) : Prop where
  measure : ∀ (D : DB C V) j, D j = none →
    chance {u | ∃ ch, S.sys.Edge D j u ch ∧ S.last ch ≠ j} ≤
      S.count D (S.label j) * N.bits (S.lkind (S.label j))
  row : ∀ (x : ℚ) (s : ℕ) (D' : DB C V) ch (F : Finset C), 1 < x → D'.AtMost s → ¬ S.sys.ST D' →
    S.bad D' ch → (∀ j ∈ F, j ∈ S.rd D' ch) → ∑ j ∈ F, weight S N x (D'.drop j) ch j ≤
      (if S.last ch ∈ F then N.κ * x / (x - 1) else 0) + x * s * N.cc + N.lam' * s
  column : ∀ (x : ℚ) (pick : DB C V → S.Ch) (D : DB C V) j, 1 < x → D j = none →
    (∀ u, S.sys.Edge D j u (pick (D.put j u)) → 0 < weight S N x D (pick (D.put j u)) j) ∧
    ∑ u : V, (if S.sys.Edge D j u (pick (D.put j u)) then
      1 / (Fintype.card V * weight S N x D (pick (D.put j u)) j) else 0) ≤ 1
  clashes : ∀ (D : DB C V) j s, D j = none → D.AtMost s →
    chance {u | ∃ c v, D c = some v ∧ S.label c = S.label j ∧ S.key c v = S.key j u} ≤ s * N.r2
  marks : ∀ (D : DB C V) ch (F : Finset C) (calls : Finset C) (before : C → Set C) (h : ℕ),
    ¬ S.sys.ST D → S.bad D ch → (∀ j ∈ F, j ∈ S.rd D ch) → calls.card ≤ h →
    (∀ j, before j ⊆ calls) → ∑ j ∈ F, mark S N (before j) j ≤ h * N.lam' ∧ F.card ≤ N.n
  str : ∀ (D : DB C V) j s, D j = none → D.AtMost s → chance {u | S.Str D j u} ≤ s * N.r2
  enters : ∀ (D : DB C V) j u, D j = none → ¬ S.sys.PP D → ¬ S.Str D j u →
    S.sys.PP (D.put j u) → ∃ ch, S.sys.Edge D j u ch ∧ S.last ch = j

section Measured
variable {W : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

/-- The entry from `o` to the value `v` of the operator on one input of the hash that swaps the empty state with the
uniform state over `V`. The entry is 1/sqrt(|V|) when `o` is `none`. When `o` is `some u`, it is 1 minus 1/|V| if u =
v, and 0 minus 1/|V| otherwise. -/
noncomputable def entryS (o : Option V) (v : V) : ℂ :=
  match o with
  | none => 1 / (√(Fintype.card V) : ℝ)
  | some u => (if u = v then 1 else 0) - 1 / Fintype.card V

/-- The amplitude from the function `h` to the database `D`, given the recorded inputs `R`, as a product over all inputs
`c` of the hash. A recorded input gives 1 if `D` holds `h c` there, and 0 otherwise. Each other input gives `entryS (D
c) (h c)`. -/
noncomputable def toDB (R D : DB C V) (h : C → V) : ℂ :=
  ∏ c, if R c = none then entryS (D c) (h c) else if D c = some (h c) then 1 else 0

/-- The chance that the program, run from the state `Ψ` over all functions with recorded inputs `R`, ends with recorded
inputs and a measured database that satisfy `E`. A classical call splits the functions by their value at its input and
records that value, a layer adds the value of `h` at the queried input to the answer register of each slot in `slots`,
and an act applies `op o` to the state beside each function and sums over the outcomes `o`. At the stop, `toDB` gives
the amplitudes of the measured database. -/
noncomputable def measuredFrom (E : DB C V → DB C V → Prop) :
    Prog C V W K → ((C → V) → Reg C V W K → ℂ) → DB C V → ℝ
  | .stop, Ψ, R => ∑ D : DB C V, if E R D then mass fun z => ∑ h, toDB R D h * Ψ h z else 0
  | .call c next, Ψ, R =>
      ∑ v, measuredFrom E (next v) (fun h => if h c = v then Ψ h else 0) (R.put c v)
  | .layer slots next, Ψ, R => measuredFrom E next (fun h z =>
      Ψ h (z.1, fun i => if i ∈ slots then z.2.1 i - h (z.1 i) else z.2.1 i, z.2.2)) R
  | .act _ op next, Ψ, R => ∑ o, measuredFrom E (next o) (fun h => (op o).mulVec (Ψ h)) R

/-- The value of `measuredFrom` at the start of the program `P`. The start is the uniform superposition over all
functions, each with the register state `ψ`, and no input is recorded. -/
noncomputable def measured (P : Prog C V W K) (ψ : Reg C V W K → ℂ)
    (E : DB C V → DB C V → Prop) : ℝ :=
  measuredFrom E P (fun _ z => ψ z / (√(Fintype.card (C → V)) : ℝ)) fun _ => none

/-- For one fixed function `h`, the mass of the final state if the database ends in `PP`, and zero otherwise. A first
classical call whose value meets `S.Str` scores zero. -/
noncomputable def cleanScore (S : SysFR C V) (h : C → V) :
    Prog C V W K → (Reg C V W K → ℂ) → DB C V → ℝ
  | .stop, ψ, D => if S.sys.PP D then mass ψ else 0
  | .call c next, ψ, D => if D c = none ∧ S.Str D c (h c) then 0 else
      cleanScore S h (next (h c)) ψ (D.put c (h c))
  | .layer slots next, ψ, D => cleanScore S h next
      (fun z => ψ (z.1, fun i => if i ∈ slots then z.2.1 i - h (z.1 i) else z.2.1 i, z.2.2)) D
  | .act _ op next, ψ, D => ∑ o, cleanScore S h (next o) ((op o).mulVec ψ) D

end Measured

/-- The amplitude bound amp(κ) = sqrt(2 min(d, q) q ((sqrt κ + sqrt((q + h) cc))^2 + lam (q/2 + h))) + q (sqrt lam + pi
sqrt r2). Here `q` counts quantum calls, `d` layers and `h` classical calls. -/
noncomputable def ampFR (N : NumsFR) (q d h : ℕ) (κ : ℝ) : ℝ :=
  √(2 * min d q * q * ((√κ + √((q + h) * N.cc)) ^ 2 + N.lam * (q / 2 + h))) +
    q * (√N.lam + Real.pi * √N.r2)

/-- The term Z = sqrt(h (h lam' + n q r2)) + sqrt r2 sqrt(h q) + sqrt r2 h / sqrt 2, for `q` quantum and `h` classical
calls. -/
noncomputable def zFR (N : NumsFR) (q h : ℕ) : ℝ :=
  √(h * (h * N.lam' + N.n * q * N.r2)) + √N.r2 * √(h * q) + √N.r2 * h / √2

/-- The value y = (1 + a + 2 e) amp(κ) + a amp(0) + (1 + a + e) sqrt r2 sqrt(h q) + sqrt((1 + a + e)(1 + e) xSq / a + (1 +
a + e)^2 Z^2 / e), with amp from `ampFR` at `N.κ` and at 0, and Z from `zFR`. `ObLift` takes `xSq` as the mean sum of
errors charged to first classical calls. Under its hypotheses, a > 0 and e > 0 among them, it claims that the measured
database lies in `PP` with chance at most y^2. -/
noncomputable def yFR (N : NumsFR) (q d h : ℕ) (xSq a e : ℝ) : ℝ :=
  (1 + a + e + e) * ampFR N q d h N.κ + a * ampFR N q d h 0 + (1 + a + e) * √N.r2 * √(h * q) +
    √((1 + a + e) * (1 + e) * xSq / a + (1 + a + e) ^ 2 * zFR N q h ^ 2 / e)

/-- The claim that every system satisfying `MeetsFR`, with constants satisfying `NumsFR.Ok`, also satisfies `CountsFR`. -/
def ObCountsStmt : Prop :=
  ∀ (C V : Type) [Fintype C] [Fintype V] (S : SysFR C V) (N : NumsFR),
    MeetsFR S N → N.Ok → CountsFR S N

/-- The distribution `measured` agrees with the program model, for every program `P` and start state `ψ`. If `P` meets
`P.Caps q d h` for some `q`, `d`, `h`, the total mass of `measured` is `mass ψ`. An event `E` of the recorded database
`R` alone, which holds the hash inputs of the classical calls, has the chance `P.prob ψ E`. The measured database `D`
extends the recorded one (`R.Within D`), except with chance zero. If `P` meets `P.Caps 0 d h`, so that it makes no
quantum call, the two databases differ with chance zero. -/
def ObLawStmt : Prop :=
  ∀ (C V W : Type) [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] (K : ℕ)
    (P : Prog C V W K) (ψ : Reg C V W K → ℂ),
    (∀ q d h, P.Caps q d h → measured P ψ (fun _ _ => True) = mass ψ) ∧
    (∀ E, measured P ψ (fun R _ => E R) = P.prob ψ E) ∧
    measured P ψ (fun R D => ¬ R.Within D) = 0 ∧
    ∀ d h, P.Caps 0 d h → measured P ψ (fun R D => R ≠ D) = 0

/-- The bound for programs that make quantum calls. It assumes `MeetsFR` and `NumsFR.Ok`, and that `luck D j` bounds
`lastChance D' j` for every database `D'` that holds `D` and leaves `j` empty. It also assumes that the program makes
at most q quantum calls in at most d layers and at most h classical calls, that the start state has mass 1, and that a
and e are positive. It then claims that the chance that the measured database lies in `PP` is at most the square of
`yFR`, with `P.lucky ψ luck` in place of X^2. -/
def ObLift : Prop :=
  ∀ (C V W : Type) [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] (K : ℕ) (S : SysFR C V)
    (N : NumsFR) (luck : DB C V → C → ℚ) (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (q d h : ℕ)
    (a e : ℝ), MeetsFR S N → N.Ok →
    (∀ (D D' : DB C V) j, D.Within D' → D' j = none → S.sys.lastChance D' j ≤ luck D j) →
    P.Caps q d h → mass ψ = 1 → 0 < a → 0 < e →
    measured P ψ (fun _ D => S.sys.PP D) ≤ yFR N q d h (P.lucky ψ luck) a e ^ 2

/-- If `ObLift` holds, its bound also holds for an event of the recorded hash inputs alone. The system `S` meets `MeetsFR
S N` and the constants meet `N.Ok`. The error `luck D j` charged to a call bounds `S.sys.lastChance D' j` for each
database `D'` that extends `D` and is empty at `j`. The program meets `P.Caps q d h`, the start state `ψ` has mass 1,
and `a` and `e` are positive. Then the chance that every database extending the recorded one lies in `S.sys.PP` is at
most the square of `yFR N q d h (P.lucky ψ luck) a e`. -/
def ObSoundStmt : Prop :=
  ObLift → ∀ (C V W : Type) [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] (K : ℕ)
    (S : SysFR C V) (N : NumsFR) (luck : DB C V → C → ℚ) (P : Prog C V W K)
    (ψ : Reg C V W K → ℂ) (q d h : ℕ) (a e : ℝ), MeetsFR S N → N.Ok →
    (∀ (D D' : DB C V) j, D.Within D' → D' j = none → S.sys.lastChance D' j ≤ luck D j) →
    P.Caps q d h → mass ψ = 1 → 0 < a → 0 < e →
    P.prob ψ (fun D => ∀ D', D.Within D' → S.sys.PP D') ≤ yFR N q d h (P.lucky ψ luck) a e ^ 2

/-- The bound for programs with no quantum call. It assumes `MeetsFR`, `NumsFR.Ok`, a start state of mass 1, and `luck D
j` bounding `lastChance D j` whenever cell `j` is empty in `D`. It claims that the chance of `PP` is at most `P.lucky
ψ luck` + h^2 r^2 / 2. It also claims that the mean of `cleanScore` over all functions is at most `P.lucky ψ luck`.
Finally, it claims that the mean count of first calls that meet `Str` is at most h^2 r^2 / 2. -/
def ObZeroStmt : Prop :=
  ∀ (C V W : Type) [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] (K : ℕ) (S : SysFR C V)
    (N : NumsFR) (luck : DB C V → C → ℚ) (P : Prog C V W K) (ψ : Reg C V W K → ℂ) (d h : ℕ),
    MeetsFR S N → N.Ok → (∀ (D : DB C V) j, D j = none → S.sys.lastChance D j ≤ luck D j) →
    P.Caps 0 d h → mass ψ = 1 →
    P.prob ψ S.sys.PP ≤ P.lucky ψ luck + h ^ 2 * N.r2 / 2 ∧
    (∑ f : C → V, cleanScore S f P ψ fun _ => none) / Fintype.card (C → V) ≤ P.lucky ψ luck ∧
    (∑ f : C → V, P.score f (fun _ => 0) (fun D c => if S.Str D c (f c) then 1 else 0) ψ
      fun _ => none) / Fintype.card (C → V) ≤ h ^ 2 * N.r2 / 2

end Aggregate.Iop.Chains
