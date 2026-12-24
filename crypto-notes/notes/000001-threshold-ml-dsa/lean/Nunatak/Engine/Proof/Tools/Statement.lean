import Common.Tools.Law
import Common.Tools.Given
import Common.Tools.OracleTable
/-! # Tools for comparing runs of one adversary under two hosts

General facts about a run of a program under a host with a state (`lawWith`), about conditioning a distribution
(`given`), and about random oracles drawn as they are read (`ro`). They name no part of the preprocessing. The proof
that the real preprocessing realizes the ideal one uses them at each of its steps from one game to the next.

**Live and dead states.** Most claims below fix a property `Live` of a host's states. A state that is not live is *dead*,
and each host keeps a dead state dead. A test of the end of a run that is zero on dead states then sees only live runs, so
two hosts need to agree only on steps that stay live. None of the claims bounds the chance of a dead state; each is an exact
equality of means, for tests that are zero on dead states.

- `DeferLive` (*deferred draws*): a kernel `ρ` turns a state of the second host into a distribution on states of the first.
  If at each step a draw from `ρ` followed by the first host has the law of the second host followed by a draw from `ρ`, on
  live results, then so does a whole run.
- `Defers`, `DefersBind` and `DefersStep` state the premise of a step part by part, for a fault that a step notes only after the
  part that causes it, and `DeferClose` gives the mean of a test that the draws keep.
- `RewriteLive` and `AbstractLive` are its two plain cases. In the first the hosts agree on live results. In the second the
  second host keeps more state than the first, and each step commutes with the map that forgets the extra part.
- `FieldOnce` (*a field read once*): each name holds a field drawn afresh, which one step reads and no other. Then the draw of
  the field may move into the step that reads it.
- `GivenMap`, `GivenGiven`, `GivenSplit` and `GivenImage` (*conditioning*): a draw given a test, and a value shown of it.
- `Replay`, `ReplayGrows`, `ReplayMono`, `ReplayRecords` and `ReplayLater` (*replay*): a program with no draw whose calls all lie
  in the table of a random oracle returns the value that the table fixes, and leaves the table as it is.
-/
noncomputable section
namespace Nunatak.Engine.Tools
open Classical Function Common
open scoped ENNReal

/-! ## Deferred draws on live states -/

/-- The test on the end of a run of the second host that stands for a test `F` on the end of a run of the first: at a live
state `t`, the mean of `F` over the states that `ρ t` draws; at a dead state, zero. -/
def after {σ τ α : Type} (ρ : τ → PMF σ) (Live' : τ → Prop) (F : α × σ → ℝ≥0∞) (r : α × τ) : ℝ≥0∞ :=
  if Live' r.2 then mean (ρ r.2) (fun s => F (r.1, s)) else 0

/-- **Deferred draws on live states.** Let `h` be a host on states `σ` and `h'` a host on states `τ`, each of which keeps a
dead state dead. Let `ρ t` draw a state of `h` from a state `t` of `h'`, and let `Inv` hold on each live result of `h'` from a live
state of `Inv`. Suppose that at each call, from each live state `t` of `Inv`, a draw from `ρ t` followed by a step of `h`
gives a test that is zero on dead states the mean that a step of `h'` followed by a draw from `ρ` gives it, counting live
results alone. Then the same holds for a whole run of any program.

The claim says nothing of dead states, and nothing of how likely a run is to reach one. -/
def DeferLive : Prop :=
  ∀ {Q σ τ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (ρ : τ → PMF σ) (Live : σ → Prop) (Live' : τ → Prop) (Inv : τ → Prop),
    (∀ x s, ¬ Live s → ∀ r ∈ (h x s).support, ¬ Live r.2) →
    (∀ x t, ¬ Live' t → ∀ r ∈ (h' x t).support, ¬ Live' r.2) →
    (∀ x t, Inv t → Live' t → ∀ r ∈ (h' x t).support, Live' r.2 → Inv r.2) →
    (∀ x t, Inv t → Live' t → ∀ Φ : R x × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → Φ r = 0) →
      mean ((ρ t).bind (h x)) Φ = mean (h' x t) (after ρ Live' Φ)) →
    ∀ {α : Type} (p : Prog Q R α) (t : τ), Inv t → Live' t → ∀ F : α × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → F r = 0) →
      mean ((ρ t).bind (lawWith h p)) F = mean (lawWith h' p t) (after ρ Live' F)

/-- **Rewriting.** Two hosts on one kind of state keep a dead state dead, and from each live state of `Inv` they give each
live result the same mass. `Inv` need hold only on the live results of the second host. Then a run of either host gives
one mean to each test that is zero on dead states. -/
def RewriteLive : Prop :=
  ∀ {Q σ : Type} {R : Q → Type} (h h' : (x : Q) → σ → PMF (R x × σ)) (Live Inv : σ → Prop),
    (∀ x s, ¬ Live s → ∀ r ∈ (h x s).support, ¬ Live r.2) →
    (∀ x s, ¬ Live s → ∀ r ∈ (h' x s).support, ¬ Live r.2) →
    (∀ x s, Inv s → Live s → ∀ r ∈ (h' x s).support, Live r.2 → Inv r.2) →
    (∀ x s, Inv s → Live s → ∀ r, Live r.2 → h x s r = h' x s r) →
    ∀ {α : Type} (p : Prog Q R α) (s : σ), Inv s → Live s → ∀ F : α × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → F r = 0) →
      mean (lawWith h p s) F = mean (lawWith h' p s) F

/-- **Abstraction.** The second host keeps more state than the first, and `abs` forgets the extra part. A state of the second
host is live when its image is. Both hosts keep a dead state dead. Suppose that from each live state `t` of `Inv`, each live
result of the first host from `abs t` has the mass that the second host from `t` gives to the results that `abs` maps to it.
Then a run of the first host from `abs t` gives a test that is zero on dead states the mean that a run of the second host
from `t` gives it after `abs`. -/
def AbstractLive : Prop :=
  ∀ {Q σ τ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (abs : τ → σ) (Live : σ → Prop) (Inv : τ → Prop),
    (∀ x s, ¬ Live s → ∀ r ∈ (h x s).support, ¬ Live r.2) →
    (∀ x t, ¬ Live (abs t) → ∀ r ∈ (h' x t).support, ¬ Live (abs r.2)) →
    (∀ x t, Inv t → Live (abs t) → ∀ r ∈ (h' x t).support, Live (abs r.2) → Inv r.2) →
    (∀ x t, Inv t → Live (abs t) → ∀ r, Live r.2 → h x (abs t) r = (h' x t).map (fun r' => (r'.1, abs r'.2)) r) →
    ∀ {α : Type} (p : Prog Q R α) (t : τ), Inv t → Live (abs t) → ∀ F : α × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → F r = 0) →
      mean (lawWith h p (abs t)) F = mean (lawWith h' p t) (fun r => F (r.1, abs r.2))

/-- **A part of a step.** The kernels `k` and `k'` are parts of a step of the first and the second host, from `A` to `B` and from `A'` to
`B'`. The kernel `ρA` draws a value of `A` from one of `A'`, and `ρB` a value of `B` from one of `B'`. A value of `B` for which `Doomed` holds is one
from which the step, and so the run, ends dead; `Alive'` marks the values of `B'` from which it may end live. From each
value of `Good`, a draw from `ρA` followed by `k` gives each test that is zero on doomed values the mean that `k'` followed
by a draw from `ρB` gives it, counting values of `Alive'` alone. So a fault that a step notes only after the part
that causes it is handled part by part. -/
def Defers {A A' B B' : Type} (ρA : A' → PMF A) (ρB : B' → PMF B) (Doomed : B → Prop) (Alive' : B' → Prop)
    (Good : A' → Prop) (k : A → PMF B) (k' : A' → PMF B') : Prop :=
  ∀ a', Good a' → ∀ Φ : B → ℝ≥0∞, (∀ b, Doomed b → Φ b = 0) →
    mean ((ρA a').bind k) Φ = mean (k' a') fun b' => if Alive' b' then mean (ρB b') Φ else 0

/-- **Parts in turn.** Two parts that each defer draws, one after the other, defer them as one part. The second parts keep
a doomed value doomed and a value that is not alive not alive, and the first part of the second host leads from a good value
to a good value of the second part whenever it leads to an alive one. -/
def DefersBind : Prop :=
  ∀ {A A' B B' C C' : Type} (ρA : A' → PMF A) (ρB : B' → PMF B) (ρC : C' → PMF C) (DB : B → Prop) (LB' : B' → Prop)
    (DC : C → Prop) (LC' : C' → Prop) (GA : A' → Prop) (GB : B' → Prop) (k₁ : A → PMF B) (k₁' : A' → PMF B')
    (k₂ : B → PMF C) (k₂' : B' → PMF C'),
    Defers ρA ρB DB LB' GA k₁ k₁' → Defers ρB ρC DC LC' GB k₂ k₂' →
    (∀ b, DB b → ∀ c ∈ (k₂ b).support, DC c) → (∀ b', ¬ LB' b' → ∀ c' ∈ (k₂' b').support, ¬ LC' c') →
    (∀ a', GA a' → ∀ b' ∈ (k₁' a').support, LB' b' → GB b') →
    Defers ρA ρC DC LC' GA (fun a => (k₁ a).bind k₂) (fun a' => (k₁' a').bind k₂')

/-- A whole step that defers draws, with answers and states, gives the step premise of `DeferLive`: the doomed results are
those with a dead state, the alive ones those with a live state, and the answer passes through the draw unchanged. -/
def DefersStep : Prop :=
  ∀ {Q σ τ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (ρ : τ → PMF σ) (Live : σ → Prop) (Live' : τ → Prop) (Inv : τ → Prop) (x : Q),
    Defers ρ (fun r : R x × τ => (ρ r.2).map (r.1, ·)) (fun r => ¬ Live r.2) (fun r => Live' r.2)
      (fun t => Inv t ∧ Live' t) (h x) (h' x) →
    ∀ t, Inv t → Live' t → ∀ Φ : R x × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → Φ r = 0) →
      mean ((ρ t).bind (h x)) Φ = mean (h' x t) (after ρ Live' Φ)

/-- **The closing form.** Under the premises of `DeferLive`, a test `F` of the first host's end that every draw of `ρ` from a live
state `t` turns into the value `F' (a, t)` (for example, when `ρ` keeps the log and the record of faults that `F` reads), and
a test `F'` that is zero on dead states, have one mean over the two runs. -/
def DeferClose : Prop :=
  ∀ {Q σ τ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (ρ : τ → PMF σ) (Live : σ → Prop) (Live' : τ → Prop) (Inv : τ → Prop),
    (∀ x s, ¬ Live s → ∀ r ∈ (h x s).support, ¬ Live r.2) →
    (∀ x t, ¬ Live' t → ∀ r ∈ (h' x t).support, ¬ Live' r.2) →
    (∀ x t, Inv t → Live' t → ∀ r ∈ (h' x t).support, Live' r.2 → Inv r.2) →
    (∀ x t, Inv t → Live' t → ∀ Φ : R x × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → Φ r = 0) →
      mean ((ρ t).bind (h x)) Φ = mean (h' x t) (after ρ Live' Φ)) →
    ∀ {α : Type} (p : Prog Q R α) (t : τ), Inv t → Live' t → ∀ (F : α × σ → ℝ≥0∞) (F' : α × τ → ℝ≥0∞),
      (∀ r, ¬ Live r.2 → F r = 0) → (∀ a t, Live' t → ∀ s ∈ (ρ t).support, F (a, s) = F' (a, t)) →
      (∀ a t, ¬ Live' t → F' (a, t) = 0) →
      mean ((ρ t).bind (lawWith h p)) F = mean (lawWith h' p t) F'

/-! ## A field that one step reads -/

/-- Draws afresh, from `ν n`, the field of each name `n` of the list in turn, and writes it into the state with `set`. -/
def redraw {σ N : Type} {V : N → Type} (ν : (n : N) → PMF (V n)) (set : σ → (n : N) → V n → σ) : List N → σ → PMF σ
  | [], s => PMF.pure s
  | n :: l, s => (ν n).bind fun v => redraw ν set l (set s n v)

/-- The states that differ from `s` by writes of fields alone. -/
inductive Writes {σ N : Type} {V : N → Type} (set : σ → (n : N) → V n → σ) (s : σ) : σ → Prop
  | refl : Writes set s s
  | write {s' : σ} (n : N) (v : V n) : Writes set s s' → Writes set s (set s' n v)

/-- `set` writes the field of one name. A second write of that name replaces the first, writes of two names commute, and a
write changes neither the list of pending names nor whether the state is live. -/
structure Fields {σ N : Type} {V : N → Type} (set : σ → (n : N) → V n → σ) (pend : σ → List N) (Live : σ → Prop) :
    Prop where
  same : ∀ s n (v w : V n), set (set s n v) n w = set s n w
  comm : ∀ s n m (v : V n) (w : V m), n ≠ m → set (set s n v) m w = set (set s m w) n v
  pend_set : ∀ s n (v : V n), pend (set s n v) = pend s
  live_set : ∀ s n (v : V n), Live (set s n v) ↔ Live s

/-- **A field read once.** Each name may hold a field, and `pend s` lists the names whose field the state holds and that no step
has read. The kernel `redraw ν set (pend s) s` draws these fields afresh. Suppose that at each call, from each live state `s` of
`Inv`:

1. the names `used x s`, whose fields the step reads, are pending;
2. the step of the first host commutes with a write of any other pending name, from any state that differs from `s` by writes;
3. the step of the second host is a fresh draw of the fields of `used x s` followed by the step of the first host;
4. after the step of the second host, a fresh draw of the pending fields has the law of a fresh draw of those that were pending
   before and not read. So a name that the step adds to the pending ones has a field that the step drew afresh.

Then a run of the first host, from a state whose pending fields are drawn afresh, gives a test that is zero on dead states the
mean that a run of the second host gives it when the pending fields are drawn afresh at its end.

The claim leaves to its user the proof that a test of the end reads no pending field. -/
def FieldOnce : Prop :=
  ∀ {Q σ N : Type} {R : Q → Type} {V : N → Type} (h h' : (x : Q) → σ → PMF (R x × σ)) (ν : (n : N) → PMF (V n))
    (set : σ → (n : N) → V n → σ) (pend : σ → List N) (used : (x : Q) → σ → List N) (Live Inv : σ → Prop),
    Fields set pend Live →
    (∀ x s, ¬ Live s → ∀ r ∈ (h x s).support, ¬ Live r.2) →
    (∀ x s, ¬ Live s → ∀ r ∈ (h' x s).support, ¬ Live r.2) →
    (∀ x s, Inv s → Live s → ∀ r ∈ (h' x s).support, Live r.2 → Inv r.2) →
    (∀ x s, Inv s → Live s → ∀ n ∈ used x s, n ∈ pend s) →
    (∀ x s, Inv s → Live s → ∀ s', Writes set s s' → ∀ n ∈ pend s, n ∉ used x s → ∀ v : V n,
      h x (set s' n v) = (h x s').map fun r => (r.1, set r.2 n v)) →
    (∀ x s, Inv s → Live s → (redraw ν set (used x s) s).bind (h x) = h' x s) →
    (∀ x s, Inv s → Live s → ((h' x s).bind fun r => (redraw ν set (pend r.2) r.2).map (r.1, ·)) =
      (h' x s).bind fun r => (redraw ν set ((pend s).filter (· ∉ used x s)) r.2).map (r.1, ·)) →
    ∀ {α : Type} (p : Prog Q R α) (s : σ), Inv s → Live s → ∀ F : α × σ → ℝ≥0∞, (∀ r, ¬ Live r.2 → F r = 0) →
      mean ((redraw ν set (pend s) s).bind (lawWith h p)) F =
        mean (lawWith h' p s) (after (fun t => redraw ν set (pend t) t) Live F)

/-! ## Conditioning -/

/-- Conditioning an image on a test is conditioning the draw on the test of its image, then taking the image. -/
def GivenMap : Prop :=
  ∀ {β γ : Type} (p : PMF β) (g : β → γ) (test : γ → Prop),
    given (p.map g) test = (given p fun x => test (g x)).map g

/-- Conditioning twice is conditioning once on both tests, when both can pass together. -/
def GivenGiven : Prop :=
  ∀ {β : Type} (p : PMF β) (A B : β → Prop), p.toOuterMeasure {x | A x ∧ B x} ≠ 0 →
    given (given p A) B = given p fun x => A x ∧ B x

/-- Drawing `x` from `p` given `A` and showing `f x` is drawing the shown value first, from its own law, and then `x` from
`p` given `A` and that value. The test `A` must be able to pass. -/
def GivenSplit : Prop :=
  ∀ {β γ : Type} (p : PMF β) (A : β → Prop) (f : β → γ), p.toOuterMeasure {x | A x} ≠ 0 →
    ((given p A).map f).bind (fun y => (given p fun x => A x ∧ f x = y).map fun x => (y, x)) =
      (given p A).map fun x => (f x, x)

/-- If a map `Ψ` with two parts sends `p` to `μ`, then the second part given the first is the same under `p` and under `μ`. -/
def GivenImage : Prop :=
  ∀ {β γ δ : Type} (p : PMF β) (Ψ : β → γ × δ) (μ : PMF (γ × δ)) (y : γ), p.map Ψ = μ →
    (given p fun x => (Ψ x).1 = y).map (fun x => (Ψ x).2) = (given μ fun z => z.1 = y).map Prod.snd

/-! ## Replay -/

/-- The value that a table fixes for a program: the run that answers each call from the table. It is `none` if the program
draws, or calls a point that the table lacks. -/
def replay {Z α : Type} {V : Z → Type} (T : Tab V) : Prog Z V α → Option α
  | .ret a => some a
  | .draw _ _ => none
  | .ask z k => match T z with
    | some v => replay T (k v)
    | none => none

/-- The table `T'` holds every value that `T` holds. -/
def Extends {Z : Type} {V : Z → Type} (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v

/-- **Replay.** If the table fixes the value of a program, a run of the program under the random oracles from that table returns
this value and leaves the table as it is. -/
def Replay : Prop :=
  ∀ {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) (a : α),
    replay T p = some a → lawWith (ro ν) p T = PMF.pure (a, T)

/-- Under random oracles the table only grows. -/
def ReplayGrows : Prop :=
  ∀ {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V),
    ∀ r ∈ (lawWith (ro ν) p T).support, Extends T r.2

/-- A larger table fixes the same value. -/
def ReplayMono : Prop :=
  ∀ {Z α : Type} {V : Z → Type} (p : Prog Z V α) (T T' : Tab V) (a : α), Extends T T' →
    replay T p = some a → replay T' p = some a

/-- After a run of a program that draws nothing, the table fixes the value that the run returned. -/
def ReplayRecords : Prop :=
  ∀ {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V), NoDraw p →
    ∀ r ∈ (lawWith (ro ν) p T).support, replay r.2 p = some r.1

/-- A program that draws nothing, run again from any table that holds the table after its first run, returns the value of the
first run and leaves the table as it is. -/
def ReplayLater : Prop :=
  ∀ {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T₀ T : Tab V), NoDraw p →
    ∀ r ∈ (lawWith (ro ν) p T₀).support, Extends r.2 T → lawWith (ro ν) p T = PMF.pure (r.1, T)

end Nunatak.Engine.Tools
