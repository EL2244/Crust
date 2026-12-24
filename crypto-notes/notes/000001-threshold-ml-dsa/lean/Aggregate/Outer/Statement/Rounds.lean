import Mathlib
/-! # Public-coin protocols as trees, and doomed states

This module models a public-coin protocol, run from a fixed input, as a tree of prover messages and verifier
challenges. The tree ends by rejecting or by handing on a new claim. The predicate `Doomed` is a state function with a
given round error, and the module proves that it survives sequential composition, conjunctions, and finite lists of
candidates, whose errors add. The module also defines round-by-round knowledge soundness, with an extractor, for a
flat verifier of `k` rounds with uniform challenges, and says when a tree realises such a verifier. These are the
tools behind the round errors of both proofs (section 9 of specs/aggregate-proof-system.md and section 11 of specs/aggregate-inner-proof.md). -/

open scoped ENNReal

namespace Aggregate.Circuit.Rounds

/-- `Pr μ S` is the probability of the set `S` under the discrete distribution `μ`. It is the outer measure of `S`. -/
noncomputable abbrev Pr {α : Type} (μ : PMF α) (S : Set α) : ℝ≥0∞ := μ.toOuterMeasure S

/-- A public-coin protocol with output claims in `S`, as a tree. `done o` ends the run: `none` rejects and `some s` hands
on the claim `s`. `send M k` takes a prover message `m` of type `M` and goes on with `k m`, and `chal C μ k` draws a
challenge `c` from the distribution `μ` on `C` and goes on with `k c`. -/
inductive Prot (S : Type) : Type 1
  | done (o : Option S) : Prot S
  | send (M : Type) (k : M → Prot S) : Prot S
  | chal (C : Type) (μ : PMF C) (k : C → Prot S) : Prot S

namespace Prot

variable {S T : Type}

/-- Sequential composition: `p.bind q` runs `p`, and where `p` hands on a claim `s` it goes on with `q s`. A rejection of
`p` stays a rejection. -/
def bind : Prot S → (S → Prot T) → Prot T
  | done none, _ => done none
  | done (some s), q => q s
  | send M k, q => send M fun m => (k m).bind q
  | chal C μ k, q => chal C μ fun c => (k c).bind q

/-- `check b k` goes on with `k` if `b` holds, and rejects otherwise. -/
def check (b : Prop) [Decidable b] (k : Prot S) : Prot S := if b then k else done none

/-- `ret s` ends the run and hands on the claim `s`. -/
def ret (s : S) : Prot S := done (some s)

/-- `Doomed κ R p` says that the tree `p` is doomed for the set `R` of true claims with round error `κ`. A rejection is
doomed, and an end with claim `s` is doomed if `R s` fails. A prover node is doomed if every message leads to a doomed
tree, and a challenge node is doomed if the challenges that lead to a tree that is not doomed have probability at most
`κ`. -/
def Doomed (κ : ℝ≥0∞) (R : S → Prop) : Prot S → Prop
  | done none => True
  | done (some s) => ¬ R s
  | send _ k => ∀ m, Doomed κ R (k m)
  | chal _ μ k => Pr μ {c | ¬ Doomed κ R (k c)} ≤ κ

@[simp] lemma doomed_reject {κ : ℝ≥0∞} {R : S → Prop} : Doomed κ R (done none) := trivial
@[simp] lemma doomed_ret {κ : ℝ≥0∞} {R : S → Prop} {s : S} : Doomed κ R (ret s) ↔ ¬ R s := Iff.rfl
@[simp] lemma doomed_done_some {κ : ℝ≥0∞} {R : S → Prop} {s : S} :
    Doomed κ R (done (some s)) ↔ ¬ R s := Iff.rfl
@[simp] lemma doomed_send {κ : ℝ≥0∞} {R : S → Prop} {M : Type} {k : M → Prot S} :
    Doomed κ R (send M k) ↔ ∀ m, Doomed κ R (k m) := Iff.rfl
@[simp] lemma doomed_chal {κ : ℝ≥0∞} {R : S → Prop} {C : Type} {μ : PMF C} {k : C → Prot S} :
    Doomed κ R (chal C μ k) ↔ Pr μ {c | ¬ Doomed κ R (k c)} ≤ κ := Iff.rfl

lemma doomed_check {κ : ℝ≥0∞} {R : S → Prop} {b : Prop} [Decidable b] {k : Prot S} :
    Doomed κ R (check b k) ↔ (b → Doomed κ R k) := by
  unfold check; split <;> simp_all

lemma doomed_chal_of_bad {κ : ℝ≥0∞} {R : S → Prop} {C : Type} {μ : PMF C} {k : C → Prot S}
    (Bad : Set C) (hB : Pr μ Bad ≤ κ) (h : ∀ c, c ∉ Bad → Doomed κ R (k c)) :
    Doomed κ R (chal C μ k) :=
  le_trans (MeasureTheory.measure_mono fun c hc => by
    by_contra hn; exact hc (h c hn)) hB

theorem Doomed.mono {κ κ' : ℝ≥0∞} {R R' : S → Prop} (hκ : κ ≤ κ') (hR : ∀ s, R' s → R s) :
    ∀ {p : Prot S}, Doomed κ R p → Doomed κ' R' p
  | done none, _ => trivial
  | done (some s), h => fun h' => h (hR s h')
  | send _ _, h => fun m => Doomed.mono hκ hR (h m)
  | chal _ _ _, h => doomed_chal_of_bad _ (le_trans h hκ) fun _ hc =>
      Doomed.mono hκ hR (not_not.mp hc)

theorem Doomed.bind {κ : ℝ≥0∞} {R : S → Prop} {R' : T → Prop} {q : S → Prot T}
    (hq : ∀ s, ¬ R s → Doomed κ R' (q s)) : ∀ {p : Prot S}, Doomed κ R p → Doomed κ R' (p.bind q)
  | done none, _ => trivial
  | done (some s), h => hq s h
  | send _ _, h => fun m => Doomed.bind hq (h m)
  | chal _ _ _, h => doomed_chal_of_bad _ h fun _ hc => Doomed.bind hq (not_not.mp hc)

theorem doomed_of_false (κ : ℝ≥0∞) : ∀ p : Prot S, Doomed κ (fun _ => False) p
  | done none => trivial
  | done (some _) => not_false
  | send _ k => fun m => doomed_of_false κ (k m)
  | chal _ μ k => doomed_chal_of_bad ∅ (by simp [Pr]) fun c _ => doomed_of_false κ (k c)

/-- `p.map f` runs `p` and applies `f` to the claim that it hands on. A rejection stays a rejection. -/
def map (f : S → T) (p : Prot S) : Prot T := p.bind fun s => ret (f s)

theorem Doomed.map {κ : ℝ≥0∞} {R : S → Prop} {R' : T → Prop} {f : S → T} {p : Prot S}
    (h : Doomed κ R p) (hf : ∀ s, R' (f s) → R s) : Doomed κ R' (p.map f) :=
  Doomed.bind (q := fun s => ret (f s)) (fun s hs => doomed_ret.2 fun h' => hs (hf s h')) h

theorem Doomed.list {Z : Type} (L : Finset Z) (κ : Z → ℝ≥0∞) (R : Z → S → Prop) :
    ∀ {p : Prot S}, (∀ z ∈ L, Doomed (κ z) (R z) p) →
      Doomed (∑ z ∈ L, κ z) (fun s => ∃ z ∈ L, R z s) p
  | done none, _ => trivial
  | done (some s), h => fun ⟨z, hz, hr⟩ => h z hz hr
  | send _ _, h => fun m => Doomed.list L κ R fun z hz => h z hz m
  | chal C μ k, h => by
      refine doomed_chal_of_bad (⋃ z ∈ L, {c | ¬ Doomed (κ z) (R z) (k c)}) ?_ ?_
      · exact le_trans (MeasureTheory.measure_biUnion_finset_le _ _)
          (Finset.sum_le_sum fun z hz => h z hz)
      · intro c hc
        refine Doomed.list L κ R fun z hz => ?_
        by_contra hn
        exact hc (Set.mem_biUnion hz hn)

theorem Doomed.and_left {κ : ℝ≥0∞} {R R' : S → Prop} {p : Prot S} (h : Doomed κ R p) :
    Doomed κ (fun s => R s ∧ R' s) p := h.mono le_rfl fun _ h => h.1

theorem Doomed.and_right {κ : ℝ≥0∞} {R R' : S → Prop} {p : Prot S} (h : Doomed κ R' p) :
    Doomed κ (fun s => R s ∧ R' s) p := h.mono le_rfl fun _ h => h.2

/-- `Sends p p'` holds if `p'` is reached from `p` by prover messages alone. `refl` is the empty run, and `step m` takes
the message `m` at a prover node and goes on from the chosen branch. -/
inductive Sends : Prot S → Prot S → Prop
  | refl (p : Prot S) : Sends p p
  | step {M : Type} {k : M → Prot S} (m : M) {p' : Prot S} : Sends (k m) p' → Sends (send M k) p'

theorem Doomed.sends {κ : ℝ≥0∞} {R : S → Prop} {p p' : Prot S} (h : Sends p p') :
    Doomed κ R p → Doomed κ R p' := by
  induction h with
  | refl => exact id
  | step m _ ih => exact fun hd => ih (hd m)

end Prot

/-- Round-by-round soundness with error `κ` of a `k`-round public-coin verifier `acc` for the relation `R`, with
statements `X`, witnesses `W`, messages `M` and challenges uniform in `Y`. The field `doomed` is the state function on
a statement and a transcript of (message, challenge) pairs, and `E` is the extractor, which maps a statement, a
transcript and the next message to a witness. `init` says that the empty transcript is doomed for every statement.
`step` says that, with fewer than `k` rounds done, from a doomed transcript and a message whose extracted witness
fails `R`, a uniform challenge leaves the doomed states with probability at most `κ`. `final` says that `acc` rejects
every last message after a doomed transcript of `k` rounds. -/
structure RBR {X W M Y : Type} [Fintype Y] [Nonempty Y] (k : ℕ) (R : X → W → Prop)
    (acc : X → List (M × Y) → M → Prop) (κ : ℝ≥0∞) where
  doomed : X → List (M × Y) → Prop
  E : X → List (M × Y) → M → W
  init : ∀ x, doomed x []
  step : ∀ x tr m, tr.length < k → doomed x tr → ¬ R x (E x tr m) →
    Pr (PMF.uniformOfFintype Y) {y | ¬ doomed x (tr ++ [(m, y)])} ≤ κ
  final : ∀ x tr m, tr.length = k → doomed x tr → ¬ acc x tr m

/-- `Realises acc n tr p` says that the tree `p` realises the flat verifier `acc` from the transcript `tr` with `n` rounds
left. With no round left, if `acc` accepts some last message after `tr`, then `p` reaches the accepting end `done
(some ())` by prover messages alone. With `n + 1` rounds left, for each message `m` either `acc` accepts no last
message after `tr`, a pair `(m, y)` and `n` further pairs, or `p` reaches by prover messages a challenge node whose
distribution is the image of the uniform distribution on `Y` under some `f`, and for each `y` its branch at `f y`
realises `acc` from `tr ++ [(m, y)]` with `n` rounds left. -/
def Realises {M Y : Type} [Fintype Y] [Nonempty Y] (acc : List (M × Y) → M → Prop) :
    ℕ → List (M × Y) → Prot Unit → Prop
  | 0, tr, p => ∀ m, acc tr m → Prot.Sends p (Prot.done (some ()))
  | n + 1, tr, p => ∀ m,
      (∀ y tr' m', tr'.length = n → ¬ acc (tr ++ (m, y) :: tr') m') ∨
      ∃ (C : Type) (μ : PMF C) (k : C → Prot Unit) (f : Y → C),
        Prot.Sends p (Prot.chal C μ k) ∧ (PMF.uniformOfFintype Y).map f = μ ∧
          ∀ y, Realises acc n (tr ++ [(m, y)]) (k (f y))

end Aggregate.Circuit.Rounds
