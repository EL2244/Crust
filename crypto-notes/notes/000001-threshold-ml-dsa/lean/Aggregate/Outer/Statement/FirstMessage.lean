import Aggregate.Outer.Statement.Rounds
/-! # From a doomed protocol tree to round-by-round knowledge soundness

This module proves two facts on `Pr`, the probability of a set under a distribution: monotonicity and the rule for an image distribution. It defines `RealisesFirst`, which ties a
verifier's flat rounds to a protocol tree whose first message is decoded by `dec`, and `Lost`, which holds at a
transcript when some doomed tree realises the verifier from there. Its main definition `RBR.ofTree` builds
round-by-round knowledge soundness with round error `κ` for a verifier with n + 1 rounds. It assumes that the tree
meets `RealisesFirst` for the verifier, and that the rest of the tree is doomed whenever the extractor's output on the
first message is no witness. This frame serves the round errors of section 9 of specs/aggregate-proof-system.md and
section 11 of specs/aggregate-inner-proof.md. -/

open scoped ENNReal

namespace Aggregate.Circuit.Rounds

theorem Pr_mono {α : Type} (μ : PMF α) {S T : Set α} (h : S ⊆ T) : Pr μ S ≤ Pr μ T :=
  MeasureTheory.measure_mono h

theorem Pr_map {α β : Type} (μ : PMF α) (f : α → β) (S : Set β) : Pr (μ.map f) S = Pr μ (f ⁻¹' S) :=
  PMF.toOuterMeasure_map_apply _ _ _

end Aggregate.Circuit.Rounds

open scoped ENNReal

namespace Aggregate.Circuit.Rounds

variable {X W M Y : Type} [Fintype Y] [Nonempty Y]

/-- This predicate strengthens `Realises` with n + 1 rounds left at the empty transcript: the tree's first message must be
`dec m`, where `m` is the verifier's first message. It claims one of two cases for every `m`. In the first case, `acc`
rejects every transcript made of `m` with any challenge, exactly `n` more rounds and any last message. In the second
case, there are `C`, `μ`, `k` and `f` such that `p (dec m)` reaches the challenge node `Prot.chal C μ k` in the sense
of `Prot.Sends`, and `μ` is the image of the uniform distribution on `Y` under `f`. The second case also requires, for
each challenge `y`, that the subtree `k (f y)` realises `acc` with `n` rounds left at the transcript `[(m, y)]`. -/
def RealisesFirst {M₁ : Type} (acc : List (M × Y) → M → Prop) (n : ℕ) (dec : M → M₁)
    (p : M₁ → Prot Unit) : Prop :=
  ∀ m, (∀ y tr' m', tr'.length = n → ¬ acc ((m, y) :: tr') m') ∨
    ∃ (C : Type) (μ : PMF C) (k : C → Prot Unit) (f : Y → C),
      Prot.Sends (p (dec m)) (Prot.chal C μ k) ∧ (PMF.uniformOfFintype Y).map f = μ ∧
        ∀ y, Realises acc n [(m, y)] (k (f y))

theorem realises_of_rejects (acc : List (M × Y) → M → Prop) : ∀ (n : ℕ) (tr : List (M × Y)),
    (∀ tr' m', tr'.length = n → ¬ acc (tr ++ tr') m') → Realises acc n tr (Prot.done none)
  | 0, tr, h => fun m hm => absurd hm (by simpa using h [] m rfl)
  | n + 1, _, h => fun m => Or.inl fun y tr' m' hl => h ((m, y) :: tr') m' (by simp [hl])

/-- The state function that a check tree gives. `Lost acc κ n tr` holds if some tree `p` is realised by the acceptance
predicate `acc` after transcript `tr` with `n` rounds left. That tree must also be doomed with round error `κ`. -/
def Lost (acc : List (M × Y) → M → Prop) (κ : ℝ≥0∞) (n : ℕ) (tr : List (M × Y)) : Prop :=
  ∃ p, Realises acc n tr p ∧ Prot.Doomed κ (fun _ => True) p

theorem lost_step {acc : List (M × Y) → M → Prop} {κ : ℝ≥0∞} {n : ℕ} {tr : List (M × Y)} {m : M}
    {p : Prot Unit} (hd : Prot.Doomed κ (fun _ => True) p)
    (h : (∀ y tr' m', tr'.length = n → ¬ acc (tr ++ (m, y) :: tr') m') ∨
      ∃ (C : Type) (μ : PMF C) (k : C → Prot Unit) (f : Y → C),
        Prot.Sends p (Prot.chal C μ k) ∧ (PMF.uniformOfFintype Y).map f = μ ∧
          ∀ y, Realises acc n (tr ++ [(m, y)]) (k (f y))) :
    Pr (PMF.uniformOfFintype Y) {y | ¬ Lost acc κ n (tr ++ [(m, y)])} ≤ κ := by
  rcases h with h | ⟨C, μ, k, f, hs, hf, hr⟩
  · have : {y | ¬ Lost acc κ n (tr ++ [(m, y)])} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => hy ⟨Prot.done none,
        realises_of_rejects acc n _ fun tr' m' hl => by simpa using h y tr' m' hl, trivial⟩
    rw [this]; simp [Pr]
  · have h1 := Prot.doomed_chal.1 (hd.sends hs)
    rw [← hf, Pr_map] at h1
    exact le_trans (Pr_mono _ fun y hy hk => hy ⟨_, hr y, hk⟩) h1

theorem lost_final {acc : List (M × Y) → M → Prop} {κ : ℝ≥0∞} {tr : List (M × Y)}
    (h : Lost acc κ 0 tr) (m : M) : ¬ acc tr m := by
  obtain ⟨p, hr, hd⟩ := h
  exact fun ha => (hd.sends (hr m ha)) trivial

/-- This function returns the first message of a transcript that is followed by a pending message `m`. It returns the
message of the transcript's first pair, or `m` itself when the transcript is empty. -/
def firstMsg : List (M × Y) → M → M
  | [], m => m
  | a :: _, _ => a.1

/-- `RBR.ofTree` builds round-by-round knowledge soundness with `n + 1` rounds and round error `κ` from the trees `p`,
where the extractor applies `ext` to the transcript's first message as decoded by `dec`. It needs `hreal`, that each
verifier realises its tree in the sense of `RealisesFirst`, and `hdoom`, that the tree `p x m₁` is doomed with error
`κ` whenever `ext x m₁` is no witness for `R`. A transcript counts as doomed if it is empty or satisfies `Lost` with n
+ 1 minus its length rounds left. -/
def RBR.ofTree {M₁ : X → Type} (n : ℕ) (R : X → W → Prop) (acc : X → List (M × Y) → M → Prop)
    (κ : ℝ≥0∞) (dec : ∀ x, M → M₁ x) (p : ∀ x, M₁ x → Prot Unit) (ext : ∀ x, M₁ x → W)
    (hreal : ∀ x, RealisesFirst (acc x) n (dec x) (p x))
    (hdoom : ∀ x m₁, ¬ R x (ext x m₁) → Prot.Doomed κ (fun _ => True) (p x m₁)) :
    RBR (n + 1) R acc κ where
  doomed x tr := tr = [] ∨ Lost (acc x) κ (n + 1 - tr.length) tr
  E x tr m := ext x (dec x (firstMsg tr m))
  init _ := Or.inl rfl
  step x tr m hl hd hE := by
    have e : n + 1 - (tr.length + 1) = n - tr.length := by omega
    refine le_trans (Pr_mono _ (T := {y | ¬ Lost (acc x) κ (n - tr.length) (tr ++ [(m, y)])})
      fun y hy hL => hy (Or.inr (by simpa [e] using hL))) ?_
    rcases hd with rfl | ⟨q, hr, hq⟩
    · exact lost_step (tr := []) (n := n) (hdoom x _ hE) (hreal x m)
    · rw [show n + 1 - tr.length = (n - tr.length) + 1 by omega] at hr
      exact lost_step hq (hr m)
  final x tr m hl hd := by
    rcases hd with rfl | hd
    · simp at hl
    · rw [hl, Nat.sub_self] at hd
      exact lost_final hd m

end Aggregate.Circuit.Rounds
