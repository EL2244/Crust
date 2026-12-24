import MoulinMajority.Witness.Bytes.RunEndSays
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
open Common.Hop (fixed_bind fixed_pure fixed_map)
variable {G : Setup} (k : Kit G) (level : ℕ)

theorem re_named0 (g : Oracles) (acc : Option (Account G)) (s : State G) :
    fixed g (acc.elim (pure false) fun y => ends (BlameFails 0) y s) = PMF.pure false := by
  rcases acc with _ | ⟨⟨key, p, l, m⟩, r⟩
  · rfl
  · simp [ends, BlameFails] <;> rfl

variable {k level}

theorem re_lost0 (g : Oracles) (acc : Option (Account G)) (flag : Bool) (u : Bool × Win) (d : Hosts G)
    (s : State G) (hr : s.reports = []) (h5 : s.stored.length ≤ 5) (hf : ¬ SharesMisfiled d s) (hu : ¬ RunUnapproved d s) :
    fixed g (lost 0 ((far, acc, flag), u, d) s) = PMF.pure false := by
  rw [split, fixed_map, parts_eq g 0 _ s (re_named0 g acc s) (far_wins g u d s h5) (broken_nil g s hr)
    (decide_eq_false hf) (decide_eq_false hu), PMF.pure_map]
  rfl

theorem re_lost1 (g : Oracles) (y : Account G) (flag : Bool) (u : Bool × Win) (d : Hosts G)
    (s : State G) (hr : s.reports = []) (h5 : s.stored.length ≤ 5) (hf : ¬ SharesMisfiled d s) (hu : ¬ RunUnapproved d s) :
    fixed g (lost 1 ((far, some y, flag), u, d) s) = PMF.pure (decide (BlameFails 1 y.1 ∧ ∀ a ∈ s.runs,
      List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports)) := by
  rw [split, fixed_map, parts_eq g 1 _ s (n := decide (BlameFails 1 y.1 ∧ ∀ a ∈ s.runs,
      List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports)) rfl
    (far_wins g u d s h5) (broken_nil g s hr) (decide_eq_false hf) (decide_eq_false hu), PMF.pure_map]
  simp [List.any]

variable (k)

theorem re_pure_iff {γ : Type} (a b : γ) : PMF.pure a = PMF.pure b ↔ a = b :=
  ⟨fun h => (PMF.mem_support_pure_iff b a).1 (by rw [← h]; exact (PMF.mem_support_pure_iff a a).2 rfl), fun h => h ▸ rfl⟩

theorem re_says0 (g : (z : (whole k 0).Z) → (whole k 0).V z) (hg : ReTame k 0 g) (acc : Option (Account G))
    (σ : (whole k 0).σ) (hl : ∀ a ∈ σ.2, ∀ z y, a = ⟨.inr z, y⟩ → ¬ Odd k 0 z y) (hr : σ.1.2.1.2.2.2.reports = [])
    (h5 : σ.1.2.1.2.2.2.stored.length ≤ 5) (hf : ¬ SharesMisfiled σ.1.1 σ.1.2.1.2.2.2) (hu : ¬ RunUnapproved σ.1.1 σ.1.2.1.2.2.2)
    (hU : ¬ ByteMove.Unequal σ.1.2.1.1 σ.1.2.2.1) (hM : ByteMove.Matches σ.1.2.1.1 (σ.1.2.1.2.2.2.stored.map fun y => (y.1, y.2.1))) :
    Says (whole k 0) g (far, acc, false) σ false := by
  refine (re_says k 0 g hg (.shareModP 5 x₀) acc false σ hl false).2 ?_
  refine (congrArg (PMF.map _) (re_lost0 (reOra k 0 g) acc false (true, .shareModP 5 x₀) σ.1.1 σ.1.2.1.2.2.2 hr h5 hf hu)).trans ?_
  rw [PMF.pure_map]
  simp [hU, hM]

theorem re_says1 (g : (z : (whole k 1).Z) → (whole k 1).V z) (hg : ReTame k 1 g) (y : Account G)
    (σ : (whole k 1).σ) (hl : ∀ a ∈ σ.2, ∀ z y, a = ⟨.inr z, y⟩ → ¬ Odd k 1 z y) (hr : σ.1.2.1.2.2.2.reports = [])
    (h5 : σ.1.2.1.2.2.2.stored.length ≤ 5) (hf : ¬ SharesMisfiled σ.1.1 σ.1.2.1.2.2.2) (hu : ¬ RunUnapproved σ.1.1 σ.1.2.1.2.2.2)
    (hU : ¬ ByteMove.Unequal σ.1.2.1.1 σ.1.2.2.1) (hM : ByteMove.Matches σ.1.2.1.1 (σ.1.2.1.2.2.2.stored.map fun y => (y.1, y.2.1)))
    (b : Bool) : Says (whole k 1) g (far, some y, false) σ b ↔ decide (BlameFails 1 y.1 ∧ ∀ a ∈ σ.1.2.1.2.2.2.runs,
      List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ σ.1.2.1.2.2.2.reports) = b := by
  refine (re_says k 1 g hg (.shareModP 5 x₀) (some y) false σ hl b).trans ?_
  rw [show (fixed (reOra k 1 g) (lost 1 ((Sum.inl (Win.shareModP 5 x₀), some y, false), (true, Win.shareModP 5 x₀), σ.1.1)
      σ.1.2.1.2.2.2)) = _ from re_lost1 (reOra k 1 g) y false (true, .shareModP 5 x₀) σ.1.1 σ.1.2.1.2.2.2 hr h5 hf hu,
    PMF.pure_map]
  simp only [hU, hM, not_true_eq_false, or_false, decide_false, Bool.or_false, Bool.false_or]
  exact re_pure_iff _ _
end MoulinMajority.OnBytes.Witness
