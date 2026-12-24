import MoulinMajority.Witness.Bytes.RunEndLost
import MoulinMajority.Witness.Bytes.RunLayer
open MoulinMajority.ByteBlame
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals
open Common (Layer Game Nothing)
open Common.Hop (raise)
open Moulin.Proof.Box (Ora X)
open Common.Hop (fixed_bind fixed_pure fixed_map)
variable {G : Setup} (k : Kit G)

theorem wn_lost2 (g : Oracles) (y : Account G) (flag : Bool) (u : Bool × Win) (d : Hosts G)
    (s : State G) (hr : s.reports = []) (h5 : s.stored.length ≤ 5) (hf : ¬ SharesMisfiled d s) (hu : ¬ RunUnapproved d s) :
    fixed g (lost 2 ((far, some y, flag), u, d) s) = PMF.pure (decide (BlameFails 2 y.1 ∧ ∀ a ∈ s.runs,
      List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports)) := by
  rw [split, fixed_map, parts_eq g 2 _ s (n := decide (BlameFails 2 y.1 ∧ ∀ a ∈ s.runs,
      List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports)) rfl
    (far_wins g u d s h5) (broken_nil g s hr) (decide_eq_false hf) (decide_eq_false hu), PMF.pure_map]
  simp [List.any]

theorem wn_says2 (g : (z : (whole k 2).Z) → (whole k 2).V z) (hg : ReTame k 2 g) (y : Account G)
    (σ : (whole k 2).σ) (hl : ∀ a ∈ σ.2, ∀ z y, a = ⟨.inr z, y⟩ → ¬ Odd k 2 z y) (hr : σ.1.2.1.2.2.2.reports = [])
    (h5 : σ.1.2.1.2.2.2.stored.length ≤ 5) (hf : ¬ SharesMisfiled σ.1.1 σ.1.2.1.2.2.2) (hu : ¬ RunUnapproved σ.1.1 σ.1.2.1.2.2.2)
    (hU : ¬ ByteMove.Unequal σ.1.2.1.1 σ.1.2.2.1) (hM : ByteMove.Matches σ.1.2.1.1 (σ.1.2.1.2.2.2.stored.map fun y => (y.1, y.2.1)))
    (b : Bool) : Says (whole k 2) g (far, some y, false) σ b ↔ decide (BlameFails 2 y.1 ∧ ∀ a ∈ σ.1.2.1.2.2.2.runs,
      List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ σ.1.2.1.2.2.2.reports) = b := by
  refine (re_says k 2 g hg (.shareModP 5 x₀) (some y) false σ hl b).trans ?_
  rw [show (fixed (reOra k 2 g) (lost 2 ((Sum.inl (Win.shareModP 5 x₀), some y, false), (true, Win.shareModP 5 x₀), σ.1.1)
      σ.1.2.1.2.2.2)) = _ from wn_lost2 (reOra k 2 g) y false (true, .shareModP 5 x₀) σ.1.1 σ.1.2.1.2.2.2 hr h5 hf hu,
    PMF.pure_map]
  simp only [hU, hM, not_true_eq_false, or_false, decide_false, Bool.or_false, Bool.false_or]
  exact re_pure_iff _ _
theorem wn_log {L : ℕ} (g : (z : (whole k L).Z) → (whole k L).V z) (hg : ReTame k L g) (l : Hop.Seen (flagOr k L).V)
    (t : Tabled g [] l) : ∀ a ∈ l, ∀ z y, a = ⟨.inr z, y⟩ → ¬ Odd k L z y := by
  intro a ha z y e
  rcases t a ha with h | h
  · exact absurd h List.not_mem_nil
  · subst e
    have := (Sigma.mk.inj h).2
    rw [eq_of_heq this]
    exact hg z
end MoulinMajority.OnBytes.Witness
