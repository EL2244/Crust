import MoulinHelped.Live.Proof.Check
/-! # The premise on the past can be met -/
open Common Moulin.Proof MoulinMajority MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof
/-- For each batch that a party may start, the past in which one rounding party holds the whole nonce is a proper one. -/
def PastMet : Prop := ∀ (G : Setup) (t : Task G), G.Ok → t.Ok → t.receivers = ∅ → (⟨t, 0, 0, 0, 0⟩ : Past G).Ok
theorem past_met : PastMet := fun G t hG ok hn => by
  have facts := task_facts hG ok
  have card := (Find.rounders_facts hG ok hn).2.1
  refine ⟨facts.1, facts.2.1, facts.2.2, card, rfl, rfl, fun β i δ => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · obtain ⟨y, e, n1, n2⟩ := pair_lift t ({()} : Finset Unit) (fun _ => flat (modP (Moulin.Proof.slice β.nonce i))) (fun _ => δ) (Moulin.Proof.slice β.nonce i)
    have zero : rounded t (fun _ => 0) 0 = 0 := by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [rounded, residue, both]
    have more {n : ℕ} {g : ℕ} {x e y : Fin n → ℤ} (h : Correct.Near g (#({()} : Finset Unit) + 1) x e y) : Correct.Near g (#t.rounders + 1) x e y :=
      fun k => (h k).trans (by rw [card, card_singleton]; push_cast; have := Nat.cast_nonneg (α := ℝ) t.f; gcongr; linarith)
    simp only [sum_singleton, sub_self, zero] at e n1 n2
    refine ⟨y, ?_, by simpa using more n1, by simpa using more n2⟩
    rw [e]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [Past.y, modq]
  · simp
  · have : 0 ≤ dev Class.c32.row.d2 := by unfold dev Moulin.Sampler.spread; positivity
    simpa using this
  · simp only [Prod.snd_zero, Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]; positivity
end MoulinHelped.Live
