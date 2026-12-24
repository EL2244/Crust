import Ml87.Glaze.Centred.JointTest.Proof.Ends
import Ml87.Glaze.Joined.Proof.Core.Shapes
-- A copy of `Glaze.Joined.Proof.Core.Calls` at the constants of ML-DSA-87.
/-! # The calls of the forger -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest Core Units
open JointTest.Proof (calls_record spends_via)
open Finset hiding image
open scoped ENNReal
variable {T : Test} (N : Counts) (o : T.Open) (k : Public)
/-- The calls that attempts may still cost, where `c` attempts have started and are not closed. -/
def debt (s : T.Desk T.Plan) (c : ℕ) : ℕ := (N.a - s.attempts) * (1024 * (N.L + 1) + 2) + c * (N.L * 1024 + 2)
theorem spends_simulator (x : T.Call) (s) {O} (hs : Pending (·.toShot) s O) (n : ℕ) : Law.Spends (fun _ => true) (T.simulator o N k x s) (debt N s #O + n)
    fun r m => ∃ O', Pending (·.toShot) r.2 O' ∧ 2 * r.1.2.length + debt N r.2 #O' + n ≤ m := by
  rw [simulator]
  obtain _ | ⟨b, A, e⟩ | ⟨b, a, x⟩ := x <;> rw [route]
  · exact ⟨O, hs, by simp⟩
  · split_ifs with c
    swap; · exact ⟨O, hs, by simp⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le c.2
    have e1 : N.a - s.attempts = T.size A + d := by omega
    have e2 : N.a - (s.attempts + T.size A) = d := by omega
    have le := Nat.mul_le_mul_right (N.L * 1024 + 2) (card_start O b (T.size A))
    refine spends_bind (spends_mono (spends_of (calls_planning k A e) (leaves_true _) (debt N s #O + n - T.size A * 1024)) (by rw [debt, e1]; zify; nlinarith [Nat.zero_le n, Nat.sub_add_cancel (show T.size A * 1024 ≤ (T.size A + d) * (1024 * (N.L + 1) + 2) + #O * (N.L * 1024 + 2) + n by nlinarith)])
      fun r m m' l y => ⟨_, hs.start ⟨A, e, r.1, False⟩ r.2, ?_⟩)
    have := y.1
    simp only [debt, e1, e2, List.length_nil] at this ⊢
    have big : T.size A * 1024 ≤ (T.size A + d) * (1024 * (N.L + 1) + 2) + #O * (N.L * 1024 + 2) + n := by nlinarith
    have := Nat.sub_add_cancel big
    nlinarith
  · split
    · exact ⟨O, hs, by simp⟩
    rename_i p z e
    split_ifs with c
    swap; · exact ⟨O, hs, by simp⟩
    have cut := card_act (O := O) (b := b) (n := a) (x := x) fun q => hs b p z a e c.1 (by cases x <;> first | exact c.2.1.2.2 | exact (q rfl).elim)
    have pay : spent N.L x + 2 * closes x = closes x * (N.L * 1024 + 2) := by cases x <;> simp [spent, closes]
    have le := Nat.mul_le_mul_right (N.L * 1024 + 2) cut
    rw [add_mul] at le
    refine spends_bind (spends_mono (spends_of (calls_fake o N.L k p.team x (z a)) (leaves_fake o N.L k p.team x (z a)) (debt N s #O + n - spent N.L x)) (by rw [debt]; omega)
      fun r m m' l y => ⟨_, hs.act e x y.2.2, ?_⟩)
    have := y.1; have := y.2.1
    simp only [debt] at *
    omega
theorem calls_run {α : Type} (A : Prog (Bytes ⊕ T.Call) (Two (fun _ => Out) Call.Reply) α) {q : ℕ} (h : Law.Calls Sum.isLeft A q) (s) {O}
    (hs : Pending (·.toShot) s.1 O) : Law.Calls (fun _ => true) (A.serve (simHost (T.bare o N) k) s) (q + debt N s.1 #O) := by
  induction A generalizing q s O with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb) s hs
  | ask x f ih =>
    have fin {p : P (Two (fun _ => Out) Call.Reply x × (T.bare o N).Sim × List Bytes × Table)} {n}
        (hp : Law.Spends (fun _ => true) p n fun r m => Law.Calls (fun _ => true) ((f r.1).serve (simHost (T.bare o N) k) r.2) m) :
        Law.Calls (fun _ => true) (p.bind fun r => (f r.1).serve (simHost (T.bare o N) k) r.2) n := by
      induction p generalizing n with
      | ret a => exact hp
      | draw l g ih => exact fun b hb => ih b (hp b hb)
      | ask y g ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    refine fin ?_
    rcases x with x | x
    · have l : 1 ≤ q := h.1
      refine spends_bind (spends_mono (spends_of (calls_read s.2.2 x) (leaves_true _) (q - 1 + debt N s.1 #O)) (by omega)
        fun r m m' e y => Law.calls_mono (ih r (h.2 r) s hs) (y.1.trans e))
    · refine spends_bind (spends_via (Q := Unit) (R := fun _ => Unit) (spends_mono (spends_simulator N o k x s.1 hs q) (by omega)
        fun r m m' e ⟨O', y⟩ => spends_bind (spends_mono (spends_of (calls_record k.pk r.1.2 s.2) (leaves_true _) (q + debt N r.2 #O'))
          (by have := y.2; omega) fun t a b e' y' => Law.calls_mono (ih r.1.1 (h.2 _) (r.2, t) y.1) (y'.1.trans e'))))
theorem forgerCalls : ForgerCalls := by
  intro T N A q m h o k
  have := calls_run N o k (A o) (h o).1 ({}, [], fun _ => none) (O := ∅) nofun
  simp only [debt, card_empty, zero_mul, add_zero, Nat.sub_zero] at this
  rw [mul_comm] at this
  unfold forger toNma
  generalize (A o).serve _ _ = p at this ⊢
  generalize q + _ = n at this ⊢
  induction p generalizing n with
  | ret a => trivial
  | draw l g ih => exact fun b hb => ih b _ (this b hb)
  | ask y g ih => exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
end Glaze.Game.Joined.Test
