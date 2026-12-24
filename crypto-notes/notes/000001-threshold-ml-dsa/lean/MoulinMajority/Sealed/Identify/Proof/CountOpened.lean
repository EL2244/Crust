import MoulinMajority.Sealed.Identify.Complete
import MoulinMajority.Sealed.Identify.Proof.Count
/-! # The calls and steps of the coordinator that gets its salts by calls -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {D : Form G V}

theorem pay_opened {o s a b : ℕ} (dec : Reader G) (B : Cheaters D) (n : ℕ) (w : Threshold.Move (layered D) → ℕ) (hw : ∀ x, w x ≤ if x.isOracle then o else s)
    (act : ∀ x z, Pay w (B.act x z) a fun _ => True) (z) :
    Pay (Sum.elim w fun _ => b) (B.opened dec n z) (rounds n * unit G o s (a + b)) fun _ => True := by
  refine .map _ ((Pay.serve (w := weight o s (a + b)) (P := fun _ => True) (Cost.out (n := rounds n * unit G o s (a + b)) ?_ _)
    (fun x z => ?_) _).mono le_rfl fun _ _ => trivial)
  · refine ((cost_ask _).bind fun y => (cost_lifetime dec _ _ (by split_ifs with e; exacts [by simp at e; omega, le_rfl]) n _).last).up ?_
    have := small_le (G := G) (o := o) (s := s) (a := a + b)
    unfold rounds; nlinarith
  · rcases x with x | x
    · exact .ask (Sum.inl x) _ (hw x) fun _ => trivial
    · refine Pay.bind (m := b) ((act x z).via fun m => .ask (Sum.inl m) id le_rfl fun _ => trivial) fun y _ => ?_
      cases x.2.salt
      exacts [.ret trivial, .ask (Sum.inr _) _ le_rfl fun _ => trivial]
theorem counted_opened_holds : CountedOpened := fun G V D dec B n q m hq hm => by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have := pay_opened (o := 1) (s := 0) (a := q) (b := 0) dec B n (fun x => x.isOracle.toNat) (fun x => by cases x.isOracle <;> simp)
      (fun x y => by simpa using Pay.ofCalls (k := 1) (hq x y) fun _ => by simp) z
    have e : (Sum.elim (fun x : Threshold.Move (layered D) => x.isOracle.toNat) fun _ : Shot G => 0) = fun x => (marked x).toNat := by
      funext x; cases x <;> rfl
    rw [e] at this
    exact Law.calls_mono this.calls (by unfold unit; simp)
  · have := pay_opened (o := 0) (s := 1) (a := m) (b := 1) dec B n (fun x => (!x.isOracle).toNat) (fun x => by cases x.isOracle <;> simp)
      (fun x y => by simpa using Pay.ofCalls (k := 1) (hm x y) fun _ => by simp) z
    have e : (Sum.elim (fun x : Threshold.Move (layered D) => (!x.isOracle).toNat) fun _ : Shot G => 1) = fun x => (!marked x).toNat := by
      funext x; cases x <;> rfl
    rw [e] at this
    exact Law.calls_mono this.calls (by unfold unit; simp)
end MoulinMajority.Sealed.Identify
