import MoulinUnaided.Proof.Light
import Block.Statement.Counts
import MoulinUnaided.Proof.Pick
/-! # The simulator of the core is cheap -/
noncomputable section
namespace Block
open Common Moulin MoulinUnaided Prog.Calls Classical
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

theorem calls_pickOn {Q : Type} {R : Q → Type} {c : Q → Bool} {ask : (z : IdealSigner.Oracle) → Prog Q R z.Answer} {a : ℕ}
    (h : ∀ z, (ask z).Calls c a) (key : Key) (msg : Bytes) (w : Digits) : (Core.pickOn ask key msg w).Calls c (35 * a) :=
  bind_le (h _) (fun _ => bind (digest (fun _ => h _) _ _) fun _ => calls_pick (fun _ => h _) _ _ _) (by omega)

namespace Core
variable {c : MoulinTracked.Signer.Call → Bool} {a b : ℕ}
theorem calls_check (ok : Prop) : (checkValue ok).Calls c 0 := Prog.Calls.ite (pure _ _) (Prog.Calls.sample _ _)
theorem calls_simulate (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, ¬ y.isOracle → (c y).toNat ≤ b) (Q : Caps) (x : Call)
    (s : Public × Notes) : (simulate Q x s).Calls c (35 * a + 4 * b) := by
  have ora (z) : (viaBox z).Calls c a := (Prog.Calls.call _).mono (ha z)
  have msg (y : MoulinTracked.Signer.Call) (h : ¬ y.isOracle) : (Common.call y : Boxed y.Reply).Calls c b := (Prog.Calls.call _).mono (hb y h)
  obtain ⟨p, n⟩ := s
  cases x <;> simp only [simulate]
  · exact (ora _).map.mono (by omega)
  · refine Prog.Calls.ite (bind_le (msg _ Bool.false_ne_true) (fun _ => bind (msg _ Bool.false_ne_true) fun _ => bind (msg _ Bool.false_ne_true) fun _ => ?_)
      (b := b + (b + b)) (by omega)) (pure _ _)
    split_ifs
    · exact bind_le (msg _ Bool.false_ne_true) (fun _ => sample_bind fun _ => pure _ 0) le_rfl
    · exact sample_bind fun _ => sample_bind fun _ => pure _ _
  · split
    · exact bind_le (calls_check _) (fun _ => Prog.Calls.ite (bind (ora _) fun _ => pure _ 0) (pure _ _)) (by omega)
    · exact pure _ _
  · split
    · exact bind_le (ora _) (fun _ => bind (calls_check _) fun _ => pure _ 0) (by omega)
    · exact pure _ _
  · exact Prog.Calls.ite (bind_le (msg (.draw _) Bool.false_ne_true) (fun _ => pure _ 0) (by omega)) (pure _ _)
  · exact Prog.Calls.ite (bind_le (msg (.block ..) Bool.false_ne_true) (fun _ => sample_bind fun _ => pure _ 0) (by omega)) (pure _ _)
  · split
    · exact bind_le (calls_check _) (fun _ => pure _ 0) (by omega)
    · exact pure _ _
  · split
    · exact Prog.Calls.ite (bind_le (msg (.commit ..) Bool.false_ne_true) (fun _ => pure _ 0) (by omega)) (pure _ _)
    · exact pure _ _
  · split
    · refine bind_le (calls_pickOn ora _ _ _) (fun r => ?_) (b := b) (by omega)
      split
      · exact bind_le (msg (.test ..) Bool.false_ne_true) (fun _ => pure _ 0) le_rfl
      · exact pure _ _
    · exact pure _ _
  · split
    · exact sample_bind fun _ => pure _ _
    · exact pure _ _
  · split
    · have rest (z : Option (Vec 5 Fq)) (f : Vec 5 Fq → Vec 5 Fp) :
          (z.elim (Common.sample (unif _)) fun z => Pure.pure (f z) : Boxed (Vec 5 Fp)).Calls c 0 := by
        cases z; exacts [Prog.Calls.sample _ _, pure _ _]
      split_ifs
      · exact bind_le (msg (.release ..) Bool.false_ne_true).map (fun z => bind (rest z _) fun _ => pure _ 0) (by omega)
      · exact sample_bind fun _ => pure _ _
    · exact pure _ _
omit kit in
theorem cheap : Cheap := fun Q =>
  ⟨fun x h => (by cases x <;> first | exact ⟨.oracle _, id, rfl, fun _ => rfl⟩ | cases h),
    fun x s => calls_simulate (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) Q x s,
    fun x s => calls_simulate (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) Q x s⟩
end Core
end Block
