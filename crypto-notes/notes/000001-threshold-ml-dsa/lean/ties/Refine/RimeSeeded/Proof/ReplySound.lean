import Refine.RimeSeeded.Statement.Keys
/-! # A reply where returned signatures verify -/
noncomputable section
namespace Rime.Tie.Seeded
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ} {p d R}

theorem Keys.reply_sound (C : Keys O p d R) (S : Sound φ) : ∀ i s a a' b, R.run i s a a' → keygen.KeyGen.reply a b ⦃ r =>
    ((∀ y, ¬ IsReply i a' (bytes b.val) y) → Refuses r .coordinator) ∧ ∀ y, IsReply i a' (bytes b.val) y →
      Matches r (run O () (Estimates.Repair.Plain.step p s i a' y)) (roundBlame O p i a' y) fun
        | .Round next m, (e, some next') => bytes m.val = messageBytes e ∧ R.run i s next next'
        | .Certified m, (e, none) => bytes m.val = messageBytes e
        | _, _ => False ⦄ := fun i s a a' b h => by
  have all (o : Option (Message (G φ κ) × Option (Run (G φ κ)))) : o.filter (fun _ => decide (Signed O p i a')) = o := by
    rw [decide_eq_true (C.signed S i s a a' h)]; cases o <;> rfl
  have := C.reply i s a a' b h
  simp only [all] at this
  exact this
end Rime.Tie.Seeded
