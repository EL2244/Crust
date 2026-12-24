import Refine.MoulinMajorityFull.Proof.FipsPure
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Fips
open Classical Shared.Games Moulin.Proof Common
variable (X : Tables)

theorem ev_bind {Q : Type} {R : Q → Type} {α β : Type} (ans : (q : Q) → R q) (p : Prog Q R α) (f : α → Prog Q R β) :
    Tables.ev ans (p >>= f) = Tables.ev ans (f (Tables.ev ans p)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih => exact ih _
theorem ev_each {Q : Type} {R : Q → Type} {α : Type} (ans : (q : Q) → R q) (n : ℕ) (f : Fin n → Prog Q R α) :
    Tables.ev ans (each n f) = fun i => Tables.ev ans (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    simp only [each, ev_bind, ih]
    exact funext fun i => by cases i using Fin.cases <;> rfl
theorem ev_digest (pk : PK) (m : Bytes) : Tables.ev X.ora (digest MoulinMajority.hash pk m) = muOf X.H pk m := rfl
theorem fixed_verify (pk : PK) (m : Bytes) (s : Sig) :
    fixed X.ora (verify MoulinMajority.hash pk m s) True = 1 ↔ Accepts X.H pk (muOf X.H pk m) s := by
  rw [show fixed X.ora (verify MoulinMajority.hash pk m s) = .pure (Accepts X.H pk (muOf X.H pk m) s) from rfl, PMF.pure_apply]
  simp [eq_comm]
end Refine.MoulinMajorityFull.Fips
