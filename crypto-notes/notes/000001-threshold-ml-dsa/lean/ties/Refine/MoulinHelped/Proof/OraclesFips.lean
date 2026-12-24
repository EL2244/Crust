import Common.Hops.Proof.ExpandA.Fill
import Refine.MoulinCore.Proof.Fips.Wide
import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Core.Statement.Readings.Signing
import Refine.MoulinHelped.Statement.Tables
open Common Common.ExpandA Refine.Moulin Refine.Moulin.Fips MoulinHelped
/-! # H and ExpandA at the tables of the game -/
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Classical Shared.Games Shared.Games.Rust Moulin.Proof Common
open Common.ExpandA (rej taken)

namespace Tables
/-- The value of a program whose calls have these answers. -/
def ev {Q : Type} {R : Q → Type} {α : Type} (answer : (q : Q) → R q) : Prog Q R α → α
  | .ret a => a
  | .draw p k => ev answer (k p.support_nonempty.some)
  | .ask q k => ev answer (k (answer q))
theorem spotBytes_injective : Function.Injective spotBytes := by
  rintro ⟨a, r, s⟩ ⟨a', r', s'⟩ h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  simp only [List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat] at h2
  have := r.isLt; have := s.isLt; have := r'.isLt; have := s'.isLt
  exact Prod.ext (List.ofFn_injective h1) (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
variable (T : Tables) (p : Spot)
theorem shake128_spot (i : Fin 1344) : T.shake128 (spotBytes p) i = T.spotStream p i := by
  have h : (∃ p', spotBytes p = spotBytes p') ∧ i.val < 1344 := ⟨⟨p, rfl⟩, i.isLt⟩
  rw [shake128, dif_pos h, ← spotBytes_injective h.1.choose_spec]
theorem spot_full : 256 ≤ (taken (T.spotStream p)).length := by
  rw [spotStream, taken_fill]; exact (T.ux p).2
theorem rej_spot : rej (T.spotStream p) = Ntt.ntt (T.ora (.a p.1) p.2.1 p.2.2) := by
  rw [spotStream, rej_fill, Fips.wide_ntt]
/-- At the tables, SHAKE128 gives the game's matrix at each seed. -/
theorem expands (rho : Fin 32 → Fin 256) : Fips.Expands T.core rho (T.ora (.a rho)) := fun r s =>
  ⟨T.spotStream (rho, r, s), T.shake128_spot (rho, r, s), T.spot_full (rho, r, s), T.rej_spot (rho, r, s)⟩
/-- At the tables, the first 256 bytes of SHAKE256 are the game's H. -/
theorem core_H (y : Bytes) : T.core.H y = T.ora (.h y) := funext fun i => dif_pos i.isLt
theorem core_H_fun : T.core.H = fun y => T.ora (.h y) := funext T.core_H
end Tables

namespace Fips
variable (T : Tables)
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
/-- The game's message representative, at the tables. -/
theorem ev_digest (pk : PK) (m : Bytes) : Tables.ev T.ora (digest MoulinHelped.hash pk m) = muOf T.core.H pk m := by
  rw [T.core_H_fun]; rfl
/-- The game's verifier, at the tables. -/
theorem ev_verify (pk : PK) (m : Bytes) (s : Sig) :
    Tables.ev T.ora (verify MoulinHelped.hash pk m s) = Fips.Accepts T.core.H pk (muOf T.core.H pk m) s := by
  rw [T.core_H_fun]; rfl
theorem fixed_verify (pk : PK) (m : Bytes) (s : Sig) :
    Common.fixed T.ora (verify MoulinHelped.hash pk m s) True = 1 ↔ Fips.Accepts T.core.H pk (muOf T.core.H pk m) s := by
  rw [T.core_H_fun, show Common.fixed T.ora (verify MoulinHelped.hash pk m s) =
    .pure (Fips.Accepts (fun y => T.ora (.h y)) pk (muOf (fun y => T.ora (.h y)) pk m) s) from rfl, PMF.pure_apply]
  simp [eq_comm]
end Fips

/-- The game's choice of the offset and the challenge, at the tables. -/
theorem Steer.ev_steer (T : Tables) (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    Tables.ev T.ora (pickOffset r MoulinHelped.hash A mu wt) = Steer.steerOf r T.core.H A mu wt := by
  simp only [pickOffset, Fips.ev_bind, Fips.ev_each, T.core_H_fun]
  rfl
end Refine.Helped
