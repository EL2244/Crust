import Graupel.Proof.TwoUpHeldPlan
import Graupel.Proof.TwoUpSumLaw
open Common.Hop
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Code Table Tries)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (added)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_pure)
open Graupel.Proof.Sign (Top Caps Name)
open Graupel.Proof.Two.Sign (Engine)
open scoped ENNReal
variable {Q σ τ' α Y Y' : Type} {V : Q → Type} {E : Engine} {C : Caps} {S : Setup E} {T : Table E}

variable (R : Rosters S) (H : ℕ) (c : Table E → ℕ → (Party → S.Share) → Code V E Y) (listed : Table E → Rho → Prog Q V Values)
theorem serve_fixed (x) {s : State S Y} (h : s.fixed) : Leaves (fun y => y.2.e = s.e ∧ y.2.fixed) (serve R C H T c listed x s) := by
  rcases x with e | ⟨x, r, off⟩ | ρ
  · show (s.add R e).2.e = _ ∧ _
    rw [State.add, if_neg fun u => u.1 h]; exact ⟨rfl, h⟩
  · exact leaves_map _ fun _ => ⟨rfl, by simp [h]⟩
  · rw [serve]; split_ifs; exacts [leaves_map _ fun _ => ⟨rfl, rfl⟩, ⟨rfl, h⟩]
theorem val_sum (G : (x : Q) → σ → PMF (V x × σ)) (x r off) (s : State S Y) (fin u) :
    Hop.val G fin (serve R C H T c listed (.sum x r off) s) u = Hop.val G (fun y => fin (y.1, { s with t := y.2, fixed := s.fixed || !x.isOra }))
      ((keeping (c (added T s.e)) r off).serve C (R.at r) (added T s.e) x s.t) u := val_map ..
end Graupel.Proof.Two.Up.Held
