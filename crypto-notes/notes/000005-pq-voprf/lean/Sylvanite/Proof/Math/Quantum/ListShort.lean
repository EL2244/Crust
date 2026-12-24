import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.ThinRed
import Sylvanite.Proof.Math.Quantum.ExpDen
/-! The reductions make the adversary's superposition queries only, so lists for those suffice. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Seeding Bridge Sylvanite.Cost QPrf Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {G : Type} {RG : G → Type} {α β : Type}
  {A : (Qrom M).Adv G RG β} {q h V o e s : ℕ}

theorem Thin.playWith_congr {r r' : Run C N} (H : ∀ k L F, (r k L).eval F = (r' k L).eval F) :
    hardSum P (U.playWith r) = hardSum P (U.playWith r') := hardSum_congr fun k₁ A mat F => by
  simp only [Thin.playWith, eval_bind, eval_coin]
  congr 1
  funext ⟨o, t⟩
  cases o
  · rfl
  · have e : ∀ c : (C.suite N).Sym Bool, (c.subst fun x => (Comp.ask (x.2 + x.1 ⬝ᵥ k₁) :
        Comp P.F (fun _ => P.F) P.F)).eval F = c.eval fun x => F (x.2 + x.1 ⬝ᵥ k₁) := fun c =>
      eval_subst_of _ _ _ (fun _ => rfl) c
    exact (e _).trans ((H ..).trans (e _).symm)

theorem hashes_owns (hA : Model.Hashes A q) (p : Op (RB Bytes Block) M → ℕ)
    (hp : ∀ o, p o ≤ (Qrom M).cost o) : A.Cost (fun
      | .inl (.inl o) => p o | .inl (.inr b) => if Used b then 0 else 1 | _ => 0) q :=
  Comp.Cost.mono_weight (h := hA) (by
    rintro ((o | b) | _)
    exacts [hp o, by show (if _ then 0 else 1) ≤ 1; split_ifs <;> simp, le_rfl])

variable (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

theorem Thin.assumed_eq {c : U.Body M} (hc : ∀ k, (c k).Cost wQuery q) (h₁ : q ≤ h) (h₂ : q ≤ V) :
    U.assumed κ₁ κ₂ V c = U.assumed κ₁ κ₂ h c := Thin.playWith_congr fun k L F =>
  (Carve.eval_algo _ _ κ₁ κ₂ ((hc k).mono h₂) L F).trans
    (Carve.eval_algo _ _ κ₁ κ₂ ((hc k).mono h₁) L F).symm

theorem Thin.Frugal.queries {c : U.Body M} (H : U.Frugal c A V o e s) (hA : Model.Hashes A q) (k) :
    (c k).Cost wQuery q :=
  (H.plain (Qrom M).cost (fun _ => 1) q (hashes_owns hA _ fun _ => le_rfl) k).mono_weight (by
    rintro ((((_ | _) | _ | _) | _) | _) <;> first | exact le_rfl | exact Nat.zero_le _)

theorem Thin.Frugal.short {c : U.Body M} (H : U.Frugal c A V o e s) (hA : Model.Hashes A q)
    (h₁ : q ≤ h) (h₂ : q ≤ V) : U.assumed κ₁ κ₂ V c = U.assumed κ₁ κ₂ h c :=
  Thin.assumed_eq κ₁ κ₂ (H.queries hA) h₁ h₂

/-- The same for the reductions of `Thin.Unforgeable`. -/
theorem Thin.Plain.short {B : U.Forger M} (H : U.Plain B A) (hA : Model.Hashes A q) (h₂ : q ≤ V) :
    (∀ k, (U.body B k).Cost wQuery q) ∧
      hardSum P (U.play κ₁ κ₂ V B) = hardSum P (U.play κ₁ κ₂ q B) :=
  have hc : ∀ k, (U.body B k).Cost wQuery q := fun k =>
    (H (Qrom M).cost (fun _ => 1) q (hashes_owns hA _ fun _ => le_rfl) k).mono_weight (by
      rintro ((((_ | _) | _ | _) | _) | _) <;> first | exact le_rfl | exact Nat.zero_le _)
  ⟨hc, Thin.assumed_eq κ₁ κ₂ (c := U.body B) hc le_rfl h₂⟩

end Sylvanite.Final
