import Sylvanite.Proof.Math.Quantum.AimList
import Sylvanite.Spec.Leak.QExtraWork
/-! The hash calls that compute traces are classical, so the lists need room for the superposition queries of the
adversary `A` only. `B` is the adversary that also computes the traces; the reductions run `B`. -/
namespace Sylvanite.Final
open Quantum Seeding Bridge Sylvanite.Cost QPrf Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂] {G G' : Type} {RG : G → Type} {RG' : G' → Type} {α : Type}
  {A : (Qrom M).Adv G RG α} {B : (Qrom M).Adv G' RG' α} {k q V T o e s : ℕ}

/-- The price of a superposition query. -/
def asking : Op (RB Bytes Block) M → ℕ
  | .query _ => 1
  | .act _ => 0

theorem Adds.asks (h : Adds A B k) (hA : Model.Hashes A q) :
    B.Cost (Sum.elim (Sum.elim asking fun _ => 0) fun _ => 0) q :=
  h (Sum.elim asking fun _ => 0) 0 q (fun _ _ => le_rfl) (Comp.Cost.mono_weight (h := hA) (by
    rintro (((_ | _) | _) | _) <;> first | exact le_rfl | exact Nat.zero_le _))

section
variable (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

/-- Forgery with all calls and the search for a password. -/
theorem Thin.Frugal.told {c : U.Body M} (H : U.Frugal c B T o e s) (h : Adds A B k) (hA : Model.Hashes A q)
    (hV : q ≤ V) : U.assumed κ₁ κ₂ V c = U.assumed κ₁ κ₂ q c :=
  Thin.assumed_eq κ₁ κ₂ (fun x => (H.plain asking (fun _ => 0) q ((h.asks hA).mono_weight (by
    rintro ((_ | _) | _) <;> simp)) x).mono_weight (by
    rintro ((((_ | _) | _ | _) | _) | _) <;> first | exact le_rfl | exact Nat.zero_le _)) le_rfl hV

/-- Forgery without direct evaluations or sessions. -/
theorem Thin.Plain.told {r : U.Forger M} (H : U.Plain r B) (h : Adds A B k) (hA : Model.Hashes A q)
    (hV : q ≤ V) : hardSum P (U.play κ₁ κ₂ V r) = hardSum P (U.play κ₁ κ₂ q r) :=
  Thin.assumed_eq κ₁ κ₂ (c := U.body r) (fun x => (H asking (fun _ => 0) q ((h.asks hA).mono_weight (by
    rintro ((_ | _) | _) <;> simp)) x).mono_weight (by
    rintro ((((_ | _) | _ | _) | _) | _) <;> first | exact le_rfl | exact Nat.zero_le _)) le_rfl hV
end

/-- Pseudorandomness and passwords. -/
theorem Thin.FrugalM.told {S : Setting C N} {π J u β} {r : RestS S M β} (H : U.FrugalM S π J u r B T o e)
    (h : Adds A B k) (hA : Model.Hashes A q) (hV : q ≤ V) (κ₁ : ∀ u, (regE S U.E (u + 1) M).D ↪ K₁)
    (κ₂ : ∀ u, domO C N (u + 1) M ↪ K₂) (two m) :
    U.stops S π κ₁ κ₂ J u r V two m = U.stops S π κ₁ κ₂ J u r q two m :=
  have a x : (expG (u := u) S U.E U.read (standIn π) J r two m x).Cost wMulti q :=
    (H.plain (fun _ => 0) (fun _ => 0) 1 q ((h.asks hA).mono_weight (by
      rintro (((_ | _) | _) | _) <;> simp [asking])) two m x).mono_weight (by
      rintro ((_ | _ | _ | _ | _) | _) <;> first | exact le_rfl | exact Nat.zero_le _)
  Thin.stops_eq κ₁ κ₂ (fun x => (a x).mono hV) a

end Sylvanite.Final
