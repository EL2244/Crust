import GyreHelped.Engine.Proof.Lazy.Forms
import GyreHelped.Engine.Proof.Carry.Step.Frame
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Key.Natural
/-! # Key generation with the high levels set to zero

A helper's plan of key generation reads the levels of the list alone, and hands on its points at every level. With the levels
above `M` set to zero in its result, it is the plan on the dealings with these levels set to zero. A step reads no result but at
the last echo, where it reads no level. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

namespace Key
open GyreHelped.Layer (LockField)
variable {S α β γ : Type} [AddCommGroup S] [Module Fq S]
/-- What a helper holds, with the levels above `m` set to zero. -/
def Held.trim {N ℓ d : ℕ} (m : ℕ) (o : Held S N ℓ d) : Held S N ℓ d :=
  ⟨o.s1, o.sigma, fun l => if l ≤ m then o.levels l else 0, o.rho, o.t⟩
theorem bind_map_id {κ : ℕ} (g : β → γ) (k : α → Plan κ S β) (c : Plan κ S α) :
    (c.bind k).map id g = c.bind fun a => (k a).map id g := by
  rw [plan_map_bind, plan_bind_map_id]
  rfl
theorem levelComb_trim {N M ℓ d m l : ℕ} (F : Forms S N M ℓ d) (hl : l ≤ m) (δ : Ext Fq) :
    (F.trim m).levelComb l δ = F.levelComb l δ := by
  simp only [Forms.levelComb, Forms.trim, if_pos hl]
theorem formPlan_trim {N M ℓ d m : ℕ} (h : ℕ) {levels : List ℕ} (hl : ∀ l ∈ levels, l ≤ m) (F : Forms S N M ℓ d)
    (coins : Fin 16 → S) (g : α → β) (k : Plan 1 S α) :
    (formPlan h levels F coins k).map id g = formPlan h levels (F.trim m) coins (k.map id g) := by
  have e1 (δ : Ext Fq) : (levels.flatMap fun l => (List.ofFn ((F.trim m).levelComb l δ)).map (·, l + h - 1)) =
      levels.flatMap fun l => (List.ofFn (F.levelComb l δ)).map (·, l + h - 1) :=
    List.flatMap_congr fun l h => by rw [levelComb_trim F (hl l h)]
  have e2 (δ : Ext Fq) : (F.trim m).shareComb δ = F.shareComb δ := rfl
  have e3 (ps : List Fq[X]) : (if LaneTest levels ps then k else .stop).map id g =
      if LaneTest levels ps then k.map id g else .stop := by split <;> rfl
  simp only [formPlan, Plan.map, pairsMap_id, e1, e2, e3]
theorem rest_trim {L : LockField} (sl : Slots L) (N M h m : ℕ) {levels : List ℕ} (hl : ∀ l ∈ levels, l ≤ m) (expandA : Rho → Mat)
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Forms S N M L.ℓ sl.d) (τ₂ τ₂' : ℕ → S) (o : Option (Out1 S)) :
    (rest sl N M h levels expandA pub F τ₂ τ₂' o).map id (Held.trim m) = rest sl N M h levels expandA pub (F.trim m) τ₂ τ₂' o := by
  cases o with
  | none => rfl
  | some o =>
    simp only [rest]
    rw [formPlan_trim h hl]
    congr 1
    simp only [Plan.map, pairsMap_id]
    congr 1
    funext pr
    split
    · simp only [Plan.map, pairsMap_id, bind_map_id]
      rfl
    · rfl
theorem plan_trim {L : LockField} (sl : Slots L) (N M h m : ℕ) {levels : List ℕ} (hl : ∀ l ∈ levels, l ≤ m) (expandA : Rho → Mat)
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Forms S N M L.ℓ sl.d) (τ₁ τ₁' τ₂ τ₂' : ℕ → S) :
    (plan sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂').map id (Held.trim m) =
      plan sl N M h levels expandA pub (F.trim m) τ₁ τ₁' τ₂ τ₂' := by
  simp only [plan, Plan.map, bind_map_id, rest_trim sl N M h m hl]
end Key

namespace Lazy
variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {Q : Type} {R : Q → Type} {α β : Type}
/-- What a helper keeps, with the levels above `M` set to zero. -/
abbrev trim {sl : Key.Slots L} (o : KeyOut p L sl) : KeyOut p L sl := o.trim p.M
theorem heldValues_trim {N ℓ d m : ℕ} (o : Key.Held Fq N ℓ d) : heldValues (o.trim m) = heldValues o := rfl

theorem stepPlan_map (g : α → β) (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ) (said : Log p) :
    stepPlan (Q := Q) (R := R) mk j cv sent (c.map id g) mv x said = stepPlan mk j cv sent c mv x said := by
  cases c <;> simp only [Plan.map, Key.showsMap_id, Key.pairsMap_id] <;> cases mv <;> rfl
theorem stepPlan_reads (mk : Marks p κ) (j : Fin p.M) {cv cv' : ℕ → ℕ → Fq}
    {sent sent' : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)} (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ) (said : Log p)
    (hc : ∀ v k, c = .show v k → ∀ i < v.length,
      cv (takesIn x.view - 1) (coversUsed x.view + i) = cv' (takesIn x.view - 1) (coversUsed x.view + i))
    (hs : ∀ a b k, c = .deal a b k → ∀ nm, sent x.dealNamed.length nm ⟨a, b⟩ = sent' x.dealNamed.length nm ⟨a, b⟩) :
    stepPlan (Q := Q) (R := R) mk j cv sent c mv x said = stepPlan mk j cv' sent' c mv x said := by
  cases c with
  | deal a b k =>
    cases mv with
    | deal n nm =>
      simp only [stepPlan]
      rw [hs a b k rfl nm]
    | _ => rfl
  | «show» v k =>
    cases mv with
    | send n =>
      have e : (v.mapIdx fun i y => y.value - cv (takesIn x.view - 1) (coversUsed x.view + i)) =
          v.mapIdx fun i y => y.value - cv' (takesIn x.view - 1) (coversUsed x.view + i) :=
        List.mapIdx_eq_mapIdx_iff.2 fun i hi => by rw [hc v k rfl i hi]
      simp only [stepPlan, e]
    | _ => rfl
  | _ => cases mv <;> rfl

variable {sl : Key.Slots L}
theorem keyPre_map (g : KeyOut p L sl → KeyOut p L sl) (mv : Move p L) (c : Plan 1 Fq (KeyOut p L sl)) (x : Proc p 1) (j : Fin p.M)
    (s : State p L) : keyPre sl mv (c.map id g) x j s = keyPre sl mv c x j s := by
  cases c with
  | echo k => cases k <;> cases mv <;> rfl
  | _ => cases mv <;> rfl
theorem keyLast_trim (ω : Table p L) (mv : Move p L) (c : Plan 1 Fq (KeyOut p L sl)) (x : Proc p 1) :
    keyLast sl ω mv (c.map id trim) x = keyLast sl ω mv c x := by
  cases c with
  | echo k => cases k <;> cases mv <;> rfl
  | _ => cases mv <;> rfl

theorem firstPass_map (g : α → β) (f : List (Input κ) → Plan κ Fq α) (V : List (Input κ)) :
    (firstPass f V).map g = firstPass (fun W => (f W).map id g) V := by
  unfold firstPass
  rw [List.map_findSome?]
  congr 1
  funext W
  simp only [Function.comp]
  cases f W <;> rfl
theorem lastOut_map (g : α → β) (f : List (Input κ) → Plan κ Fq α) (V : List (Input κ)) :
    (lastOut f V).map g = lastOut (fun W => (f W).map id g) V := by
  unfold lastOut
  rw [List.map_findSome?]
  congr 1
  funext W
  simp only [Function.comp]
  cases f W with
  | echo k => cases k <;> rfl
  | _ => rfl
end Lazy
end GyreHelped.Engine
