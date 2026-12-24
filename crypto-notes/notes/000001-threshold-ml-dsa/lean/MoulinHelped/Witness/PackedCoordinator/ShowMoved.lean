import MoulinHelped.Proof.Packed.StopDefs
import MoulinHelped.Witness.Packed.View
import MoulinHelped.Witness.PackedCoordinator.ShowPlan
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

section Build
variable (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (δ : Party G → ℕ → Pair) (i : Party G) (Δ : Vals)
def replyM (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (n : ℕ) : Broadcast G :=
  let sums : Vals := ∑ j ∈ t.parties, (saidM t γ o i 11 Δ n j).sum
  let lists : Party G → Vals := fun j => (saidM t γ o i 11 Δ n j).entry j
  let clear : Vals := if n = 11 then (pastM t γ o i 11 Δ).clear t (saidM t γ o i 11 Δ 11) else (r n).word
  { r n with sum := sums, list := lists, word := clear }
def buildM : ℕ → (ℕ → Broadcast G) × (Party G → PartyState G)
  | 0 => (r, Wit.own₀ T δ)
  | n + 1 => let γ := Function.update (buildM n).1 (n + 1) (replyM t r i Δ (buildM n).1 (buildM n).2 (n + 1))
      (γ, Wit.fillOf t γ (buildM n).2 (n + 1))
def γM : ℕ → Broadcast G := (buildM t r T δ i Δ 17).1
def oM : Party G → PartyState G := (buildM t r T δ i Δ 17).2
end Build

def FieldsOk (t : Task G) (r : ℕ → Broadcast G) : Prop := Wit.HubOk r ∧ (#(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates) ∧
  (r 3).rows = fun _ _ => false
def TieMove (t : Task G) (Δ : Vals) : Prop := ∀ j < 2 * attemptGroups t, Δ j = 0

def PassesM : Prop := Each fun G t => ∀ (r : ℕ → Broadcast G) T (δ : Party G → ℕ → Pair) (i : Party G) Δ, FieldsOk t r → TieMove t Δ →
  i ∈ t.parties → ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ))) →
  let γ := γM t r T δ i Δ; let o := oM t r T δ i Δ
  (pastM t γ o i 11 Δ).SquaresOk t (saidM t γ o i 11 Δ 3) ∧
    ((pastM t γ o i 11 Δ).audit t (γ 3) (saidM t γ o i 11 Δ 4)).2 ∧ Goes t γ 16
def FalseM : Prop := Each fun G t => ∀ (r : ℕ → Broadcast G) T (δ : Party G → ℕ → Pair) (i : Party G) (u : Fp), FieldsOk t r → i ∈ t.parties →
  u ≠ 0 → ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ))) →
  ¬ Met t (values t (pointsOf t (Wit.oOf t r T δ))) (checked t (γM t r T δ i (Pi.single (2 * attemptGroups t) (u, 0))))
    (spent t (γM t r T δ i (Pi.single (2 * attemptGroups t) (u, 0))))
def CoinsM : Prop := Each fun G t => ∀ (r : ℕ → Broadcast G) (δ : Party G → ℕ → Pair) (i : Party G) (u : Fp), FieldsOk t r →
  i ∈ t.parties → ∃ T, ¬ Unlucky t (values t (pointsOf t (Wit.oOf t r T δ))) ∧
    ∀ v < 4, ¬ Halt.Bad t (fun b j => points t j (Wit.oOf t r T δ j) b) (γM t r T δ i (Pi.single (2 * attemptGroups t) (u, 0))) v

end MoulinHelped.Packed.CoordinatorWitness.Show
