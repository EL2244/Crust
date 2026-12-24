import Graupel.Adaptive.Keys.Proof.Imitated
import Graupel.Resets.Keys.Proof.Staged
import Graupel.Resets.Proof.HopCount
/-! # Graupel under copies, after influenced keys: the calls below the layer imitate -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After (spent_widen)
open Graupel.Falls.Wide (pay_less)
open Graupel.Resets.Wide (Setting Memory Store Rates waiting' imitating_follows first_spent)

theorem imitated : Imitated := fun S E F n N C B q m d s g h h' i => by
  let ρ : Rates := ⟨d, d, 0, 0, 2 * g, 0, g, 0⟩
  refine (costs_run (imitate S F n N C) (w := rate ρ.of g) (fun k y l => match y with
      | .inl t => g * waiting' t.2.2.1.listed t.2.2.2 + k ≤ l | .inr t => g * waiting' t.2.2.1.listed t.2.2.2 + k ≤ l) (b := 0)
    (K := d * q + (32 * d + 3 * g) * m) (N := d * q + (32 * d + 3 * g) * m + (3 * d + 128 * g))
    ?_ ?_ ?_ (fun i => (costs_of_two (h i) (h' i)).weaken ?_ le_rfl) i ?_).mono (by nlinarith)
  · rintro _ _ (_ | _) _ <;> exact pay_less _ _ _
  · rintro ((x | c) | c) k (⟨b, T, μ, t⟩ | ⟨b, P, μ, t⟩) l r
    · refine spent_map (spent_widen (spent_map (P := fun a l => g * waiting' a.2.1.listed a.2.2 + k ≤ l)
        (P' := fun (a : _ × _ × Memory E × Store E) l => g * waiting' a.2.2.1.listed a.2.2.2 + k ≤ l) ?_ fun _ _ u => u)) fun _ _ u => u
      have u := (imitating_follows (d := d) (s := s) (g := g) ⟨⟨F, n, N, T.1⟩, C, T.2⟩).serve (P := ⟨⟨F, n, N, T.1⟩, C, T.2⟩) x μ k t t l r
      cases x
      case ora => exact u.mono fun _ _ e => e.choose_spec.2.2
      all_goals exact pay_less _ _ _ (Nat.le_add_right ..) r
    · exact spent_map (spent_widen (spent_map ((imitating_follows P).serve (P := P) x μ k t t l r)
        (P' := fun (a : _ × Setting E × Memory E × Store E) l => g * waiting' a.2.2.1.listed a.2.2.2 + k ≤ l)
        fun _ _ e => e.choose_spec.2.2)) fun _ _ u => u
    · have r : g * waiting' μ.listed t + (k + g) ≤ l := r
      cases b
      · exact pay_less _ _ _ (Nat.le_add_right ..) r
      · exact ⟨show g ≤ l by omega, fun _ => show g * waiting' μ.listed t + k ≤ l - g by omega⟩
    · exact pay_less _ _ _ (Nat.le_add_right ..) r
    · have r : g * waiting' μ.listed t + (k + g) ≤ l := r
      cases b
      · exact ⟨show g ≤ l by omega, fun _ => show g * waiting' μ.listed t + k ≤ l - g by omega⟩
      · exact pay_less _ _ _ (Nat.le_add_right ..) r
    · exact pay_less _ _ _ (Nat.le_add_right ..) r
  · rintro _ (_ | ⟨_ | _, _⟩) _ _ <;> trivial
  · rintro ((x | _) | _)
    · show ρ.of x ≤ if x.isOra then _ else _
      unfold Rates.of; split_ifs <;> dsimp only [ρ] <;> omega
    all_goals show g ≤ 32 * d + 3 * g; omega
  · exact spent_map (spent_widen (first_spent F n N C i _)) fun _ _ u => u
end Graupel.Resets.After
