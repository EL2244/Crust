import Common.Hops.Proof.LastAll
import Common.Hops.Statement.Solver
import Rime.Estimates.Repair.Proof.LongDigest.Sort
import Rime.Estimates.Repair.Proof.LongDigest.SortWit
import Rime.Estimates.Repair.Proof.OverSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Keygen
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves
variable {G : Setting} {T : Signer G} {Γ : Type} [AddCommGroup Γ]
theorem refused_sorted (code : (β : Type) → β → Γ) (side : (z : Moves.Spot G) → Moves.Spot.Ans z → Γ) (j : ℕ) :
    Sorted Call.isOra Still.Call.isOra (fun x => code (Call.Reply (T := T) x)) (fun y => code y.Reply) side
      (fun _ : Unit => refused) j := by
  intro t x hx
  cases x <;> try cases hx
  exact .inl ⟨.ora _, id, rfl, rfl, fun _ => rfl⟩
theorem still_injective {code : (β : Type) → β → Γ} (h : ∀ x : Call T, x.isOra → Injective (code x.Reply)) :
    ∀ x : Still.Call T, x.isOra → Injective (code x.Reply) := by
  intro x hx
  cases x <;> first | exact h (.ora _) rfl | cases hx
end Rime.Estimates.Repair.Keygen

namespace Rime.Estimates.Repair.Keygen.«Sort»
open Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves
variable {G : Setting} {Γ : Type}
theorem coded' (T : Signer G) (ld : Party G) {j : ℕ} (l : width G ≤ j) (Γ : Type) [AddCommGroup Γ] (code : (β : Type) → β → Γ) :
    ((∀ x : Point G, Injective (code x.Ans)) → ∀ z, Injective (code (Aside T z)) → Injective (sideCode code z)) ∧
    Sorted Call.isOra Dealt.Call.isOra (fun x => code x.Reply) (fun y => code y.Reply) (sideCode code) (readsOf (T := T) ld) j := by
  have l1 : 1 ≤ j := le_trans (le_trans one_le_two (le_max_left _ _)) l
  obtain ⟨i, s⟩ := Still.Keygen.Sort.coded' T ld l Γ code
  refine ⟨fun h z one => ?_, fun d x hx => ?_⟩
  · rcases z with z | z
    · exact one
    · exact i h z one
  · exact ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l1 (refused_sorted code (fun z => code (Moves.Spot.Ans z)) j)).2
      _ _ _ _ _ _ _ _ _).2 s ((), d) x hx
theorem coded (T : Signer G) (ld : Party G) {j : ℕ} (l : width G ≤ j) :
    Coded Call.isOra Dealt.Call.isOra (readsOf (T := T) ld) j := fun Γ _ code =>
  ⟨sideCode code, fun h => (coded' T ld l Γ code).1 fun x => h (.ora (.h x)) rfl, (coded' T ld l Γ code).2⟩
end Rime.Estimates.Repair.Keygen.«Sort»

namespace Rime.Estimates.Repair.Keygen.Cd
open Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves
theorem sorts : Sorts := fun G T ld j hj Γ _ code hx => by
  obtain ⟨side', i, s⟩ := Still.Keygen.Cd.sorts G T ld j hj Γ code hx
  refine ⟨codes (fun z => code (Moves.Spot.Ans z)) side', fun h z one => ?_, fun d x hx' => ?_⟩
  · rcases z with z | z
    · exact one
    · exact i (still_injective h) z one
  · exact ((lasts.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_trans one_le_two hj)
      (refused_sorted code (fun z => code (Moves.Spot.Ans z)) j)).2 _ _ _ _ _ _ _ _ _).2 s ((), d) x hx'
theorem flat : Flat := Still.Keygen.Cd.flat
end Rime.Estimates.Repair.Keygen.Cd
