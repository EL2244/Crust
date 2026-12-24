import Common.Hops.Statement.LastCall
import Rime.Mldsa87.Masked.Proof.Box.BuiltPass
import Rime.Mldsa87.Masked.Proof.Box.EndSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Common
def Sorts : Prop := ∀ (G : Type) [AddCommGroup G] (code : Bytes → Out → G) (j : ℕ), 1 ≤ j →
  (∀ (ρ : Row) (W : World ρ.n) enc enc' side, (∀ y r, enc (Sums.Call.f y) r = code y r) → (∀ y r, enc' (Call.f y) r = code y r) →
    Sorted Sums.Call.isOra Call.isOra enc enc' side (Many.passing ρ W) j) ∧
  ∀ (t : ℕ) (enc : (x : Call t) → x.Reply → G), (∀ y r, enc (.f y) r = code y r) →
    (∀ enc', Sorted Call.isOra (fun _ => false) enc enc' code (fun d x => lower (reading d x)) j) ∧
    ∀ side, Sorted Call.isOra (fun _ => true) enc code side (fun d x => upper (reading d x)) j
theorem read_cases (g : Option Constants.Table) (c : Cover) (y : Bytes) : (∃ v, read g c y = pure v) ∨ read g c y = call y := by
  unfold read base
  cases c y with
  | some v => exact .inl ⟨v, rfl⟩
  | none =>
    cases g with
    | none => exact .inr rfl
    | some g => by_cases h : y.length = 64
                · exact .inl ⟨_, if_pos h⟩
                · exact .inr (if_neg h)
theorem sorts : Sorts := by
  intro G _ code j hj
  refine ⟨fun ρ W enc enc' side h h' t x hx => ?_, fun t enc h => ⟨fun enc' d x hx => ?_, fun side d x hx => ?_⟩⟩
  · cases x <;> first | exact .inl ⟨.f _, id, rfl, rfl, fun r => (h _ r).trans (h' _ r).symm⟩ | cases hx
  · cases x with
    | f y =>
      refine .inr ?_
      rcases read_cases d.1 d.2 y with ⟨v, e⟩ | e <;> simp only [reading, e]
      · trivial
      · refine ⟨rfl, ?_⟩
        split_ifs with e
        · exact ⟨0, fun r => congrArg Prog.ret ((h y r).trans (zero_add _).symm)⟩
        · exact ⟨by omega, fun _ => trivial⟩
    | _ => cases hx
  · cases x with
    | f y =>
      rcases read_cases d.1 d.2 y with ⟨v, e⟩ | e <;> simp only [reading, e]
      · exact .inr trivial
      · exact .inl ⟨y, id, trivial, rfl, h y⟩
    | _ => cases hx
end Rime.Mldsa87.MaskedForm.Core
