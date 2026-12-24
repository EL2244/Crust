import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Model.Sessions
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Key
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
variable {ρ : Row} {W : World ρ.n} (i : Party (setting ρ W))

theorem forall_zip {ι α : Type} (l : List ι) (φ : ι → α) (P : ι × α → Prop) :
    (∀ x ∈ l.zip (l.map φ), P x) ↔ ∀ j ∈ l, P (j, φ j) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, ih]
theorem late_test {ι α β γ δ : Type} {l : List ι} {A A' B' : Prop} {a b : ι → Prop} {φ : ι → α} {P : ι × α → Prop}
    {F : List α → Option β} {F' : List α → Option γ} {u : β → δ} {w : γ → δ} {_ : Decidable A} {_ : Decidable A'}
    {_ : Decidable B'} {_ : DecidablePred a} {_ : DecidablePred b}
    {_ : ∀ x : List α, Decidable (∀ y ∈ l.zip x, P y)}
    (hA : A ↔ A' ∧ B') (hb : ∀ j, P (j, φ j) ↔ b j) (hF : ∀ x, (F x).map u = (F' x).map w) :
    (if A then (l.mapM fun j => if a j then if b j then some (φ j) else none else none).bind F else none).map u =
    (if A' then (l.mapM fun j => if a j then some (φ j) else none).bind fun x =>
      if B' then if ∀ y ∈ l.zip x, P y then F' x else none else none else none).map w := by
  simp only [← ite_and]; rw [mapM_ite, mapM_ite, ite_bind, ite_bind]
  simp only [← ite_and, forall_zip, hb, apply_ite (Option.map _), Option.map_none, hF]
  refine if_congr ?_ rfl rfl
  simp only [hA, imp_and, forall_and]; tauto
theorem bind_late {α β γ δ : Type} (a : Option α) (b : Option β) (c : β → Option γ) (f : α → β → γ → Option δ) :
    (a.bind fun x => b.bind fun y => (c y).bind fun z => f x y z) = b.bind fun y => (c y).bind fun z => a.bind fun x => f x y z := by
  cases a <;> cases b <;> simp
theorem forall_parties {P : Party (setting ρ W) → Prop} (h : P i) : (∀ j ∈ parties (setting ρ W), P j) ↔ ∀ j ∈ others i, P j := by
  refine ⟨fun f j hj => f j (List.mem_filter.1 hj).1, fun f j hj => ?_⟩
  by_cases e : j = i
  · exact e ▸ h
  · exact f j (List.mem_filter.2 ⟨hj, by simpa using e⟩)
theorem map_ite {β γ δ : Type} {A A' : Prop} {_ : Decidable A} {_ : Decidable A'} {a : Option β} {a' : Option γ} {u : β → δ}
    {w : γ → δ} (hA : A ↔ A') (h : A → a.map u = a'.map w) :
    (if A then a else none).map u = (if A' then a' else none).map w := by
  by_cases c : A
  · rw [if_pos c, if_pos (hA.1 c), h c]
  · rw [if_neg c, if_neg (mt hA.2 c)]; rfl
end Rime.BoundSessions.Model.Key
