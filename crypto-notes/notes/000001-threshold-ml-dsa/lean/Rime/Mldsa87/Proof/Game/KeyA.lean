import Rime.Mldsa87.Proof.Game.KeyBase
import Rime.Mldsa87.Proof.Game.Plan
open Rime.Mldsa87.Live
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Key
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (ite_bind mapM_ite)
variable {ρ : Row} {W : World ρ.n} (g : (z : Ora (signer ρ W)) → z.Ans) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))

theorem test_bind {β : Type} (q : Prop) (f : Unit → Option β) :
    (Live.val g (test q)).bind f = if q then f () else none := by rw [val_test, ite_bind]
theorem all_bind {ι β : Type} (l : List ι) (t : ι → Y (signer ρ W) Unit) (f : Unit → Option β) :
    (Live.val g (all l t)).bind f = if ∀ a ∈ l, Live.val g (t a) = some () then f () else none := by rw [val_all, ite_bind]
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
theorem step_three (run rs V₁ V₂ e₁ rho sid ps mine e l) :
    (Live.val g (round ⟨true, true⟩ p seed i (.three run rs V₁ V₂ e₁ rho sid ps mine) (.three e l))).map up =
    (Live.val g (Run.step p seed i (.three run rs V₁ V₂ e₁ rho sid ps mine) (.three e l))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, val_pure, test_bind, val_mapM', all_bind, val_test_some]
  refine late_test ?_ (fun _ => Iff.rfl) fun x => ?_
  · simp only [forall_and]; tauto
  · simp only [Option.map_bind, comp_def]
    refine bind_eq rfl fun _ => ?_
    split <;> simp only [val_bind, val_pure, val_map, val_H, Option.bind_some, Option.map_some] <;> rfl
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
theorem step_two (run rs V₁ e₁ mine e) (hk : p.keys i = hostKey g seed) (h : Signed g seed i (.two run rs V₁ e₁ mine)) :
    (Live.val g (round ⟨true, true⟩ p seed i (.two run rs V₁ e₁ mine) (.two e))).map up =
    (Live.val g (Run.step p seed i (.two run rs V₁ e₁ mine) (.two e))).map dn := by
  simp only [round, Run.step, val_bind, val_H, Option.bind_some, test_bind, all_bind, val_test_some, if_true,
    forall_const, val_expand]
  refine map_ite .rfl fun e₀ => map_ite (forall_parties i (by rw [e₀, hk]; exact h)) fun _ => map_ite .rfl fun _ => map_ite .rfl fun _ => ?_
  simp only [Option.map_bind, comp_def]
  refine bind_eq rfl fun _ => (bind_late ..).trans ?_
  iterate 3 refine bind_eq rfl fun _ => ?_
  split <;> simp only [val_bind, val_pure, val_H, Option.bind_some, Option.map_some, Option.map_bind, comp_def] <;> rfl
end Rime.Mldsa87.MaskedForm.Model.Key
