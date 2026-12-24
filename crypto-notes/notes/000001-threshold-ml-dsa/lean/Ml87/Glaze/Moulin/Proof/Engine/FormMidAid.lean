import Ml87.Glaze.Moulin.Proof.Engine.FactsCong
import Ml87.Glaze.Moulin.Proof.Engine.FormLaw
-- A copy of `Moulin.Proof.Engine.FormMidAid`, cut to what is used here, with no constant changed.
open Common.Coin
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β γ ι : Type}
attribute [local irreducible] family elt hidden

theorem lift_bind (p : PartyProg G α) (f : α → PartyProg G β) :
    (OptionT.lift (p >>= f) : Steps G β) = OptionT.lift p >>= fun a => OptionT.lift (f a) := by
  apply OptionT.ext; simp
theorem lift_pure (a : α) : (OptionT.lift (pure a : PartyProg G α) : Steps G α) = pure a := by
  apply OptionT.ext; simp
theorem lift_map_bind (φ : α → β) (p : PartyProg G α) (k : β → Steps G γ) :
    (OptionT.lift (φ <$> p) : Steps G β) >>= k = OptionT.lift p >>= fun a => k (φ a) := by
  rw [map_eq_pure_bind, lift_bind, bind_assoc]
  simp only [lift_pure, pure_bind]
theorem hintOn_bind (x : ι → O) (i : ℕ) (l : Dist) (k : ℕ) (d' : Fin k → ℕ) (f : (ι → O) → Fin k → O)
    (F : (Fin k → O) → Steps G α) : hintOn x i l k d' f >>= F =
      OptionT.lift (family fun r => elt (d' r) (draw l)) >>= fun g => F (f x + g) := lift_map_bind _ _ _
theorem ints_bind (x : ι → O) (i : ℕ) (l : Dist) (k : ℕ) (f : (ι → O) → Fin k → ℤ) (F : (Fin k → ℤ) → Steps G α) :
    Alike (ints (hintOn x) i l k f >>= F) (OptionT.lift (family fun _ : Fin k => draw l) >>= fun g => F (f x + g)) :=
  ((ints_on x i l k f).bind fun _ => .refl _).trans (.of_eq (lift_map_bind _ _ _))
theorem Alike.same_law {q q' : PartyProg G α} (hq : Quiet q) (hq' : Quiet q') (h : lawD true q = lawD true q') (k : α → Steps G β) :
    Alike (OptionT.lift q >>= k) (OptionT.lift q' >>= k) := Alike.law hq hq' id (by rw [PMF.map_id, h]) k
theorem Alike.unif {β : Type} [Fintype β] [Nonempty β] (e : β ≃ β) (k : β → Steps G α) :
    Alike (OptionT.lift (Common.Coin.unif β) >>= fun x => k (e x)) (OptionT.lift (Common.Coin.unif β) >>= k) := by
  refine Alike.law (Quiet.unif _) (Quiet.unif _) e ?_ k
  rw [lawD_unif]
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y) (fun x hx => if_neg fun h => hx (by simp [h]))]
  simp
theorem guard_and {P₀ P P' : Prop} {_ : Decidable P₀} {_ : Decidable P} {_ : Decidable P'} (h₀ : P₀ ↔ P ∧ P')
    (k : Unit → Steps G α) : (guard P₀ : Steps G Unit) >>= k = guard P >>= fun _ => guard P' >>= k := by
  by_cases h : P <;> by_cases h' : P' <;> simp [guard, h₀, h, h']
theorem Alike.laws {q : PartyProg G α} {q' : PartyProg G β} (hq : Quiet q) (hq' : Quiet q') (φ : α → γ) (ψ : β → γ)
    (h : (lawD true q).map φ = (lawD true q').map ψ) (k : γ → Steps G ι) :
    Alike (OptionT.lift q >>= fun x => k (φ x)) (OptionT.lift q' >>= fun y => k (ψ y)) := by
  rw [← lift_map_bind φ q, ← lift_map_bind ψ q']
  exact Alike.same_law (hq.map _) (hq'.map _) (by rw [lawD_map, lawD_map, h]) k
theorem cut_congr (k : ℕ) {x y : O} (h : Cong QK x y) : cut k x = cut k y := by
  unfold cut onCo
  congr 1; funext i
  beta_reduce
  rw [show co x i % QK = co y i % QK from (cong_iff _ _ _).1 h i]
theorem products_congr (D : Scene G) (j : Party G) {y y' : Fin 192 → O} (h : D.third j y = D.third j y')
    (pr : Fin 3 → Fin 256 → ℤ) : D.products j y pr = D.products j y' pr := by
  unfold Scene.products; rw [h]
end Moulin.Engine.Hiding
