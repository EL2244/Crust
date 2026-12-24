-- Counterpart under static corruption: `MoulinHelped.Proof.Game.Run.NatCoin`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Base
import MoulinHelped.Adaptive.Counted.Proof.Code.RunNatNum
import MoulinHelped.Proof.Game.Run.NatCoin
open Moulin
namespace MoulinHelped.Adaptive
attribute [local instance] Bad.none
open Finset Shared.Games Moulin.Proof
attribute [local irreducible] Program.Maps
variable {S T : Type} [AddCommGroup S] [Module Fp S] [One S] [AddCommGroup T] [Module Fp T] [One T] (g : S →ₗ[Fp] T)

omit [One S] [One T] in
theorem maps_join (stage : List (ℕ × ℕ)) (m : ℕ → S) (m' : ℕ → T) (h : ∀ i, m' i = g (m i)) :
    (monomials stage m).Maps g (fun a b => ∀ i, b i = g (a i)) (monomials stage m') := by
  unfold monomials
  refine maps_bind g (fun a b hab => ?_) _ _ (maps_times g _ _ _ _ _ (fun _ => h _) (fun _ => h _))
  refine maps_pure g fun x => ?_
  dsimp only
  cases (List.flatMap (fun s => ((List.range 128).filter fun x => 0 < x ∧ x &&& s.1 = x).product
    ((List.range 128).filter fun x => 0 < x ∧ x &&& s.2 = x)) stage).findIdx? (fun s => s.1 ||| s.2 = x) <;> simp [h, hab]

theorem maps_hot (hg : g 1 = 1) (x : Num S) : x.oneHot.Maps g (fun a b => ∀ i, b i = g (a i)) (x.map g).oneHot := by
  unfold Num.oneHot
  refine maps_bind g (fun a b hab => ?_) _ _ (maps_bind g (fun a b hab => maps_join g _ a b hab) _ _
    (maps_join g _ _ _ fun s => ?_))
  · refine maps_pure g fun j => ?_
    simp [map_sum, hab]
  · simp only [Num.map]; split_ifs <;> simp [hg]

theorem maps_less' (hg : g 1 = 1) (x : Num S) (x' : Num T) (hx : x' = x.map g) (k : ℕ) :
    (x.less k).Maps g (fun a b => b = g a) (x'.less k) := hx ▸ maps_less g hg x k

theorem maps_hot' (hg : g 1 = 1) (x : Num S) (x' : Num T) (hx : x' = x.map g) :
    x.oneHot.Maps g (fun a b => ∀ i, b i = g (a i)) x'.oneHot := hx ▸ maps_hot g hg x


theorem maps_coins (hg : g 1 = 1) (K : ℕ) (b : ℕ → ℕ → S) (b' : ℕ → ℕ → T) (hb : ∀ i j, b' i j = g (b i j)) :
    (noiseAndMasks K b).Maps g (fun a c => c = coinMap g a) (noiseAndMasks K b') := by
  obtain rfl : b' = fun i j => g (b i j) := funext fun i => funext (hb i)
  unfold noiseAndMasks
  refine maps_bind g (fun p p' hp => ?_) _ _ (maps_all g (R := fun a c => ∀ j, c j = g (a j)) (by simp) _ _
    (fun i => maps_paired g 320 _ _ fun _ => rfl) K)
  obtain rfl : p' = fun i j => g (p i j) := funext fun i => funext (hp i)
  dsimp only
  refine maps_bind g (fun z z' hz => ?_) _ _ (maps_par g _ _ _ _
    (maps_all g (R := fun a c => c = g a) (by simp) _ _ (fun n => ?_) (15 * K))
    (maps_all g (R := fun a c => ∀ j, c j = g (a j)) (by simp) _ _ (fun k => maps_hot' g hg _ _ rfl) (2 * K)))
  · obtain ⟨lt, hot⟩ := z
    obtain ⟨lt', hot'⟩ := z'
    obtain ⟨h₁, h₂⟩ := hz
    obtain rfl : lt' = fun i => g (lt i) := funext h₁
    obtain rfl : hot' = fun i j => g (hot i j) := funext fun i => funext (h₂ i)
    refine maps_bind g (fun w w' hw => ?_) _ _ (maps_par g _ _ _ _ (maps_good g _ _ _ fun _ => rfl)
      (maps_all g (R := fun a c => ∀ j, c j = g (a j)) (by simp) _ _
        (fun k => maps_masked g true 121 [] _ [] _ rfl fun j => ?_) (2 * K)))
    · obtain ⟨y, tied⟩ := w
      obtain ⟨y', tied'⟩ := w'
      obtain ⟨rfl, h₃⟩ := hw
      obtain rfl : tied' = fun i j => g (tied i j) := funext fun i => funext (h₃ i)
      refine maps_pure g ?_
      funext i
      simp only [coinMap]
      split_ifs <;> simp [Option.map_map, Function.comp_def]
    · cases j <;> simp [map_sum, Num.val, after]
  · by_cases hu : n % 15 < 13
    · simp only [hu, ↓reduceIte]
      exact maps_less' g hg ⟨23, after (46 * min (n % 15) 11) (b (n / 15)), after (23 * min (n % 15) 11) (p (n / 15))⟩
        ⟨23, after (46 * min (n % 15) 11) fun j => g (b (n / 15) j), after (23 * min (n % 15) 11) fun j => g (p (n / 15) j)⟩
        rfl (th (Fin.ofNat 13 (n % 15)))
    · simp only [hu, ↓reduceIte]
      refine maps_less' g hg _ _ ?_ _
      rfl
end MoulinHelped.Adaptive
