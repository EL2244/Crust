-- Counterpart under static corruption: `MoulinHelped.Proof.Game.Run.NatBatch`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Base
import MoulinHelped.Adaptive.Counted.Proof.Code.RunNatCoin
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchSem
import MoulinHelped.Proof.Game.Run.NatBatch
open Moulin
namespace MoulinHelped.Adaptive
attribute [local instance] Bad.none
open Finset Shared.Games Moulin.Proof
attribute [local irreducible] Program.Maps
variable {S T : Type} [AddCommGroup S] [Module Fp S] [One S] [AddCommGroup T] [Module Fp T] [One T] (g : S →ₗ[Fp] T)

theorem map_bit (hg : g 1 = 1) (x : S) : g (bit x) = bit (g x) := by simp [bit, hg]

omit [One S] [One T] in
theorem map_slot (x : ℕ → S) (b k : ℕ) : g (slot x b k) = slot (fun i => g (x i)) b k := by
  simp [slot, ntt, map_sum]

omit [One S] [One T] in
theorem map_below (n : ℕ) (x : ℕ → S) (i : ℕ) : g (below n x i) = below n (fun j => g (x j)) i := by
  unfold below; split_ifs <;> simp

theorem maps_block (hg : g 1 = 1) (e cx : ℕ → S) :
    (nonceBlock e cx).Maps g (fun a b => b = a) (nonceBlock (fun i => g (e i)) fun i => g (cx i)) := by
  unfold nonceBlock
  refine maps_bind g (fun a b hab => ?_) _ _ (maps_times g _ _ _ _ _ (fun j => ?_) (fun j => ?_))
  · obtain rfl : b = fun i => g (a i) := funext hab
    refine maps_tell g _ _ _ _ _ ?_ (fun i => by simp)
    simp [Function.comp_def, map_sum, after]
    rfl
  · simp [map_sum]
  · simp [map_sum, map_bit g hg]

theorem maps_batching (hg : g 1 = 1) (r : Row) (kept e : ℕ → S) (K : ℕ) (live : ℕ → ℕ) :
    (batchProgram r kept e K live).Maps g (fun o o' => Outputs.map g o = o')
      (batchProgram r (fun i => g (kept i)) (fun i => g (e i)) K live) := by
  unfold batchProgram
  refine maps_bind g (fun z z' hz => ?_) _ _ (maps_par g (R₁ := fun a b => b.1 = a.1 ∧ b.2.1 = (fun i j => g (a.2.1 i j)) ∧
      b.2.2 = fun i j => g (a.2.2 i j)) _ _ _ _ ?_
    (maps_coins g hg K _ _ fun i j => (map_bit g hg _).symm))
  · obtain ⟨⟨shown, nx, u⟩, coin⟩ := z
    obtain ⟨⟨shown', nx', u'⟩, coin'⟩ := z'
    dsimp only at hz
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hz
    subst h₁ h₂ h₃ h₄
    dsimp only
    refine maps_pure g ?_
    simp only [Outputs.map, coinMap, Option.map_map, Function.comp_def]
    congr 1
    funext x k
    cases x
    case keyMask => rw [map_below]; rfl
    case nonce i => cases hc : coin i <;> simp [hc]
    case cross i => cases hc : coin i <;> simp [hc]
    case noise i => cases hc : coin i <;> simp [hc]
    case macKeys => rw [map_below]; rfl
    all_goals simp
  · refine maps_bind g (fun y y' hy => ?_) _ _ (maps_all g (R := fun a b => b = a) rfl _ _
      (fun b => maps_block g hg _ _) (K / 4))
    obtain rfl : y' = y := funext fun i => (hy i)
    refine maps_bind g (fun u u' hu => ?_) _ _ (maps_all g (R := fun a c => ∀ j, c j = g (a j)) (by simp) _ _
      (fun i => maps_masked g true 256 _ 0 _ 0 ?_ (fun _ => by simp)) K)
    · refine maps_pure g ?_
      exact ⟨rfl, funext fun i => funext fun j => by simp [map_below, hg, after], funext fun i => funext (hu i)⟩
    · simp [Function.comp_def, map_slot, map_below, after, hg]
      intro a _
      rfl

end MoulinHelped.Adaptive
