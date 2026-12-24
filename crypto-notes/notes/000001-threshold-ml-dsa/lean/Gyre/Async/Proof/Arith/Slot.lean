import Gyre.Async.Proof.Arith.Base
import Gyre.Async.Proof.Arith.SlotArith
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Slot
open Classical Finset
open scoped ENNReal

variable {F B : Type} [Field F] [Fintype F] [Fintype B]

theorem map_uniform_apply {γ δ : Type} [Fintype γ] [Nonempty γ] [DecidableEq δ] (f : γ → δ) (y : δ) :
    (PMF.uniformOfFintype γ).map f y = (#{x | f x = y} : ℕ) / (Fintype.card γ : ℝ≥0∞) := by
  rw [PMF.map_apply, tsum_fintype, card_filter, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = y
  · simp [h]
  · simp [h, Ne.symm h]

theorem card_roots (h2 : ringChar F ≠ 2) {t : F} (ht : ¬ IsSquare t) (c : F) :
    #{a : F | a ^ 2 * c = t} = if IsSquare c then 0 else 2 := by
  split_ifs with hc
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro a - rfl
    exact ht ((IsSquare.sq a).mul hc)
  · have hc0 : c ≠ 0 := by
      rintro rfl
      exact hc IsSquare.zero
    have h := quadraticChar_card_sqrts h2 (t * c⁻¹)
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.2 ht,
      quadraticChar_neg_one_iff_not_isSquare.2 (by rwa [isSquare_inv])] at h
    have e : ({a : F | a ^ 2 * c = t} : Finset F) = {x | x ^ 2 = t * c⁻¹}.toFinset := by
      ext a
      simp [eq_mul_inv_iff_mul_eq₀ hc0]
    rw [e]
    omega

variable {X : B → F} {bits : F → B}

def kept (X : B → F) (x : B × F) : F × B := (x.2 ^ 2 * X x.1, x.1)
def redrawn (X : B → F) (bits : F → B) (y : (B × F) × F) : F × B :=
  (y.1.2 ^ 2 * X y.1.1, if ¬ IsSquare (y.1.2 ^ 2 * X y.1.1) then bits y.2 else y.1.1)

theorem card_redrawn (h2 : ringChar F ≠ 2) (hi : Function.Injective bits)
    (hX : ∀ b, ¬ IsSquare (X b) ↔ ∃ V, bits V = b) (z : F × B) :
    #{y | redrawn X bits y = z} = #{x | kept X x = z} * Fintype.card F := by
  obtain ⟨t, b⟩ := z
  by_cases ht : IsSquare t
  · have e : ({y | redrawn X bits y = (t, b)} : Finset _) = ({x | kept X x = (t, b)} : Finset _) ×ˢ univ := by
      ext y
      simp only [redrawn, kept, mem_filter, mem_univ, true_and, and_true, mem_product, Prod.mk.injEq]
      refine and_congr_right fun h => ?_
      rw [h, if_neg (not_not.2 ht)]
    rw [e, card_product, card_univ]
  · have e : ({y | redrawn X bits y = (t, b)} : Finset _) =
        ({x : B × F | x.2 ^ 2 * X x.1 = t} : Finset _) ×ˢ ({V | bits V = b} : Finset F) := by
      ext y
      simp only [redrawn, mem_filter, mem_univ, true_and, mem_product, Prod.mk.injEq]
      refine and_congr_right fun h => ?_
      rw [h, if_pos ht]
    have e' : ({x | kept X x = (t, b)} : Finset _) = {b} ×ˢ ({a : F | a ^ 2 * X b = t} : Finset F) := by
      ext x
      simp only [kept, mem_filter, mem_univ, true_and, mem_product, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨h, rfl⟩
    have hB : #{β | ¬ IsSquare (X β)} = Fintype.card F := by
      rw [← card_univ, ← card_image_of_injective univ hi]
      congr 1
      ext β
      simp [hX]
    have hall : #{x : B × F | x.2 ^ 2 * X x.1 = t} = 2 * Fintype.card F := by
      rw [card_filter, Fintype.sum_prod_type]
      simp only [← card_filter, card_roots h2 ht]
      rw [← hB, card_filter, mul_sum]
      refine sum_congr rfl fun β _ => ?_
      split_ifs <;> simp_all
    rw [e, e', card_product, card_product, card_singleton, one_mul, card_roots h2 ht, hall]
    split_ifs with hb
    · rw [zero_mul, card_eq_zero.2 (filter_eq_empty_iff.2 fun V _ h => (hX b).2 ⟨V, h⟩ hb), mul_zero]
    · obtain ⟨V, rfl⟩ := (hX b).1 hb
      rw [card_eq_one.2 ⟨V, by ext W; simp [hi.eq_iff]⟩, mul_one]

theorem one_slot [Nonempty B] (h2 : ringChar F ≠ 2) (hi : Function.Injective bits)
    (hX : ∀ b, ¬ IsSquare (X b) ↔ ∃ V, bits V = b) :
    (PMF.uniformOfFintype (B × F)).map (kept X) = (PMF.uniformOfFintype ((B × F) × F)).map (redrawn X bits) := by
  ext z
  rw [map_uniform_apply, map_uniform_apply, card_redrawn h2 hi hX, Fintype.card_prod (B × F) F, Nat.cast_mul,
    Nat.cast_mul, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]

theorem unif_pairs {ι β γ α : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (k : (ι → β × γ) → Coin.P α) :
    Eqv (Coin.unif (ι → β × γ) >>= k) (Coin.unif (ι → β) >>= fun b => Coin.unif (ι → γ) >>= fun c => k fun i => (b i, c i)) :=
  (Eqv.unif_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => β) fun _ => γ).symm k).trans (Eqv.unif_prod _)

theorem all_slots [Nonempty B] [Zero B] (n m : ℕ) (h2 : ringChar F ≠ 2) (hi : Function.Injective bits)
    (hX : ∀ b, ¬ IsSquare (X b) ↔ ∃ V, bits V = b) :
    Eqv (do let β ← Coin.unif (Fin n → B); let a ← Coin.unif (Fin n → F)
            let test := fun s => a s ^ 2 * X (β s)
            pure (test, (passing m fun s => ¬ IsSquare (test s)).map fun slot (c : Fin m) => nth β (slot c)))
        (do let β ← Coin.unif (Fin n → B); let a ← Coin.unif (Fin n → F); let V ← Coin.unif (Fin m → F)
            let test := fun s => a s ^ 2 * X (β s)
            pure (test, (passing m fun s => ¬ IsSquare (test s)).map fun _ (c : Fin m) => bits (V c))) := by
  let K : (Fin n → F × B) → Coin.P ((Fin n → F) × Option (Fin m → B)) := fun w => pure (fun s => (w s).1,
    (passing m fun s => ¬ IsSquare (w s).1).map fun slot (c : Fin m) => nth (fun s => (w s).2) (slot c))
  have h := (Eqv.unif_pi (ι := Fin n) (fun _ => kept X) (fun _ => redrawn X bits)
    fun _ => one_slot h2 hi hX).bind_left K
  rw [bind_map_left, bind_map_left] at h
  refine ((unif_pairs _).symm.trans h).trans (((unif_pairs _).trans (unif_pairs _)).trans ?_)
  refine Eqv.bind_right fun β _ => Eqv.bind_right fun a _ => ?_
  simp only [redrawn]
  cases hp : passing m fun s => ¬ IsSquare (a s ^ 2 * X (β s)) with
  | none =>
    simp only [Option.map_none]
    exact (Eqv.drop _ _).trans (Eqv.drop _ _).symm
  | some slot =>
    obtain ⟨hin, hlt⟩ := passing_spec hp
    let e : Fin m → Fin n := fun c => ⟨slot c, (hin c c.2).1⟩
    have he : Function.Injective e := (show StrictMono e from fun c d h => hlt c d h d.2).injective
    refine Eqv.trans (Eqv.of_eq ?_) (Eqv.unif_comp he _)
    congr 1
    funext V
    simp only [Option.map_some]
    congr 3
    funext c
    rw [nth, dif_pos (hin c c.2).1, if_pos (hin c c.2).2]
    rfl

end Gyre.Async.Arith.Slot

namespace Gyre.Async.Arith

theorem slotDist : SlotDist := by
  have h2 : ringChar Fq ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have h := Slot.all_slots 2830 2816 h2 Slot.bits_injective Slot.not_isSquare_iff
  unfold SlotDist
  exact h

end Gyre.Async.Arith
