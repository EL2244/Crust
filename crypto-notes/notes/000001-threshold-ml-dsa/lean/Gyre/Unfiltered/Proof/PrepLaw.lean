import Gyre.Unfiltered.Proof.PrepSlots
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Prepare
open Classical Finset

variable {α : Type} {A : Mat}

attribute [local irreducible] Coin.unif passing tailNoise slots

theorem app_sub (A : Mat) (v w : Vec 5 Fq) : A.app (v - w) = A.app v - A.app w := by
  funext c
  simp only [Mat.app, ringMul, Pi.sub_apply, smul_sub, sum_sub_distrib]

theorem last_eq (hc : Carry) (lam xi : Vec 5 Fq) (lam' R : Vec 6 Fq) (u : Vec 6 (ZMod 16)) :
    last A lam lam' u (fun c => (xi c).val) (fun c => (R c).val) =
      tailNoise (xAt A (lam, lam', xi, u) - R) >>= fun l =>
        pure (l, some (ready A (lam, lam', xi, u) (xAt A (lam, lam', xi, u) - R))) := by
  have ex : 16 • (A.app (yOf xi - lam) + lam' + const 253696) + (fun c => ((u c).val : Fq))
      = xAt A (lam, lam', xi, u) := by
    unfold xAt xOf
    rw [app_sub, sub_add]
  have exi : (fun c => ((xi c).val : Fq)) = xi := funext fun c => ZMod.natCast_zmod_val _
  have eR : (fun c => ((R c).val : Fq)) = R := funext fun c => ZMod.natCast_zmod_val _
  unfold last ready
  dsimp only
  rw [carried_eq hc, exi, eR, ← ex, sub_add_cancel]
  rfl

theorem masks_form (k : Masks → Coin.P α) : Eqv (masks >>= k) (Coin.unif Rest >>= fun ρ => Coin.unif (Vec 5 Fq) >>= fun xi =>
    k (fun c => ((-16 + (ρ.1 c).val : ℤ) : Fq), fun c => ((-64 + (ρ.2.1 c).val : ℤ) : Fq), xi, ρ.2.2)) := by
  refine Eqv.trans ?_ ((Eqv.unif_prod _).trans (Eqv.bind_right fun l _ => Eqv.unif_prod _)).symm
  unfold masks box
  rw [bind_assoc, bind_map_left]
  refine Eqv.bind_right fun l _ => ?_
  rw [bind_assoc, bind_map_left]
  refine Eqv.bind_right fun l' _ => Eqv.trans (Eqv.of_eq ?_) (Eqv.comm _ _ _)
  rw [bind_assoc]
  refine bind_congr fun xi => ?_
  rw [bind_assoc]
  rfl

theorem good_after (hc : Carry) : Good A (Coin.unif Rest >>= fun ρ => Coin.unif (Fin 2816 → Fq) >>= fun V =>
    after A ρ fun c i => Fin.ofNat 2 ((V c).val / 2 ^ i.val)) := by
  refine Good.congr ?_ (Good.congr (masks_form _).symm (Good.masks tailNoise))
  refine Eqv.bind_right fun ρ _ => Eqv.trans (Eqv.bind_right fun V _ => Eqv.of_eq ?_) (cut_values _)
  have hV (c : Fin 2816) : (V c).val < 2 ^ 23 := (ZMod.val_lt _).trans (by norm_num)
  rw [← last_eq hc]
  exact congrArg₂ (last A _ _ _) (funext fun c => numOf_bits (hV _)) (funext fun c => numOf_bits (hV _))

theorem good_slots (hs : SlotLaw) (hc : Carry) : Good A (Coin.unif (Fin 88386 → Fin 2) >>= fun bits =>
    whole Coin.call (slots A (nth fun i => ((bits i).val : Fq)))) := by
  refine Good.congr (cut_bits fun bits τ hf => slots_form hf) (Good.apart ?_ _ _)
  refine Good.congr ((Eqv.unif_prod _).trans (Eqv.comm _ _ _)) ?_
  refine Good.congr (Eqv.bind_right fun ρ _ => Eqv.trans (Eqv.of_eq ?_) (Eqv.bind_left hs (tested A ρ))) ?_
  · rw [bind_assoc]
    refine bind_congr fun β => ?_
    rw [bind_assoc]
    rfl
  simp only [bind_assoc, pure_bind]
  refine Good.congr (Eqv.comm _ _ _) (Good.bind _ fun β => ?_)
  refine Good.congr (Eqv.comm _ _ _) (Good.bind _ fun a => ?_)
  unfold tested
  dsimp only
  simp only [← cons_bind]
  refine Good.cons _ ?_
  cases passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (β s)) with
  | none => exact Good.bind _ fun ρ => Good.bind _ fun V => Good.void _
  | some slot => exact good_after hc

theorem bit_eq {n : ℕ} (a : Fin n → Fq) (j : ℕ) :
    (2 : Fq)⁻¹ • (1 + (root (nth (a * a) j))⁻¹ • nth a j) = bitOf (nth a j) := by
  have e : nth (a * a) j = nth a j * nth a j := by
    unfold nth
    split
    · rfl
    · rw [mul_zero]
  rw [e]
  rfl

def squared (A : Mat) (r : (Fin 88389 → Fq) × Option (Fin 88386 → Fq)) : Coin.P Seen :=
  cons (List.ofFn r.1) (r.2.elim (pure ([], none)) fun bits => whole Coin.call (slots A (nth bits)))

theorem prepare_form (A : Mat) : whole Coin.call (prepare A) = Coin.unif (Fin 88389 → Fq) >>= fun a =>
    squared A (a * a, (passing 88386 fun i => (a * a) i ≠ 0).map
      fun place (i : Fin 88386) => bitOf (nth a (place i))) := by
  rw [prepare_eq, whole_fresh]
  refine bind_congr fun a => ?_
  rw [whole_multiply, sub_zero]
  unfold squared cons
  dsimp only
  congr 1
  cases passing 88386 fun i => (a * a) i ≠ 0 with
  | none => rfl
  | some place =>
    refine congrArg (whole Coin.call) (slots_congr fun i hi => ?_)
    rw [nth_of_lt _ hi, bit_eq]

end Gyre.Unfiltered.Prepare

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Prepare

attribute [local irreducible] Coin.unif passing slots

theorem prepareLaw : BitLaw → SlotLaw → Carry → PrepareLaw := by
  intro hb hs hc A
  show Good A (whole Coin.call (prepare A))
  refine Good.congr (Eqv.trans (Eqv.of_eq ?_) (Eqv.bind_left (hb 88389 88386) (squared A))) ?_
  · rw [prepare_form, bind_assoc]
    exact bind_congr fun a => (pure_bind _ _).symm
  simp only [bind_assoc, pure_bind]
  refine Good.bind _ fun a => ?_
  unfold squared
  dsimp only
  rw [← cons_bind]
  refine Good.cons _ ?_
  cases passing 88386 fun i => (a * a) i ≠ 0 with
  | none => exact Good.bind _ fun β => Good.void _
  | some place => exact good_slots hs hc

end Gyre.Unfiltered
