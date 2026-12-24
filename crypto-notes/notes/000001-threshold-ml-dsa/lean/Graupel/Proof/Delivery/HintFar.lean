import Graupel.Proof.Delivery.HintMorePlan
import Graupel.Proof.Delivery.HintPairs
open Common.Negacyclic
/-! # Graupel: two offsets that are not near fix the parity of only eight places in each polynomial

If 16 does not divide j, then X ^ (8 m) - 1 is a multiple of X ^ j - 1 for each m. So the differences of two rotations take
any values at the places 8 to 255 of each polynomial, and any even change at the places 0 to 7. -/
noncomputable section
namespace Graupel.Luck.Hint.Far
open Classical Finset Function Common Graupel.Luck.Hint.Pairs Graupel.Luck.Hint.More
open scoped BigOperators

/-- The places from 8 on and the places below 8 of the six polynomials. -/
def far (n : Fin 1488) : Place := ⟨256 * (n.val / 248) + 8 + n.val % 248, by omega⟩
def low (n : Fin 48) : Place := ⟨256 * (n.val / 8) + n.val % 8, by omega⟩
def places : Fin 1488 ⊕ Fin 48 ≃ Place where
  toFun := Sum.elim far low
  invFun i := if h : i.val % 256 < 8 then .inr ⟨8 * (i.val / 256) + i.val % 256, by omega⟩
    else .inl ⟨248 * (i.val / 256) + (i.val % 256 - 8), by omega⟩
  left_inv := by
    rintro (n | n)
    · have := n.isLt
      refine (dif_neg (by simp only [Sum.elim_inl, far]; omega)).trans (congrArg _ (Fin.ext ?_))
      simp only [Sum.elim_inl, far]; omega
    · have := n.isLt
      refine (dif_pos (by simp only [Sum.elim_inr, low]; omega)).trans (congrArg _ (Fin.ext ?_))
      simp only [Sum.elim_inr, low]; omega
  right_inv i := by
    have := i.isLt
    dsimp only
    split_ifs <;> refine Fin.ext ?_ <;> simp only [Sum.elim_inl, Sum.elim_inr, far, low] <;> omega
theorem sum_places (f : Place → ℕ) : ∑ i, f i = ∑ n, f (far n) + ∑ n, f (low n) := by
  rw [← places.sum_comp, Fintype.sum_sum_type]; rfl

section Rot
variable {S : Type} [CommRing S] {g g' : ZMod 512}
theorem reaches (t : ℕ) (v : Vec 6 S) : ∃ u, rot g' u - rot g u = rot (t * (g' - g)) v - v := by
  refine ⟨rot (-g) (∑ r ∈ range t, rot (r * (g' - g)) v), ?_⟩
  rw [rot_rot_neg, Hint.Pairs.rot_rot, ← sub_eq_add_neg]
  have e : rot (g' - g) (∑ r ∈ range t, rot (r * (g' - g)) v) = ∑ r ∈ range t, rot ((r + 1 : ℕ) * (g' - g)) v :=
    (map_sum (turn (S := S) (n := 6) (g' - g)) _ _).trans (sum_congr rfl fun r _ => (Hint.Pairs.rot_rot ..).trans (by congr 1; push_cast; ring))
  rw [e, ← sum_sub_distrib, sum_range_sub fun r : ℕ => rot ((r : ZMod 512) * (g' - g)) v, Nat.cast_zero, zero_mul, Hint.Pairs.rot_zero]
theorem reaches_one (h : g.val % 16 ≠ g'.val % 16) (n : Fin 1488) (s : S) :
    ∃ u : Vec 6 S, ∀ n', rot g' u (far n') - rot g u (far n') = if n' = n then s else 0 := by
  have all : ∀ j : ZMod 512, j.val % 16 ≠ 0 → ∃ t : Fin 512, (t.val : ZMod 512) * j = 8 := by decide +kernel
  obtain ⟨t, ht⟩ := all (g' - g) (by
    have := ZMod.val_add g (g' - g)
    rw [add_sub_cancel] at this
    omega)
  have hn := n.isLt
  let m := (8 + n.val % 248) / 8
  let p : Place := ⟨256 * (n.val / 248) + n.val % 8, by omega⟩
  obtain ⟨u, hu⟩ := reaches (g := g) (g' := g') (m * t.val) (Pi.single p s)
  have e : ((m * t.val : ℕ) : ZMod 512) * (g' - g) = ((8 * m : ℕ) : ZMod 512) := by
    push_cast; rw [mul_assoc, ht]; ring
  have val : ((8 * m : ℕ) : ZMod 512).val = 8 * m := ZMod.val_cast_of_lt (by omega)
  refine ⟨u, fun n' => (congrFun hu (far n')).trans ?_⟩
  have hn' := n'.isLt
  have off : far n' ≠ p := fun c => by simp only [far, p, Fin.ext_iff] at c; omega
  have place : (shiftE ((8 * m : ℕ) : ZMod 512) 6 (far n')).val =
      (256 - 8 * m % 256 + (far n').val % 256) % 256 + 256 * ((far n').val / 256) := by
    rw [shiftE_apply, finProdFinEquiv_apply_val, Fin.sub_def]
    simp only [val, Fin.coe_modNat, Fin.coe_divNat]
  rw [e, Pi.sub_apply, Pi.single_eq_of_ne off, sub_zero, rot_apply]
  by_cases c : n' = n
  · subst c
    have at' : shiftE ((8 * m : ℕ) : ZMod 512) 6 (far n') = p := Fin.ext (by rw [place]; simp only [far, p, m]; omega)
    have sign : Negacyclic.flip ((8 * m : ℕ) : ZMod 512) 6 (far n') = false := by
      simp only [Negacyclic.flip, val, Fin.le_def, Fin.sub_def, Fin.coe_modNat, far, m]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    rw [sign, at', if_pos rfl, Pi.single_eq_same]; rfl
  · have ne : shiftE ((8 * m : ℕ) : ZMod 512) 6 (far n') ≠ p := fun d => c (Fin.ext (by
      have := congrArg Fin.val d
      rw [place] at this; simp only [far, p, m] at this; omega))
    rw [Pi.single_eq_of_ne ne, neg_zero, ite_self, if_neg c]
theorem reaches_far (h : g.val % 16 ≠ g'.val % 16) :
    ∃ (c : (Fin 1488 → S) → Fin 48 → S) (w : (Fin 1488 → S) × (Fin 48 → S) → Vec 6 S), ∀ z,
      (∀ n, rot g' (w z) (far n) - rot g (w z) (far n) = z.1 n) ∧
      ∀ n, rot g' (w z) (low n) - rot g (w z) (low n) = c z.1 n + (z.2 n + z.2 n) := by
  choose U hU using fun n (s : S) => reaches_one h n s
  choose W hW using fun z : Vec 6 S => reaches_double (g := g) (g' := g') (fun e => h (e ▸ rfl)) z
  let spread (z : Fin 48 → S) : Vec 6 S := fun i => (places.symm i).elim (fun _ => 0) z
  have add (a : ZMod 512) (u v : Vec 6 S) : rot a (u + v) = rot a u + rot a v := map_add (turn a) u v
  have sum (a : ZMod 512) (z : Fin 1488 → S) : rot a (∑ n, U n (z n)) = ∑ n, rot a (U n (z n)) := map_sum (turn a) _ _
  refine ⟨fun z n => rot g' (∑ n, U n (z n)) (low n) - rot g (∑ n, U n (z n)) (low n),
    fun z => ∑ n, U n (z.1 n) + W (spread z.2), fun z => ⟨fun n => ?_, fun n => ?_⟩⟩
  · have e := congrFun (hW (spread z.2)) (far n)
    have zero : spread z.2 (far n) = 0 := congrArg (Sum.elim _ z.2) (places.symm_apply_apply (.inl n))
    have one : rot g' (∑ n, U n (z.1 n)) (far n) - rot g (∑ n, U n (z.1 n)) (far n) = z.1 n := by
      rw [sum, sum, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib, sum_congr rfl fun k _ => hU k (z.1 k) n, sum_ite_eq, if_pos (mem_univ _)]
    simp only [add, Pi.add_apply, Pi.sub_apply, zero] at e ⊢
    linear_combination e + one
  · have e := congrFun (hW (spread z.2)) (low n)
    have same : spread z.2 (low n) = z.2 n := congrArg (Sum.elim _ z.2) (places.symm_apply_apply (.inr n))
    simp only [add, Pi.add_apply, Pi.sub_apply, same] at e ⊢
    linear_combination e
end Rot

theorem mixed_le (o : Fin 1488 → ZMod 1024) (o' : (Fin 1488 → ZMod 1024) → Fin 48 → ZMod 1024) (x : ℕ) :
    𝔼 z : (Fin 1488 → ZMod 1024) × (Fin 48 → ZMod 1024),
      ind (∑ n, down (spot (o n + z.1 n)) + ∑ n, down (spot (o' z.1 n + (z.2 n + z.2 n))) ≤ x) ≤ cdfMix x := by
  rw [cdfMix, mean_prod, mean_prod]
  refine le_of_le_of_eq (expect_le_expect fun z _ => ?_) (Fintype.expect_equiv
    (Equiv.piCongrRight fun n => (Equiv.addLeft (o n)).trans spot)
    (fun z => 𝔼 d : Fin 48 → Fin 512, ind (∑ n, down (spot (o n + z n)) + ∑ n, par (d n) ≤ x)) _ fun z => by
      simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.trans_apply, Equiv.coe_addLeft])
  refine (expect_le_expect fun y _ => Hint.Pairs.ind_mono fun h => (add_le_add le_rfl (sum_le_sum fun n _ => par_rank _)).trans h).trans ?_
  refine (Hint.Pairs.mean_le (fun n y => rank (spot (o' z n + (y + y)))) (F := fun d => ind (∑ n, down (spot (o n + z n)) + ∑ n, par (d n) ≤ x))
    (fun _ => ind_nonneg _) fun n j => card_rank (o' z n) j).trans_eq ?_
  rw [ZMod.card, Fintype.card_fin 512, show (2 * (512 : ℕ) / (1024 : ℕ) : ℝ) = 1 by norm_num, one_pow, one_mul]
theorem apart_far {g g' : ZMod 512} (h : g.val % 16 ≠ g'.val % 16) (o : Place → ZMod 1024) (x : ℕ) :
    𝔼 u : Vec 6 (ZMod 1024), ind (∑ i, down (spot (o i + (rot g' u i - rot g u i))) ≤ x) ≤ cdfMix x := by
  obtain ⟨c, w, hw⟩ := reaches_far (S := ZMod 1024) h
  let F (u : Vec 6 (ZMod 1024)) : ℝ := ind (∑ i, down (spot (o i + (rot g' u i - rot g u i))) ≤ x)
  have shift (z) : 𝔼 u, F u = 𝔼 u, F (u + w z) := (Fintype.expect_equiv (Equiv.addRight (w z)) _ _ fun _ => rfl).symm
  calc 𝔼 u, F u = 𝔼 z, 𝔼 u, F (u + w z) := by simp only [← shift, Fintype.expect_const]
    _ = 𝔼 u, 𝔼 z, F (u + w z) := expect_comm ..
    _ ≤ _ := expect_le univ_nonempty fun u _ => ?_
  refine le_of_eq_of_le (expect_congr rfl fun z _ => ?_) (mixed_le (fun n => o (far n) + (rot g' u (far n) - rot g u (far n)))
    (fun z n => o (low n) + (rot g' u (low n) - rot g u (low n)) + c z n) x)
  have e (i) : rot g' (u + w z) i - rot g (u + w z) i = rot g' u i - rot g u i + (rot g' (w z) i - rot g (w z) i) := by
    rw [show rot g' (u + w z) = _ from map_add (turn g') u (w z), show rot g (u + w z) = _ from map_add (turn g) u (w z)]
    show rot g' u i + rot g' (w z) i - (rot g u i + rot g (w z) i) = _
    ring
  simp only [F, e]
  rw [sum_places]
  simp only [(hw z).1, (hw z).2, add_assoc]
theorem core {g g' : ZMod 512} (h : g.val % 16 ≠ g'.val % 16) (o o' : Place → ZMod 1024) (T : ℕ) :
    𝔼 a : Point, 𝔼 v : Point, ind (∑ i, up (spot (near (v i) + (near (rot g a i) + o i))) ≤ T ∧
      ∑ i, down (spot (near (v i) + (near (rot g' a i) + o' i))) ≤ ∑ i, up (spot (near (v i) + (near (rot g a i) + o i)))) ≤
      1.456 * bothMix T := by
  let G (u : Vec 6 (ZMod 1024)) (d : Place → Fin 1024) : ℝ := ind (∑ i, up (d i) ≤ T) *
    ind (∑ i, down (spot (spot.symm (d i) + (o' i - o i) + (rot g' u i - rot g u i))) ≤ ∑ i, up (d i))
  have hG (u d) : 0 ≤ G u d := mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have pos : 0 ≤ ratio ^ 1536 := by unfold ratio; positivity
  let H (u : Vec 6 (ZMod 1024)) : ℝ := 𝔼 v : Point, G u fun i => spot (near (v i) + (rot g u i + o i))
  calc _ = 𝔼 a : Point, H fun i => near (a i) := by
        refine expect_congr rfl fun a _ => expect_congr rfl fun v _ => ?_
        have e (x y y' : ZMod 1024) (i) : x + (y + o i) + (o' i - o i) + (y' - y) = x + (y' + o' i) := by ring
        simp only [G, Hint.Pairs.ind_and, near_rot, Equiv.symm_apply_apply, e]
    _ ≤ ratio ^ 1536 * 𝔼 u, H u := nears_le fun u => expect_nonneg fun _ _ => hG _ _
    _ ≤ ratio ^ 1536 * 𝔼 u, ratio ^ 1536 * 𝔼 d, G u d :=
        mul_le_mul_of_nonneg_left (expect_le_expect fun u _ => spots_le _ (hG u)) pos
    _ = ratio ^ 1536 * ratio ^ 1536 * 𝔼 d, 𝔼 u, G u d := by rw [← mul_expect, expect_comm, mul_assoc]
    _ ≤ _ := by
        refine mul_le_mul ratio_pow (expect_le_expect fun d _ => ?_)
          (expect_nonneg fun _ _ => expect_nonneg fun _ _ => hG _ _) (by norm_num)
        simp only [G]
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (apart_far h _ _) (ind_nonneg _)
theorem pairsFar : PairsFar := fun S k k' T hk => by
  have := k.isLt
  have := k'.isLt
  by_cases h : k.val / 512 = k'.val / 512
  · have h' : (k.val : ZMod 512).val % 16 ≠ (k'.val : ZMod 512).val % 16 := fun e => hk ⟨h, by
      rw [ZMod.val_natCast, ZMod.val_natCast] at e; omega⟩
    rw [← Fintype.expect_equiv first _ _ fun _ => rfl, mean_prod]
    refine expect_le univ_nonempty fun r _ => ?_
    rw [mean_prod]
    refine le_of_eq_of_le ?_ (core h' (fun i => near (rot (k.val / 512 : ℕ) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i))
      (fun i => near (rot (k'.val / 512 : ℕ) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i)) T)
    simp only [coarse, fine, place_digits, first, Equiv.coe_fn_mk]
  · have h' : ((k.val / 512 : ℕ) : ZMod 512).val % 16 ≠ ((k'.val / 512 : ℕ) : ZMod 512).val % 16 := by
      rw [ZMod.val_natCast, ZMod.val_natCast]; omega
    rw [← Fintype.expect_equiv second _ _ fun _ => rfl, mean_prod]
    refine expect_le univ_nonempty fun r _ => ?_
    rw [mean_prod]
    refine le_of_eq_of_le ?_ (core h' (fun i => near (rot (k.val : ZMod 512) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i))
      (fun i => near (rot (k'.val : ZMod 512) r.2.1 i) + reduce ((∑ j ∈ S, round14 (r.1 j)) i)) T)
    simp only [coarse, fine, place_digits, second, Equiv.coe_fn_mk, add_left_comm (near (rot (k.val : ZMod 512) _ _)),
      add_left_comm (near (rot (k'.val : ZMod 512) _ _))]
end Graupel.Luck.Hint.Far
