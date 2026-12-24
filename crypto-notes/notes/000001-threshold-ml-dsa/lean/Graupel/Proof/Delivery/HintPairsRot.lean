import Graupel.Proof.Delivery.HintPairsCount
open Common.Negacyclic
/-! # Graupel: the difference of two rotations reaches every even vector

Since 2 is a multiple of 1 - X ^ j in ℤ[X] / (X ^ 256 + 1), the difference of two rotations of a uniform vector is
uniform once the parity of each coefficient is fixed. On each parity the scores lie above those of par. -/
noncomputable section
namespace Graupel.Luck.Hint.Pairs
open Classical Finset Function Common
open scoped BigOperators

section Rot
variable {S : Type} [CommRing S] {n : ℕ}
theorem rot_rot (a b : ZMod 512) (v : Vec n S) : rot a (rot b v) = rot (a + b) v := by
  refine ext_ev fun j => ?_
  rw [ev_rot, ev_rot, ev_rot, ← mul_assoc, ← pow_add, ZMod.val_add]
  conv_lhs => rw [← Nat.div_add_mod (a.val + b.val) 512, pow_add, pow_mul, ρ_pow_512, one_pow, one_mul]
theorem rot_zero (v : Vec n S) : rot 0 v = v := by simpa only [neg_zero, rot_rot, add_zero] using rot_rot_neg 0 v
theorem rot_half (v : Vec n S) : rot 256 v = -v := by
  refine ext_ev fun j => ?_
  rw [ev_rot, show (256 : ZMod 512).val = 256 from rfl, ρ_pow]
  simp only [ev, elt, Pi.neg_apply, map_neg, neg_mul, sum_neg_distrib, one_mul]
/-- The rotation as an additive map. -/
def turn (g : ZMod 512) : Vec n S →+ Vec n S := .mk' (rot g) fun u v => scale_add _ u v
theorem reaches_double {g g' : ZMod 512} (h : g ≠ g') (z : Vec n S) : ∃ u, rot g' u - rot g u = z + z := by
  have all : ∀ j : ZMod 512, j ≠ 0 → ∃ a : Fin 9, ((2 ^ a.val : ℕ) : ZMod 512) * j = 256 := by decide +kernel
  obtain ⟨a, ha⟩ := all (g' - g) (sub_ne_zero.2 h.symm)
  refine ⟨rot (-g) (∑ t ∈ range (2 ^ a.val), rot (t * (g' - g)) (-z)), ?_⟩
  rw [rot_rot_neg, rot_rot, ← sub_eq_add_neg]
  have e : rot (g' - g) (∑ t ∈ range (2 ^ a.val), rot (t * (g' - g)) (-z)) =
      ∑ t ∈ range (2 ^ a.val), rot ((t + 1 : ℕ) * (g' - g)) (-z) :=
    (map_sum (turn (S := S) (n := n) (g' - g)) _ _).trans (sum_congr rfl fun t _ => (rot_rot ..).trans (by congr 1; push_cast; ring))
  rw [e, ← sum_sub_distrib, sum_range_sub fun t : ℕ => rot ((t : ZMod 512) * (g' - g)) (-z), ha, Nat.cast_zero, zero_mul,
    rot_half, rot_zero, neg_neg, sub_neg_eq_add]
end Rot
theorem near_rot (g : ZMod 512) (a : Point) (i : Place) : near (rot g a i) = rot g (fun i => near (a i) : Vec 6 _) i := by
  rw [rot_apply, rot_apply]
  split_ifs
  · exact near_neg _
  · rfl

/-! ## One parity -/
/-- The rank of a place among those of its parity. -/
def rank (p : Fin 1024) : Fin 512 :=
  if h : p.val < 512 then ⟨2 * (p.val / 2), by omega⟩ else ⟨1024 - p.val + (1024 - p.val) % 2 - 1, by omega⟩
theorem par_rank : ∀ p, par (rank p) ≤ down p := by decide +kernel
theorem rank_inj {p p' : Fin 1024} (h : p.val % 2 = p'.val % 2) (e : rank p = rank p') : p = p' := by
  have := p.isLt
  have := p'.isLt
  unfold rank at e
  split_ifs at e <;> simp only [Fin.ext_iff] at e ⊢ <;> omega
theorem card_rank (o : ZMod 1024) (j : Fin 512) : (#{z : ZMod 1024 | rank (spot (o + (z + z))) = j} : ℝ) ≤ 2 := by
  have two : ∀ w : ZMod 1024, w + w = 0 → w = 0 ∨ w = 512 := by decide +kernel
  have parity (z : ZMod 1024) : (spot (o + (z + z))).val % 2 = (o + 512).val % 2 := by
    rw [spot_val, add_right_comm, ZMod.val_add (o + 512), ZMod.val_add z]
    omega
  rcases (filter (fun z : ZMod 1024 => rank (spot (o + (z + z))) = j) univ).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h]; norm_num
  · refine Nat.cast_le_ofNat.2 ((card_le_card (t := {y, y + 512}) fun z hz => ?_).trans card_le_two)
    have e := spot.injective (rank_inj ((parity z).trans (parity y).symm)
      ((mem_filter.1 hz).2.trans (mem_filter.1 hy).2.symm))
    rcases two (z - y) (by linear_combination e) with h | h
    · exact mem_insert.2 (.inl (sub_eq_zero.1 h))
    · exact mem_insert.2 (.inr (mem_singleton.2 (by linear_combination h)))
theorem cdf_eq {Ω : Type} [Fintype Ω] (f : Ω → ℕ) (x : ℕ) : cdf f 1536 x = 𝔼 d : Place → Ω, ind (∑ i, f (d i) ≤ x) := rfl
theorem even_le (o : Place → ZMod 1024) (x : ℕ) :
    𝔼 z : Place → ZMod 1024, ind (∑ i, down (spot (o i + (z i + z i))) ≤ x) ≤ cdf par 1536 x := by
  refine (expect_le_expect fun z _ => ind_mono fun h => (sum_le_sum fun i _ => par_rank _).trans h).trans ?_
  refine (mean_le (fun i z => rank (spot (o i + (z + z)))) (F := fun d => ind (∑ i, par (d i) ≤ x))
    (fun _ => ind_nonneg _) fun i j => card_rank (o i) j).trans_eq ?_
  rw [ZMod.card, Fintype.card_fin 512, cdf_eq, show (2 * (512 : ℕ) / (1024 : ℕ) : ℝ) = 1 by norm_num, one_pow, one_mul]
/-- The scores at the difference of two rotations of a uniform vector. -/
theorem apart_le {g g' : ZMod 512} (h : g ≠ g') (o : Place → ZMod 1024) (x : ℕ) :
    𝔼 u : Vec 6 (ZMod 1024), ind (∑ i, down (spot (o i + (rot g' u i - rot g u i))) ≤ x) ≤ cdf par 1536 x := by
  choose w hw using fun z : Vec 6 (ZMod 1024) => reaches_double h z
  let F (u : Vec 6 (ZMod 1024)) : ℝ := ind (∑ i, down (spot (o i + (rot g' u i - rot g u i))) ≤ x)
  have shift (z) : 𝔼 u, F u = 𝔼 u, F (u + w z) := (Fintype.expect_equiv (Equiv.addRight (w z)) _ _ fun _ => rfl).symm
  calc 𝔼 u, F u = 𝔼 z : Vec 6 (ZMod 1024), 𝔼 u, F (u + w z) := by simp only [← shift, Fintype.expect_const]
    _ = 𝔼 u, 𝔼 z : Vec 6 (ZMod 1024), F (u + w z) := expect_comm ..
    _ ≤ _ := expect_le univ_nonempty fun u _ => ?_
  refine le_of_eq_of_le (expect_congr rfl fun z _ => ?_) (even_le (fun i => o i + (rot g' u i - rot g u i)) x)
  have e (i) : rot g' (u + w z) i - rot g (u + w z) i = rot g' u i - rot g u i + (z i + z i) := by
    have := congrFun (hw z) i
    rw [rot_eq g', rot_eq g, scale_add, scale_add, ← rot_eq, ← rot_eq, ← rot_eq, ← rot_eq]
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linear_combination this
  simp only [F, e, add_assoc]
end Graupel.Luck.Hint.Pairs
