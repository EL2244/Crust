import Rejected.Roots
open Finset Real
namespace Rejected
noncomputable section
open Classical
namespace Packing

theorem sum_Icc_neg (f : ℤ → ℝ) (J : ℕ) :
    ∑ j ∈ Icc (-(J : ℤ)) J, f j = f 0 + ∑ j ∈ Icc 1 J, (f (j : ℕ) + f (-((j : ℕ) : ℤ))) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h : Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ)
        = insert ((J + 1 : ℕ) : ℤ) (insert (-((J + 1 : ℕ) : ℤ)) (Icc (-(J : ℤ)) J)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [h, sum_insert, sum_insert, ih, sum_Icc_succ_top (by omega)]
    · ring
    · simp only [mem_Icc]; push_cast; omega
    · simp only [mem_Icc, mem_insert]; push_cast; omega

theorem synth_eq {T : Finset (Fin 256)} {d : Poly} (hd : ∀ s, s ∉ T → d s = 0) (t : ℕ) :
    synth d t = ∑ s ∈ T, d s * root s ^ t := by
  unfold synth
  symm
  apply sum_subset (subset_univ _)
  intro s _ hs; rw [hd s hs, zero_mul]

theorem synth_add_256 (d : Poly) (t : ℕ) : synth d (t + 256) = - synth d t := by
  unfold synth
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [pow_add, root_pow_256]; ring

theorem synth_sub (d d' : Poly) (t : ℕ) : synth (d - d') t = synth d t - synth d' t := by
  unfold synth
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [Pi.sub_apply]; ring

theorem vma_neg (x : Zq) : (-x).valMinAbs = - x.valMinAbs := by
  apply ZMod.valMinAbs_neg_of_ne_half
  have := q_val; omega

theorem abs_vma_le (x : Zq) (n : ℤ) (h : (n : Zq) = x) : |x.valMinAbs| ≤ |n| := by
  have h1 : ((n - x.valMinAbs : ℤ) : Zq) = 0 := by rw [Int.cast_sub, h, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h2 := ZMod.valMinAbs_mem_Ioc x
  rw [Set.mem_Ioc] at h2
  have hq : (q : ℤ) = 8380417 := rfl
  rw [hq] at hc h2
  rcases abs_cases n with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases x.valMinAbs with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega

theorem bound_all (d : Poly) (B : ℤ) (h : ∀ i : Fin 256, |(synth d i).valMinAbs| ≤ B) (t : ℕ) :
    |(synth d t).valMinAbs| ≤ B := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 256
    · exact h ⟨t, ht⟩
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 256 := ⟨t - 256, by omega⟩
      rw [synth_add_256, vma_neg, abs_neg]; exact ih u (by omega)

theorem mem_suppIn {T : Finset (Fin 256)} {d : Poly} : d ∈ suppIn T ↔ ∀ s, s ∉ T → d s = 0 := by
  simp only [suppIn, mem_filter, mem_univ, true_and]

theorem sum_le_pow_of_inj {D ι K : Type} [Fintype ι] (s : Finset D) (φ : D → ι → K) (k : Finset K)
    (bb : K → ℝ) (hinj : Set.InjOn φ s) (hmem : ∀ d i, φ d i ∈ k) (h0 : ∀ j, 0 ≤ bb j) :
    ∑ d ∈ s, ∏ i, bb (φ d i) ≤ (∑ j ∈ k, bb j) ^ Fintype.card ι := by
  calc ∑ d ∈ s, ∏ i, bb (φ d i) = ∑ j ∈ s.image φ, ∏ i, bb (j i) :=
        (sum_image (f := fun j : ι → K => ∏ i, bb (j i)) hinj).symm
    _ ≤ ∑ j ∈ Fintype.piFinset (fun _ : ι => k), ∏ i, bb (j i) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨d, _, rfl⟩ := mem_image.1 hj
          exact Fintype.mem_piFinset.2 fun i => hmem _ _
        · intro j _ _; exact prod_nonneg fun i _ => h0 _
    _ = ∏ _i : ι, ∑ j ∈ k, bb j := (prod_univ_sum _ _).symm
    _ = _ := by rw [prod_const, card_univ]

/-- Cubes of side 2h + 1 hold at most one element of the ideal. -/
theorem packing_of_sep {a : ℝ} (ha : 0 < a) (T : Finset (Fin 256)) (h J : ℕ) (b : ℕ → ℝ)
    (sep : ∀ (d : Poly) (U : ℕ → ℤ), (∀ t, (U t : Zq) = ∑ s ∈ T, d s * root s ^ t) →
      (∀ t, |U t| ≤ (2 * h : ℕ)) → (∀ t, U (t + 256) = - U t) → ∀ t, U t = 0)
    (hJ : (q - 1) / 2 + h < (2 * h + 1) * (J + 1)) (hb0 : ∀ j, 0 ≤ b j)
    (hb : ∀ (j : ℕ) (x : Zq), 1 ≤ j → ((2 * h + 1) * j - h : ℤ) ≤ size x → w a x ≤ b j) :
    Ssum a T ≤ (1 + 2 * ∑ j ∈ Icc 1 J, b j) ^ 256 := by
  let c : Zq → ℤ := fun x => (x.valMinAbs + h) / (2 * h + 1)
  let bb : ℤ → ℝ := fun j => if j = 0 then 1 else b j.natAbs
  let φ : Poly → Fin 256 → ℤ := fun d i => c (synth d i)
  have hpos : (0 : ℤ) < 2 * h + 1 := by omega
  have hc : ∀ x : Zq, (2 * h + 1) * c x ≤ x.valMinAbs + h ∧ x.valMinAbs + h < (2 * h + 1) * c x + (2 * h + 1) := by
    intro x
    have h1 := Int.mul_ediv_add_emod (x.valMinAbs + h) (2 * h + 1)
    have h2 := Int.emod_nonneg (x.valMinAbs + h) hpos.ne'
    have h3 := Int.emod_lt_of_pos (x.valMinAbs + h) hpos
    constructor <;> simp only [c] <;> omega
  have hbb0 : ∀ j, 0 ≤ bb j := fun j => by
    simp only [bb]; split_ifs
    · exact zero_le_one
    · exact hb0 _
  have hw : ∀ x : Zq, w a x ≤ bb (c x) := by
    intro x
    simp only [bb]; split_ifs with h0
    · exact w_le_one a x
    · obtain ⟨h1, h2⟩ := hc x
      apply hb _ x (by omega)
      unfold size
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · have : ((c x).natAbs : ℤ) = - c x := by omega
        rw [this, mul_neg]
        have := neg_le_abs x.valMinAbs
        omega
      · have : ((c x).natAbs : ℤ) = c x := by omega
        rw [this]
        have := le_abs_self x.valMinAbs
        omega
  have hmem : ∀ x : Zq, c x ∈ Icc (-(J : ℤ)) J := by
    intro x
    obtain ⟨h1, h2⟩ := hc x
    have h3 := ZMod.valMinAbs_mem_Ioc x
    rw [Set.mem_Ioc] at h3
    have hq : (q : ℤ) = 8380417 := rfl
    rw [hq] at h3
    have hJ' : (4190208 : ℤ) + h < (2 * h + 1) * (J + 1) := by
      have : (q - 1) / 2 = 4190208 := rfl
      rw [this] at hJ; exact_mod_cast hJ
    rw [mem_Icc]
    constructor
    · by_contra hlt
      have : (2 * h + 1 : ℤ) * (c x + 1) ≤ (2 * h + 1) * (-(J : ℤ)) :=
        mul_le_mul_of_nonneg_left (by omega) hpos.le
      rw [mul_add, mul_neg] at this
      rw [mul_add] at hJ'
      omega
    · by_contra hlt
      have : (2 * h + 1 : ℤ) * (J + 1) ≤ (2 * h + 1) * c x :=
        mul_le_mul_of_nonneg_left (by omega) hpos.le
      omega
  have hinj : Set.InjOn φ (suppIn T) := by
    intro d hd d' hd' he
    rw [mem_coe, mem_suppIn] at hd hd'
    have hd1 : ∀ s, s ∉ T → d s = 0 := hd
    have hd2 : ∀ s, s ∉ T → d' s = 0 := hd'
    have hs : ∀ s, s ∉ T → (d - d') s = 0 := fun s hs => by rw [Pi.sub_apply, hd1 s hs, hd2 s hs, sub_zero]
    have hz := sep (d - d') (fun t => (synth (d - d') t).valMinAbs)
      (fun t => by rw [ZMod.coe_valMinAbs, synth_eq hs])
      (bound_all _ _ fun i => by
        refine le_trans (abs_vma_le _ ((synth d i).valMinAbs - (synth d' i).valMinAbs) ?_) ?_
        · rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, synth_sub]
        · have h1 := hc (synth d i)
          have h2 := hc (synth d' i)
          have h3 : c (synth d i) = c (synth d' i) := congrFun he i
          rw [h3] at h1
          rw [abs_le]; push_cast; constructor <;> omega)
      (fun t => by rw [synth_add_256, vma_neg])
    have hv := vandermonde T root (d - d') (fun s _ t _ h => root_injective h) fun t _ => by
      rw [← synth_eq hs]; exact (ZMod.valMinAbs_eq_zero _).1 (hz t)
    funext s
    by_cases hT : s ∈ T
    · exact sub_eq_zero.1 (hv s hT)
    · rw [hd1 s hT, hd2 s hT]
  calc Ssum a T ≤ ∑ d ∈ suppIn T, ∏ i, bb (φ d i) :=
        sum_le_sum fun d _ => prod_le_prod₀ (fun i _ => w_nonneg ha _) fun i _ => hw _
    _ ≤ (∑ j ∈ Icc (-(J : ℤ)) J, bb j) ^ Fintype.card (Fin 256) :=
        sum_le_pow_of_inj _ φ _ bb hinj (fun d i => hmem _) hbb0
    _ = (1 + 2 * ∑ j ∈ Icc 1 J, b j) ^ 256 := by
        have h0 : bb 0 = 1 := if_pos rfl
        have h1 : ∑ j ∈ Icc 1 J, (bb (j : ℕ) + bb (-((j : ℕ) : ℤ))) = ∑ j ∈ Icc 1 J, 2 * b j := by
          refine sum_congr rfl fun j hj => ?_
          have : j ≠ 0 := by have := (mem_Icc.1 hj).1; omega
          simp only [bb, Int.natAbs_neg, Int.natAbs_natCast, neg_eq_zero, Nat.cast_eq_zero, if_neg this]
          ring
        rw [Fintype.card_fin, sum_Icc_neg, mul_sum, h0, h1]

end Packing

end
end Rejected
