import Mathlib
/-! Hidden assets: matching step, quadratic in c, simple poles. -/
open Finset Polynomial
namespace Asset
variable {F : Type*} [Field F]

/-- among 2n-1 answers, if every n of them hold a good pair, the good pairs do not form a matching -/
theorem no_matching {α : Type*} (G : α → α → Prop) (sy : ∀ a b, G a b → G b a) (s : Finset α) (n : ℕ)
    (hs : 2 * n ≤ #s + 1) (h : ∀ t ⊆ s, #t = n → ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ G a b) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G a b ∧ G a c := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  by_contra hc
  have u : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → G a b → G a c → b = c := by
    intro a ha b hb c hc' h1 h2 h3 h4
    by_contra e; exact hc ⟨a, ha, b, hb, c, hc', h1, h2, e, h3, h4⟩
  let P : α → Prop := fun a => ∃ b ∈ s, b < a ∧ G a b
  have hle : #(s.filter P) ≤ #(s.filter fun a => ¬ P a) := by
    apply card_le_card_of_forall_subsingleton (fun a b => b < a ∧ G a b)
    · intro a ha
      obtain ⟨has, b, hb, h1, h2⟩ := mem_filter.1 ha
      refine ⟨b, mem_filter.2 ⟨hb, ?_⟩, h1, h2⟩
      rintro ⟨c, hc, h3, h4⟩
      exact (h3.trans h1).ne' (u b hb a has c hc h1.ne h3.ne' (sy _ _ h2) h4)
    · rintro b hb a ⟨ha, h1, h2⟩ c ⟨hc, h3, h4⟩
      exact u b (mem_filter.1 hb).1 a (mem_filter.1 ha).1 c (mem_filter.1 hc).1 h1.ne h3.ne
        (sy _ _ h2) (sy _ _ h4)
  have := card_filter_add_card_filter_not (s := s) P
  obtain ⟨t, ht, hn⟩ := exists_subset_card_eq (s := s.filter fun a => ¬ P a) (n := n) (by omega)
  obtain ⟨a, ha, b, hb, ne, g⟩ := h t (ht.trans (filter_subset _ _)) hn
  have ha := mem_filter.1 (ht ha)
  have hb := mem_filter.1 (ht hb)
  rcases lt_or_gt_of_ne ne with c | c
  · exact hb.2 ⟨a, ha.1, c, sy _ _ g⟩
  · exact ha.2 ⟨b, hb.1, c, g⟩

def om (γ c zr za zv zg : F) : F := zr * (c * γ - za) - c * zv - zg

/-- honest prover: om is free of c -/
theorem om_correct (γ c r a v er ea ev eg : F) (h : r * (γ - a) = v) :
    om γ c (er + c * r) (ea + c * a) (ev + c * v) (eg + c * (er * (γ - a) - r * ea - ev))
      = -er * ea - eg := by
  subst h; unfold om; ring

theorem quad3 (A B C o c1 c2 c3 : F) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    (e1 : A * c1 ^ 2 + B * c1 + C = o) (e2 : A * c2 ^ 2 + B * c2 + C = o)
    (e3 : A * c3 ^ 2 + B * c3 + C = o) : A = 0 ∧ B = 0 := by
  have a : A * (c1 + c2) + B = 0 :=
    (mul_eq_zero.1 (show (c1 - c2) * _ = 0 by linear_combination e1 - e2)).resolve_left (sub_ne_zero.2 h12)
  have b : A * (c1 + c3) + B = 0 :=
    (mul_eq_zero.1 (show (c1 - c3) * _ = 0 by linear_combination e1 - e3)).resolve_left (sub_ne_zero.2 h13)
  have : A = 0 :=
    (mul_eq_zero.1 (show (c2 - c3) * _ = 0 by linear_combination a - b)).resolve_left (sub_ne_zero.2 h23)
  exact ⟨this, by simpa [this] using a⟩

/-- tag = w + x0 v + x0^2 a: wrong (v*,a*) pass for at most two x0 -/
theorem tag2 [DecidableEq F] (w v a ws vs as' : F) (h : ¬ (as' = a ∧ vs = v)) (s : Finset F)
    (hs : ∀ x ∈ s, w + x * v + x ^ 2 * a = ws + x * vs + x ^ 2 * as') : #s ≤ 2 := by
  by_contra c
  obtain ⟨x, y, z, hx, hy, hz, h1, h2, h3⟩ := two_lt_card_iff.1 (not_le.1 c)
  have := quad3 (as' - a) (vs - v) ws w x y z h1 h2 h3 (by linear_combination -hs x hx)
    (by linear_combination -hs y hy) (by linear_combination -hs z hz)
  exact h ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- Product check, composed. s: answerable challenges at one hash input (same om = o); ζ c: words read
by Ver per row; μ: the unique row words. The lattice lemmas enter as h: any n answers hold a pair whose
difference has words μ. ζ_r = c z - Σ ζ_p. Then r* = z - Σ p* has r*(γ-a*) = v*. -/
theorem product {ρ : Type*} (pads : Finset ρ) (ia iv ig : ρ) (μ : ρ → F) (ζ : F → ρ → F) (γ z o : F)
    (s : Finset F) (n : ℕ) (hs : 2 * n ≤ #s + 1)
    (h : ∀ t ⊆ s, #t = n → ∃ c ∈ t, ∃ c' ∈ t, c ≠ c' ∧ ∀ i, ζ c i - ζ c' i = (c - c') * μ i)
    (ho : ∀ c ∈ s, om γ c (c * z - ∑ i ∈ pads, ζ c i) (ζ c ia) (ζ c iv) (ζ c ig) = o) :
    (z - ∑ i ∈ pads, μ i) * (γ - μ ia) = μ iv := by
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, g1, g2⟩ := no_matching
    (fun c c' => ∀ i, ζ c i - ζ c' i = (c - c') * μ i)
    (fun a b e i => by linear_combination -e i) s n hs h
  set η : ρ → F := fun i => ζ a i - a * μ i with hη
  have key : ∀ d ∈ s, (∀ i, ζ a i - ζ d i = (a - d) * μ i) →
      ((z - ∑ i ∈ pads, μ i) * (γ - μ ia) - μ iv) * d ^ 2 +
      (-(∑ i ∈ pads, η i) * (γ - μ ia) - (z - ∑ i ∈ pads, μ i) * η ia - η iv - μ ig) * d +
      ((∑ i ∈ pads, η i) * η ia - η ig) = o := by
    intro d hd e
    have e' : ∀ i, ζ d i = η i + d * μ i := fun i => by simp only [hη]; linear_combination -e i
    rw [← ho d hd]; simp only [e', sum_add_distrib, ← mul_sum, om]; ring
  exact sub_eq_zero.1 (quad3 _ _ _ _ a b c h1 h2 h3 (key a ha (by simp)) (key b hb g1) (key c hc g2)).1

variable [DecidableEq F]

/-- a nonzero sum of simple poles at the points of S has fewer than |S| roots off S -/
theorem poles (S : Finset F) (m : F → F) (s0 : F) (h0 : s0 ∈ S) (hm : m s0 ≠ 0) (Γ : Finset F)
    (hΓ : ∀ γ ∈ Γ, γ ∉ S ∧ ∑ s ∈ S, m s / (γ - s) = 0) : #Γ < #S := by
  set Q : F[X] := ∑ s ∈ S, C (m s) * ∏ t ∈ S.erase s, (X - C t) with hQ
  have ev : ∀ γ, Q.eval γ = ∑ s ∈ S, m s * ∏ t ∈ S.erase s, (γ - t) := by
    intro γ; simp [hQ, eval_finsetSum, eval_prod]
  have hne : Q ≠ 0 := by
    intro e
    have := ev s0
    rw [e, eval_zero, sum_eq_single_of_mem s0 h0 fun s _ ne =>
      mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.2 ⟨ne.symm, h0⟩) (sub_self _))] at this
    exact mul_ne_zero hm (prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 (mem_erase.1 ht).1.symm) this.symm
  have hd : Q.natDegree ≤ #S - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hs]
  have hr : #Γ ≤ Q.natDegree := by
    refine card_le_degree_of_subset_roots fun γ hγ => (mem_roots hne).2 ?_
    obtain ⟨a, b⟩ := hΓ γ hγ
    rw [IsRoot, ev, ← mul_zero (∏ t ∈ S, (γ - t)), ← b, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have : γ - s ≠ 0 := sub_ne_zero.2 fun e => a (e ▸ hs)
    rw [← mul_prod_erase S _ hs]; field_simp
  have := card_pos.2 ⟨s0, h0⟩
  omega

/-- Σ r_i depends only on the net vector -/
theorem net {ι : Type*} (I : Finset ι) (a v : ι → F) (S : Finset F) (hS : ∀ i ∈ I, a i ∈ S) (γ : F) :
    ∑ i ∈ I, v i / (γ - a i) = ∑ s ∈ S, (∑ i ∈ I with a i = s, v i) / (γ - s) := by
  rw [← sum_fiberwise_of_maps_to hS]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div]; exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem net_eq {ι : Type*} (I : Finset ι) (a v a' v' : ι → F) (γ : F)
    (h : ∀ s, ∑ i ∈ I with a i = s, v i = ∑ i ∈ I with a' i = s, v' i) :
    ∑ i ∈ I, v i / (γ - a i) = ∑ i ∈ I, v' i / (γ - a' i) := by
  rw [net I a v (I.image a ∪ I.image a') fun i hi => mem_union_left _ (mem_image_of_mem _ hi),
    net I a' v' (I.image a ∪ I.image a') fun i hi => mem_union_right _ (mem_image_of_mem _ hi)]
  simp only [h]

/-- Asset balance over the integers. Assets a_i and the listed set A are naturals < 2^32, V is read on A
(0 off A). If some asset's integer net differs from V, fewer than k+|A| values γ (not < 2^32) pass. -/
theorem asset_bal (N : ℕ) [CharP F N] (hN : 2 ^ 64 ≤ N) {k : ℕ} (hk : k ≤ 2 ^ 11)
    (a : Fin k → ℕ) (ha : ∀ i, a i < 2 ^ 32) (v : Fin k → ℤ) (hv : ∀ i, v i ∈ Set.Ico (-2 ^ 51) (2 ^ 51))
    (A : Finset ℕ) (hA : ∀ s ∈ A, s < 2 ^ 32) (V : ℕ → ℤ) (hV : ∀ s ∈ A, |V s| < 2 ^ 63)
    (s0 : ℕ) (bad : ∑ i with a i = s0, v i ≠ if s0 ∈ A then V s0 else 0) (Γ : Finset F)
    (hΓ : ∀ γ ∈ Γ, (∀ t : ℕ, t < 2 ^ 32 → γ ≠ t) ∧
      ∑ i, (v i : F) / (γ - a i) = ∑ s ∈ A, (V s : F) / (γ - s)) : #Γ < k + #A := by
  have inj : ∀ s t : ℕ, s < 2 ^ 32 → t < 2 ^ 32 → ((s : F) = t ↔ s = t) := fun s t x y =>
    ⟨fun e => CharP.natCast_injOn_Iio F N (by simp; omega) (by simp; omega) e, fun e => by rw [e]⟩
  have hmem : s0 ∈ univ.image a ∪ A := by
    by_contra c
    simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at c
    simp [c.1, c.2] at bad
  have lt : ∀ s ∈ univ.image a ∪ A, s < 2 ^ 32 := by
    intro s hs
    rcases mem_union.1 hs with c | c
    · obtain ⟨i, -, rfl⟩ := mem_image.1 c; exact ha i
    · exact hA s c
  set S : Finset F := (univ.image a ∪ A).image (↑) with hS
  have := poles S (fun s => ∑ i with (a i : F) = s, (v i : F) - ∑ t ∈ A.filter (fun t : ℕ => (t : F) = s), (V t : F))
    s0 (mem_image_of_mem _ hmem) ?_ Γ ?_
  · refine this.trans_le (card_image_le.trans ((card_union_le _ _).trans ?_))
    have := card_image_le (s := (univ : Finset (Fin k))) (f := a)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  · intro e
    rw [filter_congr fun i _ => inj (a i) s0 (ha i) (lt _ hmem),
      filter_congr fun t ht => inj t s0 (hA t ht) (lt _ hmem), sum_filter (s := A), sum_ite_eq'] at e
    have d : (N : ℤ) ∣ ∑ i with a i = s0, v i - if s0 ∈ A then V s0 else 0 :=
      (CharP.intCast_eq_zero_iff F N _).1 (by push_cast; exact e)
    refine bad (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d ?_))
    have h1 : |∑ i with a i = s0, v i| ≤ ∑ _i : Fin k, (2 ^ 51 : ℤ) :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_le.2 ⟨(hv i).1, (hv i).2.le⟩).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by norm_num))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (k : ℤ) ≤ 2 ^ 11 := by exact_mod_cast hk
    have h3 : |if s0 ∈ A then V s0 else 0| < 2 ^ 63 := by
      split_ifs with c
      · exact hV _ c
      · norm_num
    have h4 : (2 : ℤ) ^ 64 ≤ N := by exact_mod_cast hN
    have := abs_sub (∑ i with a i = s0, v i) (if s0 ∈ A then V s0 else 0)
    nlinarith
  · intro γ hγ
    obtain ⟨x, y⟩ := hΓ γ hγ
    refine ⟨fun c => ?_, ?_⟩
    · obtain ⟨t, ht, e⟩ := mem_image.1 c
      exact x t (lt t ht) e.symm
    · simp only [sub_div, sum_sub_distrib]
      rw [← net univ (fun i => (a i : F)) (fun i => (v i : F)) S
          (fun i _ => mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))),
        ← net A (fun t => (t : F)) (fun t => (V t : F)) S
          (fun i h => mem_image_of_mem _ (mem_union_right _ h)), y, sub_self]

/-- non-vacuity: 1/γ + 1/(γ-2) has the root 1, so |S|-1 is attained; 2n-2 answers can be a matching -/
example : ∀ γ ∈ ({1} : Finset ℚ), γ ∉ ({0, 2} : Finset ℚ) ∧ ∑ s ∈ ({0, 2} : Finset ℚ), (1 : ℚ) / (γ - s) = 0 := by
  norm_num
example : ∀ t ⊆ (univ : Finset (Fin 4)), #t = 3 → ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a.val / 2 = b.val / 2 := by
  decide
end Asset
#print axioms Asset.no_matching
#print axioms Asset.om_correct
#print axioms Asset.tag2
#print axioms Asset.product
#print axioms Asset.poles
#print axioms Asset.net_eq
#print axioms Asset.asset_bal
