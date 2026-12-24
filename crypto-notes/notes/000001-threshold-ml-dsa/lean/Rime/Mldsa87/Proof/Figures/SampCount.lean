import Rime.Mldsa87.Proof.Figures.SampJoint

open scoped BigOperators
open Finset

namespace Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler Rime.Mldsa87.Samp.Pool

variable (b1 b2 : Blk)

theorem fval_const (g : Fin 60) (a : Own b1 b2 g) (h : tieF b1 b2 g a = false) (ℓ ℓ' : Fin 60 → Bool) :
    fval b1 b2 g a ℓ = fval b1 b2 g a ℓ' := by
  have hl := numL_lt 60 (extB ℓ)
  have hl' := numL_lt 60 (extB ℓ')
  have hne : ((numL 36 (extB a.2.2.1) : ℕ) : ℤ) ≠
      Int.fdiv ((Bg b1 b2 g).thr.getD (numL 8 (extB a.1)) 0) (2 ^ 60) := by
    intro e
    unfold tieF at h
    rw [decide_eq_false_iff_not] at h
    exact h e
  have hm : magOf (Bg b1 b2 g) (numL 8 (extB a.1)) (numL 36 (extB a.2.2.1)) (numL 60 (extB ℓ)) =
      magOf (Bg b1 b2 g) (numL 8 (extB a.1)) (numL 36 (extB a.2.2.1)) (numL 60 (extB ℓ')) := by
    unfold magOf
    by_cases hc : (((numL 36 (extB a.2.2.1)) * 2 ^ 60 + numL 60 (extB ℓ) : ℕ) : ℤ) <
        (Bg b1 b2 g).thr.getD (numL 8 (extB a.1)) 0
    · rw [if_pos hc, if_pos ((cond_indep _ hl hl' hne).1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc ((cond_indep _ hl hl' hne).2 h'))]
  unfold fval val1
  rw [div_split hl, mod_split hl, div_split hl', mod_split hl', hm]

def cnt (g : Fin 60) (a : Own b1 b2 g) (y : ℤ) : ℕ := (univ.filter fun ℓ : Fin 60 → Bool => fval b1 b2 g a ℓ = y).card

theorem per_a (x : ℕ → ℤ) (a : ∀ g : Fin 60, Own b1 b2 g) (hT : (tset b1 b2 a).card ≤ 3) :
    (univ.filter fun p : Fin 357 → Bool => ∀ g : Fin 60, fval b1 b2 g (a g) (loV g p) = x g).card * 2 ^ 3600 ≤
      2 ^ 357 * ∏ g : Fin 60, cnt b1 b2 g (a g) (x g) := by
  classical
  set T := tset b1 b2 a with hTdef
  let ℓ0 : Fin 60 → Bool := fun _ => false
  by_cases hA : ∃ g, g ∉ T ∧ fval b1 b2 g (a g) ℓ0 ≠ x g
  · obtain ⟨g, hgT, hne⟩ := hA
    have hz : (univ.filter fun p : Fin 357 → Bool => ∀ g : Fin 60, fval b1 b2 g (a g) (loV g p) = x g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      apply hne
      have htie : tieF b1 b2 g (a g) = false := by
        simpa [T, tset] using hgT
      rw [fval_const b1 b2 g (a g) htie ℓ0 (loV g p)]
      exact hp g
    rw [hz, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  · push Not at hA
    let S : Fin 60 → Finset (Fin 60 → Bool) := fun g => univ.filter fun ℓ => fval b1 b2 g (a g) ℓ = x g
    have hset : (univ.filter fun p : Fin 357 → Bool => ∀ g : Fin 60, fval b1 b2 g (a g) (loV g p) = x g) =
        univ.filter fun p => ∀ g ∈ T, loV g p ∈ S g := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · intro h g _; exact h g
      · intro h g
        by_cases hg : g ∈ T
        · exact h g hg
        · have htie : tieF b1 b2 g (a g) = false := by simpa [T, tset] using hg
          rw [fval_const b1 b2 g (a g) htie _ ℓ0]
          exact hA g hg
    have hout : ∀ g ∉ T, cnt b1 b2 g (a g) (x g) = 2 ^ 60 := by
      intro g hg
      have htie : tieF b1 b2 g (a g) = false := by simpa [T, tset] using hg
      unfold cnt
      rw [Finset.filter_true_of_mem (fun ℓ _ => (fval_const b1 b2 g (a g) htie ℓ ℓ0).trans (hA g hg)),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hset, pool_sets T hT S]
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun g => g ∈ T)]
    have hin : (univ.filter fun g => g ∈ T) = T := by ext g; simp
    rw [hin, Finset.prod_congr rfl (fun g hg => hout g (Finset.mem_filter.1 hg).2), Finset.prod_const]
    have hcard : (univ.filter fun g => g ∉ T).card = 60 - T.card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 60))) (fun g => g ∈ T)
      rw [hin, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [hcard]
    have hS : ∏ g ∈ T, (S g).card = ∏ g ∈ T, cnt b1 b2 g (a g) (x g) := rfl
    rw [hS]
    have e : 2 ^ (357 - 60 * T.card) * 2 ^ 3600 = 2 ^ 357 * (2 ^ 60) ^ (60 - T.card) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have key : ∀ A B C D P : ℕ, A * B = C * D → A * P * B ≤ C * (P * D) := by
      intro A B C D P h
      calc A * P * B = (A * B) * P := by ring
        _ = (C * D) * P := by rw [h]
        _ = C * (P * D) := by ring
        _ ≤ C * (P * D) := le_rfl
    exact key _ _ _ _ _ e

def toInput (g : Fin 60) (z : Own b1 b2 g × (Fin 60 → Bool)) :
    Fin 256 × Bool × Fin (2 ^ 96) × (Fin (Bg b1 b2 g).m.sum → Bool) :=
  (⟨numL 8 (extB z.1.1), numL_lt 8 _⟩, z.1.2.1,
    ⟨numL 36 (extB z.1.2.2.1) * 2 ^ 60 + numL 60 (extB z.2), u_lt _ _ (numL_lt 36 _) (numL_lt 60 _)⟩, z.1.2.2.2)

set_option maxRecDepth 20000 in
theorem toInput_bijective (g : Fin 60) : Function.Bijective (toInput b1 b2 g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨ib, s, hb, lb⟩, ℓ⟩ ⟨⟨ib', s', hb', lb'⟩, ℓ'⟩ h
    simp only [toInput, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hl := numL_lt 60 (extB ℓ)
    have hl' := numL_lt 60 (extB ℓ')
    have e1 : numL 36 (extB hb) = numL 36 (extB hb') := by
      rw [← div_split (hi := numL 36 (extB hb)) hl, ← div_split (hi := numL 36 (extB hb')) hl', h3]
    have e2 : numL 60 (extB ℓ) = numL 60 (extB ℓ') := by
      rw [← mod_split (hi := numL 36 (extB hb)) hl, ← mod_split (hi := numL 36 (extB hb')) hl', h3]
    rw [numL_extB_inj 8 h1, h2, numL_extB_inj 36 e1, h4, numL_extB_inj 60 e2]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Own]
    rw [show (2 : ℕ) ^ 96 = 2 ^ 36 * 2 ^ 60 by rw [← pow_add], show (256 : ℕ) = 2 ^ 8 by norm_num]
    ring

set_option maxRecDepth 40000 in
theorem sum_cnt (g : Fin 60) (y : ℤ) : ∑ a : Own b1 b2 g, cnt b1 b2 g a y = valCount (Bg b1 b2 g) y := by
  have h1 : ∑ a : Own b1 b2 g, cnt b1 b2 g a y =
      (univ.filter fun z : Own b1 b2 g × (Fin 60 → Bool) => fval b1 b2 g z.1 z.2 = y).card :=
    sum_card_filter (fun a ℓ => fval b1 b2 g a ℓ = y)
  rw [h1, valCount]
  apply Finset.card_equiv (Equiv.ofBijective _ (toInput_bijective b1 b2 g))
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem joint_count (x : ℕ → ℤ) :
    (univ.filter fun ω : Fin (strBits b1 b2) → Bool =>
        (∀ g ∈ Finset.range 60, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card * 2 ^ 3600
      ≤ 2 ^ 357 * ∏ g : Fin 60, valCount (Bg b1 b2 g) (x g) := by
  let Q : (∀ g : Fin 60, Own b1 b2 g) × (Fin 357 → Bool) → Prop := fun z =>
    (∀ g : Fin 60, fval b1 b2 g (z.1 g) (loV g z.2) = x g) ∧ (tset b1 b2 z.1).card ≤ 3
  have hQ : (univ.filter fun ω : Fin (strBits b1 b2) → Bool =>
        (∀ g ∈ Finset.range 60, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card =
      (univ.filter Q).card := by
    apply Finset.card_equiv (splitEquiv b1 b2)
    intro ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, splitEquiv, Equiv.ofBijective_apply,
      ← ties_split, ← value_split]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun g => h1 g (Finset.mem_range.2 g.isLt), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun g hg => h1 ⟨g, Finset.mem_range.1 hg⟩, h2⟩
  have hsum : (univ.filter Q).card = ∑ a : ∀ g : Fin 60, Own b1 b2 g,
      (univ.filter fun p : Fin 357 → Bool => Q (a, p)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hper : ∀ a : ∀ g : Fin 60, Own b1 b2 g,
      (univ.filter fun p : Fin 357 → Bool => Q (a, p)).card * 2 ^ 3600 ≤
        2 ^ 357 * ∏ g : Fin 60, cnt b1 b2 g (a g) (x g) := by
    intro a
    by_cases hT : (tset b1 b2 a).card ≤ 3
    · have : (univ.filter fun p : Fin 357 → Bool => Q (a, p)) =
          univ.filter fun p : Fin 357 → Bool => ∀ g : Fin 60, fval b1 b2 g (a g) (loV g p) = x g := by
        ext p; simp [Q, hT]
      rw [this]
      exact per_a b1 b2 x a hT
    · have : (univ.filter fun p : Fin 357 → Bool => Q (a, p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ h; exact hT h.2
      rw [this, Finset.card_empty, zero_mul]; exact Nat.zero_le _
  rw [hQ, hsum, Finset.sum_mul]
  calc ∑ a : ∀ g : Fin 60, Own b1 b2 g, (univ.filter fun p : Fin 357 → Bool => Q (a, p)).card * 2 ^ 3600
      ≤ ∑ a : ∀ g : Fin 60, Own b1 b2 g, 2 ^ 357 * ∏ g : Fin 60, cnt b1 b2 g (a g) (x g) :=
        Finset.sum_le_sum fun a _ => hper a
    _ = 2 ^ 357 * ∏ g : Fin 60, ∑ a : Own b1 b2 g, cnt b1 b2 g a (x g) := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum (fun _ => univ), Fintype.piFinset_univ]
    _ = 2 ^ 357 * ∏ g : Fin 60, valCount (Bg b1 b2 g) (x g) := by
        simp only [sum_cnt]

set_option maxRecDepth 40000 in
theorem joint_le (x : ℕ → ℤ) :
    ((((Finset.univ : Finset (Fin (strBits b1 b2) → Bool)).filter fun ω =>
        (∀ g ∈ Finset.range 60, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card : ℝ) /
        2 ^ strBits b1 b2)
      ≤ ∏ g ∈ Finset.range 60, PV (if g < 28 then b1 else b2) (x g) := by
  have hc := joint_count b1 b2 x
  have hden : ∏ g : Fin 60, (2 : ℝ) ^ (105 + (Bg b1 b2 g).m.sum) =
      2 ^ (6300 + 28 * b1.m.sum + 32 * b2.m.sum) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, sum_bg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    omega
  have hprod : ∏ g ∈ Finset.range 60, PV (if g < 28 then b1 else b2) (x g) =
      (∏ g : Fin 60, (valCount (Bg b1 b2 g) (x g) : ℝ)) / 2 ^ (6300 + 28 * b1.m.sum + 32 * b2.m.sum) := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => PV (if g < 28 then b1 else b2) (x g)) 60, ← hden,
      ← Finset.prod_div_distrib]
    rfl
  rw [hprod, div_le_div_iff₀ (by positivity) (by positivity), ← Nat.cast_prod]
  generalize (univ.filter fun ω : Fin (strBits b1 b2) → Bool =>
    (∀ g ∈ Finset.range 60, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card = q at hc ⊢
  generalize (∏ g : Fin 60, valCount (Bg b1 b2 g) (x g)) = V at hc ⊢
  have key : q * 2 ^ (6300 + 28 * b1.m.sum + 32 * b2.m.sum) ≤ V * 2 ^ strBits b1 b2 := by
    calc q * 2 ^ (6300 + 28 * b1.m.sum + 32 * b2.m.sum)
        = (q * 2 ^ 3600) * 2 ^ (2700 + 28 * b1.m.sum + 32 * b2.m.sum) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ (2 ^ 357 * V) * 2 ^ (2700 + 28 * b1.m.sum + 32 * b2.m.sum) := Nat.mul_le_mul_right _ hc
      _ = V * 2 ^ strBits b1 b2 := by
          rw [mul_comm (2 ^ 357) V, mul_assoc, ← pow_add, strBits]; congr 2; omega
  exact_mod_cast key

end Rime.Mldsa87.Samp
