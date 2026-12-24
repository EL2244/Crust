import Quantum.Proof.RangeDepthCount
import Quantum.Proof.RangeDepthRotStep
import Rime.Mldsa87.Proof.ToolLookLayerBase
noncomputable section
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Function

theorem root_three {k s M : ℝ} (hk : 0 ≤ k) (hs : k ≤ s) (hM : 0 ≤ M) : √(k * (2 * s + k) / M) ≤ √(k * s / M) * √3 := by
  rw [← Real.sqrt_mul (by have := hk.trans hs; positivity), div_mul_eq_mul_div]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) hM)
theorem root_eight {k s M : ℝ} : √8 * √(2 * k * s / M) = √(k * s / M) * 4 := by
  rw [← Real.sqrt_mul (by norm_num), show 8 * (2 * k * s / M) = 4 ^ 2 * (k * s / M) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), mul_comm]
theorem layer (hG : Grows) : Layer := by
  intro B C Y U _ _ _ _ _ _ T L κ k m s ω h hT hs hω
  have hT' (b : B) : #(T b \ L) ≤ k := (card_le_card sdiff_subset).trans (hT b)
  have hW : ∀ i j : Ideal B C Y U, genI (fun b => T b \ L) m i j ≠ 0 →
      Good (fun b => T b \ L) m i ∧ Good (fun b => T b \ L) m j := fun i j e => by
    by_contra hn
    exact e (if_neg fun e' => hn ⟨e'.1, e'.2.1⟩)
  have hω' : On (Good (fun b => T b \ L) m) ω := fun i hi => ⟨(hω i hi).1, le_trans (card_le_card fun c hc => by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact ⟨notMem_empty c, hc.2⟩) (hω i hi).2⟩
  have hK := Walk.genI_skew (Y := Y) (U := U) (fun b => T b \ L) m
  have nI (v : Ideal B C Y U → ℂ) : ∑ _o : Unit, len (actI κ *ᵥ v) ^ 2 ≤ len v ^ 2 :=
    Walk.norm_blocks h id v _ fun _ => Walk.actI_vec κ v
  have p0 : 0 ≤ Real.pi / 2 := by positivity
  refine ⟨rot (genI (fun b => T b \ L) m) (-(Real.pi / 2)) *ᵥ (actI κ *ᵥ (rot (genI (fun b => T b \ L) m) (Real.pi / 2) *ᵥ ω)),
    fun i hi => ?_, ?_, fun A _ a Ψ m₀ β ha hs₀ hβ hψ => ?_⟩
  · obtain ⟨h1, h2⟩ := Rot.on_rot hK hW _ (good_actI h (Rot.on_rot hK hW _ hω')) i hi
    refine ⟨h1, le_trans (card_le_card fun c hc => ?_) ((card_union_le _ (T i.1 \ L)).trans (Nat.add_le_add h2 (hT' _)))⟩
    simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
    by_cases e : c ∈ T i.1 \ L
    exacts [.inr e, .inl ⟨e, hc.2⟩]
  · have := Rot.norm_core (Q := fun _ : Unit => actI κ) hK nI (Real.pi / 2) ω
    rw [Fintype.sum_unique] at this
    exact (pow_le_pow_iff_left₀ (Rot.len_nonneg _) (Rot.len_nonneg _) two_ne_zero).1 this
  intro ψ ψ'
  have hJ := Walk.genR_skew (Y := Y) (U := U) (A := A) fun b => T b \ L
  have err := Rot.step_core (p := Real.pi / 2) (R := fun _ : Unit => actR a κ) (Q := fun _ : Unit => actI κ) hJ hK hW
    (fun v hv => genNear B C Y U A a _ k m s v ha hT' hs hv) (Real.sqrt_nonneg _) p0 (genR_apart (apart_rest T L))
    (fun _ => Walk.actR_commute a (local_union h L) ()) (fun _ => Walk.actR_iota a κ)
    (fun v => Walk.norm_blocks h (fun e => lift a e.1 e.2) v _ fun _ => Walk.actR_vec a κ v) nI
    (fun _ _ hv => good_actI h hv) (emb Ψ) hω'
  rw [Fintype.sum_unique, Real.sqrt_sq (Rot.len_nonneg _), genR_cut, ← Walk.emb_actF] at err
  have e : ψ' = _ := real_act a h Ψ
  obtain ⟨f1, g1⟩ := hG B C Y U A _ L k m₀ s ψ (Real.pi / 2) hT' hs₀ (few_open hψ)
  obtain ⟨f2, g2⟩ := hG B C Y U A _ L k m₀ s _ (-(Real.pi / 2)) hT' hs₀ (few_actR a h f1)
  have l1 : len (actR a κ *ᵥ (rot (genR fun b => T b \ L) (Real.pi / 2) *ᵥ ψ)) ≤ len ψ :=
    (len_actR a h _).trans_eq (Rot.len_rot hJ _ _)
  have l2 : len ψ' ≤ len ψ := by rw [e, Rot.len_rot hJ]; exact l1
  have grow (K : DB C Y → Prop) (hK : K = One L ∨ K = Both L) :
      size K ψ' ≤ size K ψ + Real.pi * √(2 * k * s / Fintype.card Y) * len ψ := by
    have u := g1 K hK
    have v := g2 K hK
    have w := size_actR a h K (rot (genR fun b => T b \ L) (Real.pi / 2) *ᵥ ψ)
    rw [abs_neg] at v
    rw [abs_of_nonneg p0] at u v
    have := mul_le_mul_of_nonneg_left l1 (mul_nonneg p0 (Real.sqrt_nonneg (2 * k * s / Fintype.card Y)))
    rw [e]; linarith
  refine ⟨e ▸ few_close hT' f2, l2, ?_⟩
  have lω := Rot.len_nonneg ω
  have lψ := Rot.len_nonneg ψ
  have pi := Real.pi_pos.le
  refine (root_four (Rot.len_nonneg _) (Rot.len_nonneg _) (Rot.len_nonneg _) (Rot.len_nonneg _) (by positivity) (by positivity)
    hβ err (grow _ (.inl rfl)) (grow _ (.inr rfl)) l2).trans (add_le_add le_rfl ?_)
  have r3 := root_three (M := Fintype.card Y) (Nat.cast_nonneg k) (Nat.cast_le.2 (le_of_add_le_right hs) : (k : ℝ) ≤ s)
    (Nat.cast_nonneg _)
  have r8 := root_eight (k := k) (s := s) (M := Fintype.card Y)
  have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r3 pi) lω
  have a2 : √8 * (Real.pi * √(2 * k * s / Fintype.card Y) * len ψ) = Real.pi * (√(k * s / Fintype.card Y) * 4) * len ψ := by
    rw [← r8]; ring
  rw [a2]; nlinarith
end Quantum.Deep.Looks
