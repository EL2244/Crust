import MoulinTracked.Proof.Lines35.LibNamesAsA
import MoulinTracked.Proof.Lines35.LibNamesAsB
import MoulinTracked.Proof.Lines35.LibNamesL2C
open MoulinTracked.Proof.Signs35.Names

open MeasureTheory Matrix Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Gen

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

noncomputable def dl (G : PLines ι Pt XS) (ρ : ℝ) (l : ι) (k : ℕ) : ℝ := if k = 0 then 0 else lc G ρ l ∅ k

noncomputable def rowG (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (r K : ℕ) : (ι → ℝ) → ℝ :=
  Pi (rot U fun x => ∑ R ∈ powersetCard r (univ : Finset ι), chaos R K (fun m => ∏ l ∈ R, dl G ρ l (m l)) x)

lemma chaos_cR (G : PLines ι Pt XS) (ρ : ℝ) (K : ℕ) (R : Finset ι) :
    chaos (lns (fun _ => ∅ : Names.Sub ι XS) ∪ R) K (cR G ρ (fun _ => ∅) R) = chaos R K fun m => ∏ l ∈ R, dl G ρ l (m l) := by
  funext x
  rw [lns_empty, empty_union]
  refine sum_congr rfl fun m hm => ?_
  congr 1
  have hs := (mem_piAntidiag.1 hm).2
  rw [cR, lns_empty, sdiff_empty]
  split_ifs with h
  · rw [← prod_subset (subset_univ R) fun a _ ha => ?_]
    · refine prod_congr rfl fun a ha => ?_
      rw [← h] at ha
      rw [dl, if_neg (mem_filter.1 ha).2]
    · rw [show m a = 0 from by_contra fun h0 => ha (hs a h0), lc_zero, if_pos rfl]
  · obtain ⟨a, ha, h0⟩ : ∃ a ∈ R, m a = 0 := by
      by_contra hc
      refine h (Finset.ext fun a => ⟨fun h' => hs a (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨mem_univ _, fun h0 => hc ⟨a, h', h0⟩⟩⟩)
    exact (prod_eq_zero ha (by rw [dl, if_pos h0])).symm

lemma pi_rot_zero (U : Matrix ι ι ℝ) (y : ι → ℝ) : Pi (rot U fun _ => (0 : ℝ)) y = 0 := by simp [Pi, rot, avg]

lemma pi_rot_mul (U : Matrix ι ι ℝ) (c : ℝ) (g : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    Pi (rot U fun x => c * g x) y = c * Pi (rot U g) y := by
  simp only [Pi, rot, avg, ← mul_sum, mul_div_assoc]

lemma chaos_big (G : PLines ι Pt XS) (ρ : ℝ) {K : ℕ} {R : Finset ι} (h : K < R.card) :
    (chaos R K fun m => ∏ l ∈ R, dl G ρ l (m l)) = fun _ => 0 := by
  funext x
  refine sum_eq_zero fun m hm => mul_eq_zero_of_left (by_contra fun h0 => ?_) _
  have h1 : ∑ _a ∈ R, 1 ≤ ∑ a ∈ R, m a := sum_le_sum fun a ha =>
    Nat.one_le_iff_ne_zero.2 fun e => h0 (prod_eq_zero ha (by rw [dl, if_pos e]))
  rw [(mem_piAntidiag.1 hm).1, sum_const, smul_eq_mul, mul_one] at h1
  omega

lemma rowG_eq (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (r K : ℕ) (y : ι → ℝ) :
    rowG G U ρ r K y = GP G U ρ (fun _ => ∅) K (powersetCard r univ) y := by
  have := pi_rot_sum (powersetCard r (univ : Finset ι)) (fun _ => 1)
    (fun R => chaos R K fun m => ∏ l ∈ R, dl G ρ l (m l)) U y
  simp only [one_mul] at this
  simp only [rowG, GP, chaos_cR, this]

theorem GP_rows (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (r0 K : ℕ) (y : ι → ℝ) :
    GP G U ρ (fun _ => ∅) K ((univ \ lns (fun _ => ∅ : Names.Sub ι XS)).powerset.filter fun R => r0 ≤ R.card) y =
      ∑ r ∈ Icc r0 K, rowG G U ρ r K y := by
  simp only [rowG_eq, GP]
  rw [← sum_subset (s₁ := univ.filter fun R : Finset ι => R.card ∈ Icc r0 K) (fun R hR => ?_) fun R hR hR' => ?_,
    ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc r0 K) fun R hR => (mem_filter.1 hR).2]
  · refine sum_congr rfl fun r hr => sum_congr (Finset.ext fun R => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
  · simp only [lns_empty, sdiff_empty, mem_filter, mem_powerset, subset_univ, true_and]
    exact (mem_Icc.1 (mem_filter.1 hR).2).1
  · have h1 := (mem_filter.1 hR).2
    have h2 : K < R.card := by
      by_contra h; exact hR' (mem_filter.2 ⟨mem_univ _, mem_Icc.2 ⟨h1, by omega⟩⟩)
    rw [chaos_cR, chaos_big G ρ h2, pi_rot_zero]

theorem zero_rows (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) {ρ : ℝ} (hρ : ρ ≠ 0) {K : ℕ} (hK : 1 ≤ K)
    (y : ι → ℝ) : wick (projK (G.srcInd U ρ) ρ K) y = rowG G U ρ 1 K y + ∑ r ∈ Icc 2 K, rowG G U ρ r K y := by
  rw [zero_term G hU hρ, (zero_split G U ρ hK y).1, GP_rows, ← sum_Ioc_add_eq_sum_Icc hK, add_comm]
  rfl

lemma GS_smooth (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (S : Names.Sub ι XS) (K : ℕ) (y : ι → ℝ) :
    GS G U ρ S K y = ρ ^ K * GS G U 1 S K y := by
  rw [GS, GS, ← pi_rot_mul]
  congr 2
  funext x
  rw [chaos, chaos, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [← (mem_piAntidiag.1 hm).1, ← prod_pow_eq_pow_sum, ← mul_assoc, ← prod_mul_distrib]
  simp only [lc, one_pow, one_mul]

lemma GS_ne {G : PLines ι Pt 93} {D : ℕ} (hG : Geo8 G D) (hN : Norm4 G) {U : Matrix ι ι ℝ} {S : Names.Sub ι 93} {K : ℕ}
    {y : ι → ℝ} (h : GS G U 1 S K y ≠ 0) :
    (∀ l, Even (S l).card) ∧ (inc S).card ≤ 2 * K ∧ (S ∈ EvN G → 8 ≤ (inc S).card) := by
  obtain ⟨m, hm, h0⟩ : ∃ m ∈ piAntidiag (univ : Finset ι) K, ∏ a, lc G 1 a (S a) (m a) ≠ 0 := by
    by_contra hc
    refine h ?_
    have : (chaos univ K fun m => ∏ a, lc G 1 a (S a) (m a)) = fun _ => 0 :=
      funext fun x => sum_eq_zero fun m hm => mul_eq_zero_of_left (by_contra fun h0 => hc ⟨m, hm, h0⟩) _
    rw [GS, this, pi_rot_zero]
  have h1 : ∀ a, lc G 1 a (S a) (m a) ≠ 0 := fun a e => h0 (prod_eq_zero (mem_univ a) e)
  have he : ∀ l, Even (S l).card := fun l => Nat.not_odd_iff_even.1 fun ho => h1 l (lc_odd G 1 l ho _)
  refine ⟨he, ?_, fun hS => ?_⟩
  · rw [card_inc, ← (mem_piAntidiag.1 hm).1, mul_sum]
    exact (sum_le_sum fun a _ => lc_ne hN 1 a (h1 a)).trans (sum_le_sum_of_subset (subset_univ _))
  · have h2 : ∀ a ∈ lns S, 2 ≤ (S a).card := fun a ha => by
      have := card_pos.2 (mem_filter.1 ha).2
      obtain ⟨j, hj⟩ := he a
      omega
    obtain ⟨a, ha⟩ := lns_ne hS
    have h3 := lines_ge hG (mem_filter.1 (mem_of_mem_erase hS)).2 (fun a _ => he a) ha
    rw [card_erase_of_mem ha] at h3
    have h4 : ∑ _a ∈ lns S, 2 ≤ ∑ a ∈ lns S, (S a).card := sum_le_sum h2
    rw [sum_const, smul_eq_mul, ← card_inc] at h4
    have := h2 a ha
    omega

noncomputable def evenG (G : PLines ι Pt XS) (L : ℕ) : Finset (Names.Sub ι XS) :=
  univ.filter fun S => EvenS G S ∧ (∀ l, Even (S l).card) ∧ (inc S).card = 2 * L

lemma Z_big {G : PLines ι Pt 93} {D : ℕ} (hG : Geo8 G D) (hN : Norm4 G) (U : Matrix ι ι ℝ) (A : ι → Fin 93 → Bool)
    {L K : ℕ} (h : K < L) (y : ι → ℝ) : ∑ S ∈ evenG G L, chiS A S * GS G U 1 S K y = 0 :=
  sum_eq_zero fun S hS => mul_eq_zero_of_right _ (by_contra fun h0 => by
    have h1 := (GS_ne hG hN h0).2.1
    have h2 := (mem_filter.1 hS).2.2.2
    omega)

theorem gamma_rows {G : PLines ι Pt 93} {D : ℕ} (hG : Geo8 G D) (hN : Norm4 G) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    {ρ : ℝ} (hρ : ρ ≠ 0) (A : ι → Fin 93 → Bool) (K : ℕ) (y : ι → ℝ) :
    wick (projK (G.src U ρ A) ρ K - projK (G.srcInd U ρ) ρ K) y =
      ρ ^ K * ∑ L ∈ Icc 4 K, ∑ S ∈ evenG G L, chiS A S * GS G U 1 S K y := by
  rw [gamma_eq G hU hρ, sum_congr rfl fun S _ => by rw [GS_smooth, mul_left_comm], ← mul_sum]
  congr 1
  rw [← sum_subset (s₁ := univ.filter fun S : Names.Sub ι 93 =>
      (EvenS G S ∧ ∀ l, Even (S l).card) ∧ (inc S).card / 2 ∈ Icc 4 K) (fun S hS => ?_) fun S hS hS' => ?_,
    ← sum_fiberwise_of_maps_to (g := fun S : Names.Sub ι 93 => (inc S).card / 2) (t := Icc 4 K)
      fun S hS => (mem_filter.1 hS).2.2]
  · refine sum_congr rfl fun L hL => sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
    simp only [evenG, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨h.1.1.1, h.1.1.2, ?_⟩, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := even_inc G h.1.1.1
      have := h.2
      omega
    · have e : (inc S).card / 2 = L := by have := h.2.2; omega
      exact ⟨⟨⟨h.1, h.2.1⟩, e ▸ hL⟩, e⟩
  · obtain ⟨⟨h1, -⟩, h2⟩ := (mem_filter.1 hS).2
    refine mem_erase.2 ⟨fun e => ?_, mem_filter.2 ⟨mem_univ _, h1⟩⟩
    rw [e] at h2
    simp [inc] at h2
  · refine mul_eq_zero_of_right _ (by_contra fun h0 => hS' ?_)
    obtain ⟨h1, h2, h3⟩ := GS_ne hG hN h0
    have := h3 hS
    exact mem_filter.2 ⟨mem_univ _, ⟨(mem_filter.1 (mem_of_mem_erase hS)).2, h1⟩, mem_Icc.2 ⟨by omega, by omega⟩⟩

end MoulinTracked.Proof.Lines35.Gen
