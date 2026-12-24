import MoulinTracked.Proof.Lines35.LibF0C
import MoulinTracked.Proof.Lines35.LibNamesL2B
import MoulinTracked.Proof.Signs.MhA

open MeasureTheory Matrix Finset
open scoped BigOperators Classical NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

lemma lns_ne {G : PLines ι Pt XS} {S : Sub ι XS} (h : S ∈ EvN G) : (lns S).Nonempty := by
  by_contra hc
  exact (mem_erase.1 h).1 (funext fun a => S_empty fun ha => hc ⟨a, ha⟩)

theorem gamma_sum (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ρ : ℝ) {p K : ℕ} (hp : 1 ≤ p)
    {dm B μ : ℕ → ℝ} (hd : LineLe G ρ K dm) (hB : OneLe U p K B) (hB0 : ∀ r, 0 ≤ B r) (hBm : Monotone B)
    (hμ : ∀ r, 0 < μ r) (h1 : ∑ r ∈ range (K + 1), μ r ≤ 1) (φ : ℕ → ℝ) (hφ : ∀ L, 0 ≤ φ L) :
    ∑ S ∈ EvN G, φ ((inc S).card / 2) * nrm (γ ι) p (GS G U ρ S K) ^ 2 ≤
      ∑ L ∈ Icc 1 (Fintype.card ι * XS), φ L * ∑ r ∈ range (K + 1), ∑ K1 ∈ range (K + 1),
        ((Fintype.card ι).choose r : ℝ) ^ 2 / μ r * B (min L K1 + r) * Zd G ρ (2 * L) K1 * aRK dm r (K - K1) := by
  have hev : ∀ S ∈ EvN G, (inc S).card = 2 * ((inc S).card / 2) := fun S hS =>
    (Nat.two_mul_div_two_of_even (even_inc G (mem_filter.1 (mem_erase.1 hS).2).2)).symm
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 (Fintype.card ι * XS)) (g := fun S => (inc S).card / 2) fun S hS => ?_]
  · refine sum_le_sum fun L _ => ?_
    have h2 : ∀ S ∈ (EvN G).filter (fun S => (inc S).card / 2 = L),
        φ ((inc S).card / 2) * nrm (γ ι) p (GS G U ρ S K) ^ 2 ≤ φ L * ∑ r ∈ range (K + 1), ∑ K1 ∈ range (K + 1),
          ((Fintype.card ι).choose r : ℝ) ^ 2 / μ r * B (min L K1 + r) * wS G ρ S K1 * aRK dm r (K - K1) := by
      intro S hS
      obtain ⟨hS, hL⟩ := mem_filter.1 hS
      rw [hL]
      exact mul_le_mul_of_nonneg_left (GS_sq_le G hU ρ hp hd hB hB0 hBm hμ h1 (lns_ne hS) (hL ▸ hev S hS)) (hφ L)
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum, sum_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (hφ L)
    rw [sum_comm]
    refine sum_le_sum fun K1 _ => ?_
    rw [← sum_mul, ← mul_sum]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (div_nonneg (sq_nonneg _) (hμ r).le) (hB0 _))) (aRK_nonneg _ _ _)
    refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => wS_nonneg G ρ S K1
    obtain ⟨hS, hL⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_erase.1 hS).2).2, hL ▸ hev S hS⟩
  · obtain ⟨a, ha⟩ := lns_ne hS
    obtain ⟨x, hx⟩ := (mem_filter.1 ha).2
    have h3 := card_pos.2 ⟨_, (mem_inc (S := S)).2 hx⟩
    have h4 : (inc S).card ≤ Fintype.card ι * XS := (card_le_univ _).trans (by simp)
    have := hev S hS
    exact mem_Icc.2 ⟨by omega, by omega⟩

lemma lns_empty : lns (fun _ => ∅ : Sub ι XS) = ∅ := by simp [lns]

lemma cv_empty (G : PLines ι Pt XS) (ρ : ℝ) (dm : ℕ → ℝ) (r K : ℕ) : cv G ρ (fun _ => ∅) dm r K = aRK dm r K := by
  rw [cv, sum_eq_single 0]
  · simp [wS, lns_empty]
  · intro K1 _ h; simp [wS, lns_empty, piAntidiag_empty_of_ne_zero h]
  · simp

lemma chaos_single (G : PLines ι Pt XS) (ρ : ℝ) {K : ℕ} (hK : 1 ≤ K) (a : ι) (x : ι → ℝ) :
    chaos (lns (fun _ => ∅ : Sub ι XS) ∪ {a}) K (cR G ρ (fun _ => ∅) {a}) x = lc G ρ a ∅ K * h K (x a) := by
  have e : piAntidiag ({a} : Finset ι) K = {Pi.single a K} := by
    ext m
    simp only [mem_piAntidiag, sum_singleton, mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ => funext fun b => ?_, fun h => ⟨by simp [h], fun b hb => ?_⟩⟩
    · by_cases hb : b = a
      · subst hb; simp [h1]
      · rw [Pi.single_eq_of_ne hb]; exact by_contra fun h => hb (h2 b h)
    · by_contra hne; exact hb (by rw [h, Pi.single_eq_of_ne hne])
  rw [lns_empty, empty_union, chaos, e, sum_singleton, cR, if_pos, Hm,
    prod_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb, lc_zero]) (by simp),
    prod_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb, h_zero]) (by simp), Pi.single_eq_same]
  ext b
  by_cases hb : b = a
  · subst hb; simp [lns_empty]; omega
  · simp [Pi.single_eq_of_ne hb, hb]

lemma zero_split (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) {K : ℕ} (hK : 1 ≤ K) (y : ι → ℝ) :
    GS G U ρ (fun _ => ∅) K y =
      GP G U ρ (fun _ => ∅) K ((univ \ lns (fun _ => ∅ : Sub ι XS)).powerset.filter fun R => 1 ≤ R.card) y ∧
    GS G U ρ (fun _ => ∅) K y = F1 (fun a k => lc G ρ a ∅ k) U K y +
      GP G U ρ (fun _ => ∅) K ((univ \ lns (fun _ => ∅ : Sub ι XS)).powerset.filter fun R => 2 ≤ R.card) y := by
  have h1 : GS G U ρ (fun _ => ∅) K y =
      GP G U ρ (fun _ => ∅) K ((univ \ lns (fun _ => ∅ : Sub ι XS)).powerset.filter fun R => 1 ≤ R.card) y := by
    rw [GS_eq, GP, GP]
    refine (sum_subset (filter_subset _ _) fun R hR hR' => ?_).symm
    have : R = ∅ := card_eq_zero.1 (by by_contra h; exact hR' (mem_filter.2 ⟨hR, by omega⟩))
    subst this
    simp [Pi, rot, avg, chaos, lns_empty, piAntidiag_empty_of_ne_zero (show K ≠ 0 by omega)]
  refine ⟨h1, ?_⟩
  rw [h1, GP, GP, ← sum_filter_add_sum_filter_not _ (fun R : Finset ι => R.card = 1), filter_filter, filter_filter]
  congr 1
  · have e : ((univ \ lns (fun _ => ∅ : Sub ι XS)).powerset.filter fun R => 1 ≤ R.card ∧ R.card = 1) =
        univ.image fun a => ({a} : Finset ι) := by
      ext R
      simp only [lns_empty, sdiff_empty, mem_filter, mem_powerset, subset_univ, true_and, mem_image, mem_univ]
      exact ⟨fun h => (card_eq_one.1 h.2).imp fun a ha => ha.symm, fun ⟨a, ha⟩ => by rw [← ha]; simp⟩
    rw [e, sum_image fun a _ b _ h => singleton_injective h, F1, pi_rot_sum univ (fun a => lc G ρ a ∅ K)
      (fun a x => h K (x a))]
    refine sum_congr rfl fun a _ => ?_
    rw [funext (chaos_single G ρ hK a)]
    simp only [Pi, rot, avg, ← mul_sum, mul_div_assoc]
  · exact sum_congr (filter_congr fun R _ => by omega) fun _ _ => rfl

theorem zero_le (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (ρ : ℝ) {p K r0 : ℕ} (hp : 1 ≤ p)
    {dm B : ℕ → ℝ} (hd : LineLe G ρ K dm) (hB : OneLe U p K B) (hB0 : ∀ r, 0 ≤ B r) (hr : 1 ≤ r0) :
    nrm (γ ι) p (GP G U ρ (fun _ => ∅) K ((univ \ lns (fun _ => ∅ : Sub ι XS)).powerset.filter fun R => r0 ≤ R.card)) ≤
      ∑ r ∈ Icc r0 K, ((Fintype.card ι).choose r : ℝ) * √(aRK dm r K * B r) := by
  have h := GP_le G hU ρ (fun _ => ∅) hp hd hB hB0 (Or.inr hr)
  simpa only [cv_empty, lns_empty, card_empty, zero_add] using h

lemma zero_sub (G : PLines ι Pt XS) {U : Matrix ι ι ℝ} (hU : Flat U) {ρ : ℝ} (hρ : ρ ≠ 0) {K : ℕ} (hK : 1 ≤ K)
    {db : ℕ → ℝ} (hdb : (Fintype.card ι : ℝ) * db K = ∑ a, lc G ρ a ∅ K) :
    wick (projK (G.srcInd U ρ) ρ K - FP db U 1 K) =
      GP G U ρ (fun _ => ∅) K ((univ \ lns (fun _ => ∅ : Sub ι XS)).powerset.filter fun R => 2 ≤ R.card) := by
  funext y
  rw [(wickS0 ι).sub, zero_term G hU.orth hρ, (zero_split G U ρ hK y).2, F1_eq hU, ← (l2S0 ι).FrK_eq db U 1 K hU.orth]
  by_cases hc : (Fintype.card ι : ℝ) = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hc)
    rw [herm_closed, herm_closed]; simp
  · rw [FrK_congr (d' := db) (by rw [← hdb]; field_simp)]; ring

theorem zeroL2 (G : PLines ι Pt XS) : ZeroL2 G := by
  intro U ρ K b dm db hU hρ hK hb hd
  refine ⟨?_, fun hdb => ?_⟩
  · rw [← nrm2_sq, Real.sqrt_sq (nrm_nonneg _ _), zero_term G hU.orth hρ, funext fun y => (zero_split G U ρ hK y).1]
    exact zero_le G hU.orth ρ (by norm_num) hd (oneLe_two hU.orth hb) hb.nonneg le_rfl
  · rw [← nrm2_sq, Real.sqrt_sq (nrm_nonneg _ _), zero_sub G hU hρ hK hdb]
    exact zero_le G hU.orth ρ (by norm_num) hd (oneLe_two hU.orth hb) hb.nonneg (by norm_num)

lemma deg_le {G : PLines ι Pt XS} {D : ℕ} (hG : Geo8 G D) {S : Sub ι XS} (hS : EvenS G S) {m : ι → ℕ} {K : ℕ}
    (hm : m ∈ piAntidiag (lns S) K) (h1 : ∀ a ∈ lns S, m a ≠ 0) {a : ι} (ha : a ∈ lns S) : m a + (S a).card ≤ K := by
  have hex : ∀ x ∈ S a, ∃ b ∈ (lns S).erase a, G.pt b x = G.pt a x := by
    intro x hx
    have he := hS (G.pt a x)
    have hin : (a, x) ∈ (inc S).filter fun e => G.pt e.1 e.2 = G.pt a x := mem_filter.2 ⟨mem_inc.2 hx, rfl⟩
    have h2 : 1 < ((inc S).filter fun e => G.pt e.1 e.2 = G.pt a x).card := by
      have := card_pos.2 ⟨_, hin⟩; obtain ⟨j, hj⟩ := he; omega
    obtain ⟨⟨b, y⟩, hb, hne⟩ := exists_mem_ne h2 (a, x)
    obtain ⟨b1, b2⟩ := mem_filter.1 hb
    obtain rfl : y = x := hG.pos _ _ _ _ b2
    exact ⟨b, mem_erase.2 ⟨fun h => hne (by rw [h]), mem_filter.2 ⟨mem_univ _, y, mem_inc.1 b1⟩⟩, b2⟩
  have : Nonempty ι := ⟨a⟩
  choose! g hg1 hg2 using hex
  have hc : (S a).card ≤ ((lns S).erase a).card := card_le_card_of_injOn g hg1 fun x hx x' hx' h => by
    by_contra hne
    exact (mem_erase.1 (hg1 x hx)).1 (hG.once _ _ x x' hne (hg2 x hx) (h ▸ hg2 x' hx'))
  have hs : ((lns S).erase a).card ≤ ∑ b ∈ (lns S).erase a, m b := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun b hb => Nat.one_le_iff_ne_zero.2 (h1 b (mem_erase.1 hb).2)
  have := add_sum_erase _ m ha
  have hK : ∑ b ∈ lns S, m b = K := (mem_piAntidiag.1 hm).1
  omega

end MoulinTracked.Proof.Signs35.Names
