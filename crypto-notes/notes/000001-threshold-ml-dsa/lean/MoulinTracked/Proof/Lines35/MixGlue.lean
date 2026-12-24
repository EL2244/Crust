import MoulinTracked.Proof.Lines35.LibNamesAsB
import MoulinTracked.Proof.Lines35.LibNamesL2C
import MoulinTracked.Proof.Lines35.MixPol
import MoulinTracked.Proof.Lines35.MixTab
open MoulinTracked.Proof.Signs35.Names

open Finset
open scoped Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Mix

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt]

lemma deg_le' {G : PLines ι Pt 93} {D : ℕ} (hG : Geo8 G D) {ρ : ℝ} {S : Names.Sub ι 93} (hS : EvenS G S) {m : ι → ℕ} {K : ℕ}
    (hm : m ∈ piAntidiag (univ : Finset ι) K) (h0 : ∀ a, lc G ρ a (S a) (m a) ≠ 0) (a : ι) : m a + (S a).card ≤ K := by
  have hK : ∑ b, m b = K := (mem_piAntidiag.1 hm).1
  by_cases ha : a ∈ lns S
  · have h1 : (fun b => if b ∈ lns S then m b else 0) ∈ piAntidiag (lns S) (∑ b ∈ lns S, m b) :=
      mem_piAntidiag.2 ⟨sum_congr rfl fun b hb => if_pos hb, fun b hb => by_contra fun h => hb (if_neg h)⟩
    have h2 := deg_le hG hS h1 (fun b hb => by
      rw [if_pos hb]
      intro e
      exact h0 b (by rw [e, lc_zero, if_neg (mem_filter.1 hb).2.ne_empty])) ha
    rw [if_pos ha] at h2
    exact h2.trans (hK ▸ sum_le_sum_of_subset (subset_univ _))
  · rw [S_empty ha, card_empty, add_zero, ← hK]
    exact single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ a)

theorem l1w_le {G : PLines ι Pt 93} {D : ℕ} (hG : Geo8 G D) (hN : Norm4 G) {ρ : ℝ} {T : Tab} {om : ι → Fin 93 → ℝ}
    (om0 : ∀ a x, 0 ≤ om a x) (hstep : ∀ L ≤ T.Lm, T.step L = true) (hbase : T.Base) (hcard : Fintype.card ι ≤ 675840)
    (hd : ∀ a k, 1 ≤ k → k ≤ 52 → |lc G ρ a ∅ k| * (at1 T.psi k / √(k ! : ℝ)) ≤ T.dR k)
    (he : ∀ a (E : Finset (Fin 93)) k, okK (cL E) (cH E) → (cL E + cH E) / 2 ≤ T.Lm → k + E.card ≤ 52 →
      |lc G ρ a E k| * (at1 T.psi k / √(k ! : ℝ)) ≤
        (∏ x ∈ E, om a x) * ((E.card - 1)‼ : ℕ) * (((T.en (cL E) (cH E)).getD k 0 : ℝ) / 2 ^ 200))
    {S : Names.Sub ι 93} (hS : EvenS G S) (hev : ∀ l, Even (S l).card) {L K : ℕ} (hL : (inc S).card = 2 * L) (hLm : L ≤ T.Lm)
    (hK : K ≤ 52) : l1w (fun k => at1 T.psi k) K (fun m => ∏ a, lc G ρ a (S a) (m a)) ≤
      T.vR L K * (∏ e ∈ inc S, om e.1 e.2) * ∏ l, (((S l).card - 1)‼ : ℕ) := by
  have ψ0 : ∀ k, (0 : ℝ) ≤ at1 T.psi k / √(k ! : ℝ) := fun k =>
    div_nonneg (by unfold at1 dy; positivity) (Real.sqrt_nonneg _)
  let f : ι → ℕ → ℝ := fun a k => if k + (S a).card ≤ 52 then |lc G ρ a (S a) k| * (at1 T.psi k / √(k ! : ℝ)) else 0
  have f0 : ∀ a k, 0 ≤ f a k := fun a k => by
    simp only [f]; split_ifs
    exacts [mul_nonneg (abs_nonneg _) (ψ0 k), le_rfl]
  have nn : ∀ a, NN (PowerSeries.mk (f a)) := fun a k => by rw [PowerSeries.coeff_mk]; exact f0 a k
  have h1 : l1w (fun k => at1 T.psi k) K (fun m => ∏ a, lc G ρ a (S a) (m a)) ≤
      ∑ m ∈ piAntidiag (univ : Finset ι) K, ∏ a, f a (m a) := sum_le_sum fun m hm => by
    by_cases h0 : ∀ a, lc G ρ a (S a) (m a) ≠ 0
    · rw [abs_prod, ← prod_mul_distrib]
      exact le_of_eq (prod_congr rfl fun a _ => (if_pos ((deg_le' hG hS hm h0 a).trans hK)).symm)
    · obtain ⟨a, ha⟩ := not_forall.1 h0
      have hz : ∏ a, lc G ρ a (S a) (m a) = 0 := prod_eq_zero (mem_univ a) (not_not.1 ha)
      show |∏ a, lc G ρ a (S a) (m a)| * _ ≤ _
      rw [hz, abs_zero, zero_mul]
      exact prod_nonneg fun b _ => f0 b _
  have hj : ∑ a ∈ lns S, (cL (S a) + cH (S a)) / 2 = L := by
    have : 2 * ∑ a ∈ lns S, (cL (S a) + cH (S a)) / 2 = 2 * L := by
      rw [← hL, card_inc, mul_sum]
      exact sum_congr rfl fun a _ => by rw [cL_cH]; exact Nat.two_mul_div_two_of_even (hev a)
    omega
  have hB : ∀ n ≤ 52, PowerSeries.coeff n (∏ a ∈ univ \ lns S, PowerSeries.mk (f a)) ≤ T.vR 0 n := fun n hn => by
    refine (prod_le_pow (G := 1 + PowerSeries.mk T.dR) (N := 52) _ nn (fun a ha k hk => ?_) n hn).trans
      (Tab.base_real hbase ((card_le_univ _).trans hcard) n hn)
    have e := S_empty (mem_sdiff.1 ha).2
    simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one, f, e, card_empty, add_zero, if_pos hk]
    split_ifs with h
    · subst h
      have : (0 : ℝ) ≤ T.dR 0 := by unfold Tab.dR; positivity
      rw [lc_zero, if_pos rfl, at1, hbase.1]
      simpa [dy] using this
    · rw [zero_add]; exact hd a k (by omega) hk
  have hT := table_le (j := fun x : ℕ × ℕ => (x.1 + x.2) / 2) (Tab.step_real hstep) nn (NN.prod _ nn) hB
    (kind := fun a => (cL (S a), cH (S a))) (ω := fun a => (∏ x ∈ S a, om a x) * (((S a).card - 1)‼ : ℕ))
    (fun a => mul_nonneg (prod_nonneg fun x _ => om0 a x) (Nat.cast_nonneg _)) (lns S) (fun a ha => ?_)
    (hj.trans_le hLm) K hK
  · rw [sum_pi_eq, ← prod_sdiff (subset_univ (lns S)), mul_comm] at h1
    refine h1.trans (hT.trans (le_of_eq ?_))
    rw [hj, prod_subset (subset_univ (lns S)) fun a _ ha => by rw [S_empty ha]; simp, prod_mul_distrib, prod_inc]
    push_cast
    ring
  have c1 := cL_cH (S a)
  have c2 := cL_le (S a)
  have c3 := card_pos.2 (mem_filter.1 ha).2
  obtain ⟨j, hj2⟩ := hev a
  refine ⟨by show 1 ≤ (cL (S a) + cH (S a)) / 2; omega, fun k _ => ?_⟩
  have w0 : (0 : ℝ) ≤ (∏ x ∈ S a, om a x) * (((S a).card - 1)‼ : ℕ) :=
    mul_nonneg (prod_nonneg fun x _ => om0 a x) (Nat.cast_nonneg _)
  have e0 : 0 ≤ T.eR (cL (S a), cH (S a)) k := by unfold Tab.eR; split_ifs <;> positivity
  rw [PowerSeries.coeff_mk]
  simp only [f]
  split_ifs with hk
  · by_cases h52 : 2 * cH (S a) + cL (S a) ≤ 52
    · have ok : okK (cL (S a)) (cH (S a)) = true := by
        simp only [okK, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]; omega
      rw [Tab.eR, if_pos ⟨by show cL (S a) < 5; omega, by show cH (S a) < 27; omega, ok⟩]
      exact he a (S a) k ok ((hj ▸ single_le_sum (f := fun a => (cL (S a) + cH (S a)) / 2) (fun _ _ => Nat.zero_le _) ha).trans hLm) hk
    · rw [lc_low hN ρ a (by rw [TH_card]; omega), abs_zero, zero_mul]
      exact mul_nonneg w0 e0
  · exact mul_nonneg w0 e0

end MoulinTracked.Proof.Lines35.Mix
