import MoulinTracked.Proof.Lines35.Expand
import MoulinTracked.Proof.Lines35.Hasse
import MoulinTracked.Proof.Lines35.LibNamesHpA
import MoulinTracked.Proof.Lines35.LowDefs
import MoulinTracked.Proof.Lines35.MixCoef
import MoulinTracked.Proof.Lines35.MixEnt
import MoulinTracked.Proof.Lines35.MixGlue
import MoulinTracked.Proof.Lines35.MixLam
import MoulinTracked.Proof.Lines35.MixS1
import MoulinTracked.Proof.Lines35.MixS2
open MoulinTracked.Proof.Signs35.Names

open MeasureTheory Finset
open scoped Classical Nat NNReal

namespace MoulinTracked.Proof.Lines35.Mix

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

lemma card_H : Fintype.card (Fin H) = 675840 := Fintype.card_fin _

lemma four_V (h : FourColumns) : Four V (1650 / 675840) := fun i j k l h1 h2 h3 h4 h5 h6 => by
  have e : ∀ c, V c i * V c j * (V c k * V c l) = ((U c i * U c j * U c k * U c l : ℤ) : ℝ) / 675840 ^ 2 := fun c => by
    have : √(H : ℝ) * √(H : ℝ) = 675840 := by rw [Real.mul_self_sqrt (by positivity)]; norm_num
    simp only [V, div_mul_div_comm, this]
    push_cast; ring
  have h' : |((∑ c, U c i * U c j * U c k * U c l : ℤ) : ℝ)| ≤ 1650 := by exact_mod_cast h i j k l h1 h2 h3 h4 h5 h6
  rw [sum_congr rfl fun c _ => e c, ← sum_div, ← Int.cast_sum, abs_div, card_H, abs_of_pos (by positivity : (0 : ℝ) < 675840 ^ 2)]
  exact (div_le_div_of_nonneg_right h' (by positivity)).trans_eq (by norm_num)

lemma weight_nn : ∀ t < 3, ∀ k < 93, 0 ≤ weight t k := by decide +kernel

lemma omE_nn (l : Fin H) (k : Fin 93) : 0 ≤ omE √(65 / 6422) l k := by
  unfold omE
  split_ifs
  · positivity
  · have : (0 : ℝ) ≤ weight (lineType l) k := by
      exact_mod_cast weight_nn _ (type_eq l ▸ Nat.lt_succ_of_le (PRO_kind l)) k k.2
    positivity

lemma oL_eq (l : Fin H) (E : Finset (Fin 93)) :
    ∏ x ∈ E, oL lines l x = (∏ x ∈ E, omE √(65 / 6422) l x) ^ 2 * (6422 / 65) ^ cL E := by
  have : ∀ x, oL lines l x = omE √(65 / 6422) l x ^ 2 * if x.val < 4 then 6422 / 65 else 1 := fun x => by
    unfold oL omE
    split_ifs with h
    · rw [Real.sq_sqrt (by norm_num)]; norm_num
    · rw [div_pow, Real.sq_sqrt (by norm_num), mul_one]; simp [lines, h]
  simp only [this]
  rw [prod_mul_distrib, prod_pow, prod_ite, prod_const, prod_const_one, mul_one]
  rfl

lemma root_le {c ψ b : ℝ} {k : ℕ} (hb : 0 ≤ b) (h : c ^ 2 * ψ ^ 2 ≤ k ! * b ^ 2) : |c| * (ψ / √(k ! : ℝ)) ≤ b := by
  refine (abs_le_of_sq_le_sq' ?_ hb).2
  rw [mul_pow, sq_abs, div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀' (by positivity)]
  exact h

lemma dress_le {T : Tab} (hd : DressQ T) (a : Fin H) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 52) :
    |lc lines rho a ∅ k| * (at1 T.psi k / √(k ! : ℝ)) ≤ T.dR k := by
  have h3 := qc (hd k (Nat.lt_succ_of_le h2) h1)
  have h4 : LineLe lines rho 52 dm := lines_eq ▸ lineLe rho_sq le_rfl
  have h5 := pow_le_pow_left₀ (abs_nonneg _) (h4.le a k h1 h2) 2
  have d0 : (0 : ℝ) ≤ Tab.dq k := by exact_mod_cast Tab.c_d.2.2.2.2.1 k (Nat.lt_succ_of_le h2)
  rw [sq_abs, dm, Real.sq_sqrt d0] at h5
  push_cast at h3
  exact root_le (by unfold Mix.Tab.dR; positivity) ((mul_le_mul_of_nonneg_right h5 (sq_nonneg _)).trans h3)

lemma coef_le {T : Tab} (hc : ∀ i < 5, CoefQ T i) (a : Fin H) (E : Finset (Fin 93)) (k : ℕ) (ok : okK (cL E) (cH E) = true)
    (hj : (cL E + cH E) / 2 ≤ T.Lm) (hk : k + E.card ≤ 52) : |lc lines rho a E k| * (at1 T.psi k / √(k ! : ℝ)) ≤
      (∏ x ∈ E, omE √(65 / 6422) a x) * ((E.card - 1)‼ : ℕ) * (((T.en (cL E) (cH E)).getD k 0 : ℝ) / 2 ^ 200) := by
  have c1 := cL_cH E
  have c2 := cL_le E
  have ok' := ok
  simp only [okK, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at ok'
  have h3 := qc (hc (cL E) (by omega) (cH E) (by omega) ok hj k (by omega))
  have h4 : lc lines rho a E k ^ 2 ≤ (∏ x ∈ E, oL lines a x) * (Tab.mu (cL E) (cH E) k : ℝ) :=
    lines_eq ▸ lc_mu rho_sq a E ok'.1.1 ok'.2 (by omega)
  have o0 : 0 ≤ ∏ x ∈ E, omE √(65 / 6422) a x := prod_nonneg fun x _ => omE_nn a x
  rw [oL_eq] at h4
  rw [c1] at h3
  push_cast at h3
  refine root_le (by positivity) ((mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans ?_)
  exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left h3
    (sq_nonneg (∏ x ∈ E, omE √(65 / 6422) a x))).trans_eq (by ring))

lemma mem_evenG {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {G : PLines ι Pt 93} {L : ℕ}
    {S : Names.Sub ι 93} (h : S ∈ Gen.evenG G L) : EvenS G S ∧ (∀ l, Even (S l).card) ∧ (inc S).card = 2 * L :=
  (mem_filter.1 h).2

attribute [local irreducible] evenSub Gen.evenG

def DegLe (L p K : ℕ) (Y : ℝ) : Prop :=
  ∀ S ∈ evenSub L, nrm (γ (Fin H)) p (GS lines V rho S K) ≤ Y * om √(65 / 6422) S * nt S

lemma deg_of {T : Tab} (hstep : ∀ L ≤ T.Lm, T.step L = true) (hbase : T.Base) (hc : ∀ i < 5, CoefQ T i) (hd : DressQ T)
    {L K p : ℕ} (hL : L ≤ T.Lm) (hK : K ≤ 52) {Lam : ℚ} (c : ChaosLe V p K (fun k => at1 T.psi k) Lam) :
    DegLe L p K (Lam * T.vQ L K : ℚ) := fun S hS => by
  have hv : ((Lam * T.vQ L K : ℚ) : ℝ) = Lam * T.vR L K := by simp only [Tab.vQ, Tab.vR]; push_cast; rfl
  rw [evenSub_eq] at hS
  obtain ⟨h1, h2, h3⟩ := mem_evenG hS
  have s := mul_le_mul_of_nonneg_left
    (l1w_le geo norm4 omE_nn hstep hbase card_H.le (dress_le hd) (coef_le hc) h1 h2 h3 hL hK) c.1
  rw [Nat.cast_prod] at s
  rw [hv, mul_assoc, mul_assoc, ← mul_assoc (T.vR L K), om, nt]
  exact (c.2 _).trans s

lemma ChaosLe.congr {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ} {p K : ℕ} {ψ ψ' : ℕ → ℝ} {Lam : ℝ}
    (c : ChaosLe U p K ψ Lam) (h : ∀ k ≤ K, ψ k = ψ' k) : ChaosLe U p K ψ' Lam :=
  ⟨c.1, fun a => (c.2 a).trans_eq (congrArg _ (sum_congr rfl fun m hm => congrArg _ (prod_congr rfl fun i _ => by
    rw [h _ ((mem_piAntidiag.1 hm).1 ▸ single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i))])))⟩

lemma exp_ok : ∀ p ∈ [4, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48], Even p ∧ p ≠ 0 := by decide

lemma deg_bound (h4 : FourColumns) {e : ℕ × ℕ × ℕ × ℕ × ℕ} (he : EntQ e) {i : ℕ} (hi : i < 25) :
    DegLe e.1 e.2.1 (2 * (i + 2)) (term e.1 e.2.1 e.2.2.1 i) := by
  obtain ⟨h1, h2, h3, h5, -⟩ := he
  have hp := exp_ok _ h2
  have hK : 2 * (i + 2) ≤ 52 := by omega
  unfold term
  split_ifs with hJ
  · have hL : LamOK (Fintype.card (Fin H)) (i + 2) e.2.1 (at1 ((la e.2.1).getD i []) 3) := by
      rw [card_H]; exact lam1_ok (la_ok h2 i hi)
    exact deg_of step1 base1 coef1 dress1 (h3 (by omega)) hK
      ((chaos_l1 V_flat hp.1 hp.2 hL).congr fun k hk => by rw [psi_one k (by omega)]; simp)
  · have hL : PolOK (Fintype.card (Fin H)) (i + 2) e.2.1 (1650 / 675840) ((3 / 2 : ℚ) : ℝ) (at1 ((lb e.2.1).getD i []) 1) := by
      rw [card_H]; exact lam2_ok (by norm_num) (lb_ok (h5 (by omega)) i hi)
    exact deg_of step2 base2 coef2 dress2 h1 hK (chaos_polar V_flat (by norm_num) (four_V h4) (by omega) hp.1 hp.2 hL
      fun k hk => psi_ok (by norm_num) (psi_chk k (by omega)))

lemma lowG_eq (S : Names.Sub (Fin H) 93) : lowG S = fun y => ∑ i ∈ range 25, GS lines V rho S (2 * (i + 2)) y := by
  funext y
  rw [lowG, show evens 4 52 = (range 25).image fun i => 2 * (i + 2) by decide, sum_image fun a _ b _ h => by simpa using h]
  exact sum_congr rfl fun i _ => (Gen.GS_smooth lines V rho S _ y).symm

lemma omnt_nn (S : Names.Sub (Fin H) 93) : 0 ≤ om √(65 / 6422) S * nt S :=
  mul_nonneg (prod_nonneg fun _ _ => omE_nn _ _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)

lemma mix_of {L p : ℕ} (hp : p ≠ 0) {b : ℕ → ℝ} {Y : ℝ} (h : ∀ i < 25, DegLe L p (2 * (i + 2)) (b i))
    (hY : ∑ i ∈ range 25, b i ≤ Y) : MixBound √(65 / 6422) L p Y := fun S hS => by
  rw [lowG_eq, mul_assoc]
  refine (L4P.nrm_sum_le _ _ (Nat.one_le_iff_ne_zero.2 hp) _ _ fun i _ => mem_GS lines V_flat.orth rho S _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hY (omnt_nn S)))
  rw [sum_mul]
  exact sum_le_sum fun i hi => (h i (mem_range.1 hi) S hS).trans_eq (mul_assoc _ _ _)

theorem bound_of (h4 : FourColumns) : ∀ e ∈ tab, MixBound √(65 / 6422) e.1 e.2.1 (e.2.2.1 / 2 ^ e.2.2.2) := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  have hq := ent_ok e he
  have h5 := qc hq.2.2.2.2
  rw [dy] at h5
  push_cast at h5
  exact mix_of (exp_ok _ hq.2.1).2 (fun i hi => deg_bound h4 hq hi) h5

theorem bound : ∀ e ∈ tab, MixBound √(65 / 6422) e.1 e.2.1 (e.2.2.1 / 2 ^ e.2.2.2) := bound_of fourColumns

end MoulinTracked.Proof.Lines35.Mix
