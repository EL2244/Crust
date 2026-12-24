import Glaze.Game.Statement.RimeKeysRuns
import Glaze.Game.Proof.Generated.Top
import Glaze.Game.Rate.Main
/-! # The parts give the claims on Rime's key generation -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical
open Finset hiding image
open Generated (guessed Checks)

theorem unforged_of (h₁ : Plants) (h₂ : Picks) (h₃ : Single) : Unforged := by
  intro Γ test tests C j n Qr runs _ U A ready one pos sub hj cnt B
  obtain ⟨a₁, c₁⟩ := h₁ Γ test tests C j n Qr runs A ready.row one (fun h => hj (sub h)) cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ test C j n Qr (runs j) _ ready.row.1 c₁
  obtain ⟨a₃, c₃⟩ := h₃ Γ test C j (guessed n) Qr U (redrawn test Γ.ρ) _ ready sub hj c₂
  refine ⟨a₁.trans ((add_comm ..).trans_le (add_le_add_right ?_ _)), c₃⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' pos]
  exact a₂.trans (mul_le_mul_of_nonneg_left a₃ (by positivity))

/-! ## The chance that a sample passes -/
variable {ρ : Row}
theorem even_rows (row : ρ ∈ rows) (e : ρ.T = ρ.N) : ρ ∈ rows.drop 8 := by
  rw [← List.take_append_drop 8 rows] at row
  exact (List.mem_append.1 row).resolve_left fun h => (by decide : ∀ ρ ∈ rows.take 8, ρ.T ≠ ρ.N) ρ h e
theorem share_piece (e : ρ.T = ρ.N) (T0 : 0 < ρ.T) (D1 : ρ.D = 1) (U : PieceSet ρ) : ∃ i, ∀ d : Deal ρ, (d.heldBy i).share univ i = d.piece U := by
  obtain ⟨i, hi⟩ := card_eq_one.1 (show #U.1ᶜ = 1 by rw [card_compl, U.2, Fintype.card_fin]; omega)
  have out (l) : l ∉ U.1 ↔ l = i := by rw [← mem_compl, hi, mem_singleton]
  refine ⟨i, fun d => ?_⟩
  rw [Deal.share, sum_eq_single U (fun V hV ne => ?_) (by simp [out])]
  · simp [← compl_eq_univ_sdiff, hi, D1, Deal.heldBy, (out i).2 rfl]
  · refine absurd (Subtype.ext (eq_of_subset_of_card_le (fun l hl => ?_) (U.2.trans V.2.symm).le)) ne
    exact by_contra fun c => (mem_filter.1 hV).2 ((out l).1 c ▸ hl)
/-- A deal passes only if each of its `N` pieces does. -/
theorem rate_le (h : ρ ∈ rows.drop 8) (l : List Rule) {R c : ℝ} (sound : (ρ.trier l).Sound R) (c0 : 0 < c) (le : R ≤ c ^ ρ.N) :
    1 / c ≤ passRate (tried ρ l) := by
  obtain ⟨e, T0, α, D1, -⟩ := Rate.rows_even ρ h
  have hS : #(univ : Finset (Party ρ)) = ρ.T := by rw [card_univ, Fintype.card_fin, e]
  have card : Fintype.card (PieceSet ρ) = ρ.N := by
    rw [Fintype.card_finset_len, Fintype.card_fin, e, Nat.choose_symm_of_eq_add (a := ρ.N - 1) (b := 1) (by omega), Nat.choose_one_right]
  have w : wide ρ.α = gauss₂ 7.2 1.475 := by simp [wide, α]
  have all : (deal ρ).toOuterMeasure {d | (ρ.trier l).pass d} ≤ (gauss₂ 7.2 1.475).toOuterMeasure {x | tried ρ l x} ^ ρ.N := by
    rw [← mean_ind, ← mean_ind, ← card, ← card_univ, ← prod_const, ← w]
    refine le_trans ?_ (Subgaussian.mean_pi_prod (fun _ : PieceSet ρ => wide ρ.α) fun _ x => ind (tried ρ l x)).le
    have : mean (Subgaussian.pi fun _ : PieceSet ρ => wide ρ.α) (fun y => ∏ V, ind (tried ρ l (y V))) =
        mean (deal ρ) fun d => ∏ V, ind (tried ρ l (d.piece V)) := by
      simp only [deal, mean_bind', mean_pure', mean_const, indep_eq_pi]
    rw [this]
    refine mean_mono _ fun d _ => ?_
    by_cases p : (ρ.trier l).pass d
    · refine (ind_le_one _).trans (prod_eq_one fun V _ => ind_pos ?_).ge
      obtain ⟨i, hi⟩ := share_piece e T0 D1 V
      simpa only [tried, Rate.cut_even h, hi, sub_zero] using p univ hS trivial i (mem_univ i)
    · rw [ind_neg p]; exact zero_le
  have fin : (gauss₂ 7.2 1.475).toOuterMeasure {x | tried ρ l x} ≠ ⊤ := by rw [← mean_ind]; exact mean_ind_ne_top _ _
  have real := ENNReal.toReal_mono (ENNReal.pow_ne_top fin) all
  rw [ENNReal.toReal_pow] at real
  have one := sound.rate
  have R1 := Witness.one_le_rate sound
  refine le_of_pow_le_pow_left₀ (n := ρ.N) (by omega) ENNReal.toReal_nonneg (le_trans ?_ real)
  rw [eq_one_div_of_mul_eq_one_left one, one_div_pow]
  exact one_div_le_one_div_of_le (by linarith) le
theorem passRates : PassRates := by
  intro ρ row e c hc
  have h := even_rows row e
  have zipped (l : List ℝ) (len : l.length = 4) : ∃ x ∈ (rows.drop 8).zip l, x.1 = ρ := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < l.length := len ▸ hi
    exact ⟨(_, l[i]), List.mem_iff_getElem.2 ⟨i, by simpa using ⟨hi, hi'⟩, List.getElem_zip⟩, rfl⟩
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨x, hx, rfl⟩ := zipped (rates.drop 8) rfl
    obtain ⟨R, le, sound⟩ := rateDealer x (List.mem_of_mem_drop (i := 8) (by rwa [List.zip, List.drop_zipWith])) fun _ => True
    refine rate_le h _ sound (by norm_num) (le.trans ?_)
    simp only [rows, rates, List.drop, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · obtain ⟨x, hx, rfl⟩ := zipped printedRates rfl
    obtain ⟨R, le, sound⟩ := (ratePrinted x hx).1
    refine rate_le h _ sound (by norm_num) (le.trans ?_)
    simp only [rows, printedRates, List.drop, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
theorem checks_pos {c : List Rule × ℝ} (hc : c ∈ checks ρ) : 0 < c.2 := by
  simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> norm_num

/-! ## All choices made -/
theorem checks_tried (row : ρ ∈ rows) (l L) : Checks (ρ.trier l L) (tried ρ l) := by
  rintro x ⟨r, hr, k⟩
  obtain ⟨hv, ω⟩ := (by decide +kernel : ∀ ρ ∈ rows, (0 < ρ.var₁ ∧ 0 < ρ.var₂) ∧ ρ.spare < 1) ρ row
  refine Rate.passes_of_clears ⟨by exact_mod_cast sub_pos.2 ω, fun x κ => ?_⟩ ?_
  · obtain ⟨d1, d2⟩ := Rate.dev_sq hv
    simp only [Row.checked, d1, d2, Row.spare]; push_cast; rfl
  change ρ.Clears _ (((ρ.printed x :: l.map (ρ.propose x)).find? (ρ.Clears x ·)).getD 0)
  rcases e : (ρ.printed x :: l.map (ρ.propose x)).find? (ρ.Clears x ·) with _ | κ
  · exact absurd (decide_eq_true k) (List.find?_eq_none.1 e _ hr)
  · have := List.find?_some e
    exact of_decide_eq_true this
theorem ready_of (row : ρ ∈ rows) (e : ρ.T = ρ.N) (l L) {Qa Qs q qM : ℕ} (a : Qa ≤ 2 ^ 72) (s : Qs ≤ 2 ^ 64)
    (cap : (guessed { Numbers.proved Qa Qs q qM with R := 1 }).total ≤ 2 ^ 180) :
    Ready { ρ.written L with Δ := ρ.trier l L } (tried ρ l) (guessed { Numbers.proved Qa Qs q qM with R := 1 }) := by
  obtain ⟨r, -, -, sp⟩ := written_specified row L (q := q + 2 ^ 30 * qM) (qM := qM) a s cap
  obtain ⟨f, c₁, c₂, c₃, c₄, c₅, -⟩ := sp.caps
  exact ⟨⟨row, e, fun S i x => congrFun₃ (Rate.cut_even (even_rows row e)) S i x⟩, checks_tried row l L, sp.rotation, sp.covers,
    ⟨f, c₁, c₂, c₃, c₄, c₅, le_rfl⟩, cap, rfl⟩
theorem closedKeys_of (h : Unforged) : ClosedKeys := by
  intro ρ row e c hc L Qa Qs q qM Γ n test a s cap C j Qr runs _ U A sub hj cnt B
  have rate := passRates ρ row e c hc
  have c0 := checks_pos hc
  have pos := (one_div_pos.2 c0).trans_le rate
  have := h Γ test _ C j n Qr runs U A (ready_of row e c.1 L a s cap) (fun _ => rfl) pos sub hj cnt
  refine ⟨this.1.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (inPrint_nonneg _ zero_le_one _ _)) _),
    fun o d a key => Law.calls_mono (this.2 o d a key) ?_⟩
  · rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right ((one_div_le pos c0).2 rate) (by positivity)
  · simp only [n, guessed, Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
/-- On each row with `T = N`, the written settings meet the premises at `2¹²⁸` oracle calls, `2⁸⁰` other moves and the caps. -/
theorem ready_met : ∀ ρ ∈ rows, ρ.T = ρ.N → ∀ c ∈ checks ρ, ∀ L,
    Ready { ρ.written L with Δ := ρ.trier c.1 L } (tried ρ c.1) (guessed { Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) with R := 1 }) ∧
    OneProgram (tried ρ c.1) (fun _ => tried ρ c.1) ∧ 0 < passRate (tried ρ c.1) := fun ρ row e c hc L =>
  ⟨ready_of row e c.1 L le_rfl le_rfl (by norm_num [guessed, Numbers.proved, Numbers.total]), fun _ => rfl,
    (one_div_pos.2 (checks_pos hc)).trans_le (passRates ρ row e c hc)⟩

set_option exponentiation.threshold 600 in
theorem figure : Figure := by
  intro n R R₀ Qr one hR cap qr qa
  have q : n.q + 2 ^ 5 * n.qM ≤ 2 ^ 128 := le_trans (by simp only [guessed, Numbers.total]; omega) cap
  unfold generationLoss
  replace q := (Nat.cast_le (α := ℝ)).2 q
  replace hR := (Nat.cast_le (α := ℝ)).2 hR
  replace cap := (Nat.cast_le (α := ℝ)).2 cap
  replace qr := (Nat.cast_le (α := ℝ)).2 qr
  replace qa := (Nat.cast_le (α := ℝ)).2 qa
  replace one := (Nat.cast_le (α := ℝ)).2 one
  push_cast at q hR cap qr qa one
  have pos : (0 : ℝ) ≤ n.q + 2 ^ 5 * n.qM := by positivity
  have q' : (n.q + 2 ^ 5 * n.qM : ℝ) ≤ 2 ^ 128 := by norm_num at q ⊢; exact q
  dsimp only
  generalize (n.q + 2 ^ 5 * n.qM : ℝ) = Q at *
  have root {a b : ℝ} {k : ℕ} (x : ℝ) (h : x * 10 = k) (ha : 0 ≤ a) (l : a ^ 10 ≤ 2 ^ k) (u : 2 ^ k ≤ b ^ 10) (hb : 0 ≤ b) :
      a ≤ (2 : ℝ) ^ x ∧ (2 : ℝ) ^ x ≤ b := by
    have e : ((2 : ℝ) ^ x) ^ 10 = 2 ^ k := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]; norm_num [h]
    exact ⟨le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (e ▸ l), le_of_pow_le_pow_left₀ (by norm_num) hb (e ▸ u)⟩
  have e₁ : (2 : ℝ) ^ (191.8 : ℝ) = 2 ^ 191 * 2 ^ (0.8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have e₂ : (2 : ℝ) ^ (130.7 : ℝ) = 2 ^ 130 * 2 ^ (0.7 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have e₃ : (2 : ℝ) ^ (63.4 : ℝ) = 2 ^ 63 * 2 ^ (0.4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; norm_num
  have b₁ := (root (a := 1.74) (b := 2) (k := 8) 0.8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have b₂ := (root (a := 1.62) (b := 2) (k := 7) 0.7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have b₃ := (root (a := 1) (b := 1.32) (k := 4) 0.4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have t₁ : ((guessed n).total : ℝ) / 2 ^ (191.8 : ℝ) ≤ 2 ^ 128 / (2 ^ 191 * 1.74) := by rw [e₁]; gcongr; exact cap.trans_eq (by norm_num)
  have t₂ : (Qr : ℝ) / 2 ^ (130.7 : ℝ) ≤ 2 ^ 64 / (2 ^ 130 * 1.62) := by rw [e₂]; gcongr; exact qr.trans_eq (by norm_num)
  have t₃ : (n.Qa : ℝ) / 2 ^ 162 ≤ 2 ^ 72 / 2 ^ 162 := by gcongr; exact qa.trans_eq (by norm_num)
  have t₄ : 8 * (R₀ : ℝ) * Q / 2 ^ 256 ≤ 8 * 2 ^ 55 * 2 ^ 128 / 2 ^ 256 := by gcongr; exact hR.trans_eq (by norm_num)
  have t₅ : 4 * Q ^ 2 / 2 ^ 512 ≤ 4 * (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have t₆ : (R : ℝ) / (2 ^ 63 * 1.32) ≤ R / 2 ^ (63.4 : ℝ) := by rw [e₃]; gcongr
  have t₇ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t₁ t₂) t₃) (show (0 : ℝ) ≤ 1.08 * R by positivity)
  refine (add_le_add (add_le_add t₄ t₅) t₇).trans (le_trans ?_ t₆)
  norm_num
  linarith

end Glaze.Game.RimeKeys
