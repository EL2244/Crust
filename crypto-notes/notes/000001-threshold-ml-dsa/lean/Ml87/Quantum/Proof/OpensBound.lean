import Ml87.Quantum.Proof.OpensRun
import Common.Prog
-- A copy of `Quantum.Proof.OpensBound` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The two inductions on the tree, and the bound at one value of the public data -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened
open Classical Common Common.Tell Finset Function Matrix
open scoped ENNReal
variable {Q α Z Y J K C : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K]
variable {G : Opening R Z Y J K C} {z : Z} {o : Q → Bool}

/-- The sum of the sizes of the steps that the caps leave. -/
def bud (K : Type) [Fintype K] (q d h : ℕ) : ℝ := 2 * (√(d * q) + h) / √(Fintype.card K)
theorem bud_nonneg (q d h : ℕ) : 0 ≤ bud K q d h := by unfold bud; positivity
theorem bs_eq (n : ℕ) : bs K n = 2 * √n / √(Fintype.card K) := by
  unfold bs; rw [Real.sqrt_div (Nat.cast_nonneg n), mul_div_assoc]
theorem bud_ask {q d h : ℕ} (hh : 1 ≤ h) : bud K q d (h - 1) + bs K 1 ≤ bud K q d h := by
  rw [bs_eq]; unfold bud; rw [← add_div, Nat.cast_sub hh]
  exact le_of_eq (by simp; ring)
theorem bud_layer {q d h n : ℕ} (hn : n ≤ q) (hd : 1 ≤ d) : bud K (q - n) (d - 1) h + bs K n ≤ bud K q d h := by
  rw [bs_eq]; unfold bud; rw [← add_div, Nat.cast_sub hn, Nat.cast_sub hd]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h1 : (0 : ℝ) ≤ d - 1 := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                  linarith
  have h2 : (0 : ℝ) ≤ q - n := by have : (n : ℝ) ≤ q := by exact_mod_cast hn
                                  linarith
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : √((d - 1) * (q - n)) + √n ≤ √((d : ℝ) * q) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.sqrt_mul h1]
    have a := Real.sq_sqrt h1; have b := Real.sq_sqrt h2; have c := Real.sq_sqrt h3
    nlinarith [sq_nonneg (√(d - 1) * √n - √(q - n))]
  push_cast; linarith
theorem tsum_combo {ρ : Type} {A B C D : ρ → ℝ≥0∞} {s : ρ → ℝ} {s₀ M : ℝ} (hM : 0 ≤ M) (h0 : ∀ r, 0 ≤ s r)
    (h : ∀ r, A r + B r ≤ C r + D r + .ofReal (s r / M)) (hs : ∀ F : Finset ρ, ∑ r ∈ F, s r ≤ s₀) :
    ∑' r, A r + ∑' r, B r ≤ ∑' r, C r + ∑' r, D r + .ofReal (s₀ / M) := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine (ENNReal.tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_add]
  refine add_le_add le_rfl ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => div_nonneg (h0 r) hM, ← sum_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hs F) hM)
theorem sum_app {B B' : Type} (O : (B → ℂ) →ₗ[ℂ] (B' → ℂ)) (Φ : Fam J K Y B) :
    ∑ T, app (fun _ => O) Φ T = fun w => O ((∑ T, Φ T) w) := by
  funext w; simp only [Finset.sum_apply, app, map_sum]

theorem bound (ot : Orth) (ad : Address) (kp : Keeps) (hG : G.Law) (b : Bool) (win : α → List Q → Prop)
    (t : Tree S (Bool × Q) (Flag R) α) : ∀ (q d h : ℕ) xs fit (Φ Φ' : Fam J K Y S.Basis) (u : ℝ),
    t.Caps (asks o) (fun f => Names G o (named G f) f) q d h → (ctx G xs fit).Ok → Split (ctx G xs fit) Φ →
    Good (ctx G xs fit) Φ' → bud K q d h ≤ u →
    real G z o b win t (∑ T, Φ T) xs + ideal G z o b (fun a xs => ¬ win a xs) t Φ' fit xs ≤
      real G z o b (fun a xs => ¬ win a xs) t (∑ T, Φ T) xs + ideal G z o b win t Φ' fit xs +
        .ofReal (slack (ctx G xs fit).ok u Φ Φ' / Fintype.card ((J → K) × Y)) := by
  have hM : (0 : ℝ) ≤ Fintype.card ((J → K) × Y) := Nat.cast_nonneg _
  induction t with
  | ret a =>
    intro q d h xs fit Φ Φ' u _ _ s _ hu
    have hu0 := (bud_nonneg q d h).trans hu
    obtain ⟨l1, l2⟩ := leaf ot (c := ctx G xs fit) (by simpa [Ctx.ok, ctx] using hG.2.1 xs) (Φ' := Φ') s hu0
    have p := div_nonneg (slack_nonneg (ok := (ctx G xs fit).ok) hu0 Φ Φ') hM
    by_cases w : win a xs <;> simp only [real, ideal, w, not_true, not_false_iff, if_true, if_false, add_zero, zero_add]
    · rw [← ENNReal.ofReal_add (div_nonneg (sq_nonneg' _) hM) p, ← add_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right l1 hM)
    · refine le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right l2 hM)) ?_
      rw [add_div]; exact ENNReal.ofReal_add_le
  | draw p k ih =>
    intro q d h xs fit Φ Φ' u hc ok s g hu
    simp only [real, ideal]
    rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← one_mul (ENNReal.ofReal _), ← p.tsum_coe, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← mul_add, ← mul_add, ← mul_add]
    by_cases hi : i ∈ p.support
    · exact mul_le_mul_right (ih i q d h xs fit Φ Φ' u (hc i hi) ok s g hu) _
    · rw [(p.apply_eq_zero_iff i).2 hi, zero_mul, zero_mul]
  | act m op k ih =>
    intro q d h xs fit Φ Φ' u hc ok s g hu
    have hu0 := (bud_nonneg q d h).trans hu
    simp only [real, ideal, ← tsum_fintype (L := SummationFilter.unconditional _)]
    refine tsum_combo hM (fun i => slack_nonneg hu0 _ _) (fun i => ?_) fun F =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun i _ _ => slack_nonneg hu0 _ _).trans (act_slack hc.1 Φ Φ' hu0)
    have := ih i q d h xs fit (app (fun _ => (op i).mulVecLin) Φ) _ u (hc.2 i) ok
      (((kp Y J K C _ _ _ Φ ok).2.1 _).1 s) (((kp Y J K C _ _ _ Φ' ok).2.1 (op i).mulVecLin).2 g) hu
    rw [sum_app] at this
    simp only [tsum_fintype]
    exact this
  | layer l f k ih =>
    intro q d h xs fit Φ Φ' u hc ok s g hu
    obtain ⟨hf, hl, hd, hc⟩ := hc
    have hb := bud_layer (K := K) (h := h) hl hd
    have hu' : bud K (q - l.card) (d - 1) h ≤ u - bs K l.card := by linarith
    obtain ⟨a1, -, a3⟩ := layer_keeps l kp ok (valued (z := z) hf) Φ
    have := ih _ _ h xs fit _ _ _ hc ok (a1 s) ((layer_keeps l kp ok (valued (z := z) hf) Φ').2.1 g) hu'
    rw [a3] at this
    refine this.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hM)))
    have e := (layer_agg l ad kp ok (valued (z := z) hf) s g).slack_le (bs_nonneg _) ((bud_nonneg _ _ _).trans hu')
    rwa [sub_add_cancel] at e
  | ask c k ih =>
    intro q d h xs fit Φ Φ' u hc ok s g hu
    have hu0 := (bud_nonneg q d h).trans hu
    by_cases a : asks o c = true
    · simp only [real, ideal, a, if_true]
      have h1 : 1 ≤ h := by simpa [a] using hc.1
      have hu' : bud K q d (h - 1) ≤ u - bs K 1 := by have := bud_ask (K := K) (q := q) (d := d) h1; linarith
      have hu1 := (bud_nonneg _ _ _).trans hu'
      refine tsum_combo hM (fun r => slack_nonneg hu1 _ _) (fun r => ?_) fun F => by
        have := ask_slack (z := z) ad ok c.2 s g hu1 F
        rwa [sub_add_cancel] at this
      obtain ⟨a1, -, a3⟩ := ask_keeps (z := z) kp ok c.2 r Φ
      have := ih r q d (h - 1) xs fit _ _ _ (by simpa [a] using hc.2 r) ok (a1 s) ((ask_keeps (z := z) kp ok c.2 r Φ').2.1 g) hu'
      rw [a3] at this
      exact this
    · simp only [real, ideal, a, Bool.false_eq_true, if_false]
      refine tsum_combo hM (fun r => slack_nonneg hu0 _ _) (fun r => ?_) fun F =>
        show_sum ot ok (sa G z b xs c.2) (fun r => ctx G (c.2 :: xs) fun w => fit w ∧ sa G z b xs c.2 w = r) _ _
          (hG.1 c.2 xs) (hG.2.2.2.1 c.2 xs) (fun _ => ⟨rfl, rfl⟩) s g.1 hu0 F
      obtain ⟨a1, -, a3⟩ := (kp Y J K C _ S.Basis _ Φ ok).2.2 _ _ (next (z := z) hG b c.2 r)
      have := ih r q d h _ _ _ _ u (by simpa [a] using hc.2 r) (next_ok hG ok b c.2 r) (a1 s)
        (((kp Y J K C _ S.Basis _ Φ' ok).2.2 _ _ (next (z := z) hG b c.2 r)).2.1 g) hu
      rw [a3] at this
      exact this
end Quantum.Opened
