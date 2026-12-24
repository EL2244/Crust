import Ml87.Glaze.JointTest.Proof.Store
import Ml87.Glaze.Groups.Proof.Argument.Pens
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.HidesTrials` for keys on small groups.
/-! # Trials on the transcript are fresh trials with a log -/
noncomputable section
namespace Glaze.Game.Joined.Argument.Hiding
open Common hiding Vec
open Function Classical Matrix
open scoped ENNReal
variable {Γ : Setting}

/-- The matrices of dropped trials, under the residues of their masks. -/
abbrev Log := (Fin 70 → Score) → Option Wide
def logged (a : Fin 257 → ℤ) : (left count : ℕ) → Log → PMF (Option Trial × Log)
  | 0, _, L => .pure (none, L)
  | left + 1, count, L => testMask.bind fun y => testMatrix.bind fun G => (keeps y (y + G *ᵥ a)).bind fun k =>
      if k then .pure (some (count, G, y + G *ᵥ a), L) else logged a left (count + 1) (update L (fun j => y j) (some G))
attribute [local irreducible] testMask testMatrix keeps held
theorem mean_trials (a : Fin 257 → ℤ) (left count : ℕ) (φ : Option Trial → ℝ≥0∞) : mean (trials (realTrial a) (left + 1) count) φ =
    mean testMask fun y => mean testMatrix fun G => mean (keeps y (y + G *ᵥ a)) fun k =>
      if k then φ (some (count, G, y + G *ᵥ a)) else mean (trials (realTrial a) left (count + 1)) φ := by
  rw [trials, mean_bind', realTrial]
  simp only [mean_bind', mean_pure']
  refine mean_congr _ fun y _ => mean_congr _ fun G _ => mean_congr _ fun k _ => ?_
  cases k
  · rfl
  · exact mean_pure' ..
theorem mean_logged (a : Fin 257 → ℤ) (left count : ℕ) (L : Log) (φ : Option Trial × Log → ℝ≥0∞) : mean (logged a (left + 1) count L) φ =
    mean testMask fun y => mean testMatrix fun G => mean (keeps y (y + G *ᵥ a)) fun k =>
      if k then φ (some (count, G, y + G *ᵥ a), L) else mean (logged a left (count + 1) (update L (fun j => y j) (some G))) φ := by
  simp only [logged, mean_bind]
  refine mean_congr _ fun y _ => mean_congr _ fun G _ => mean_congr _ fun k _ => ?_
  cases k
  · rfl
  · exact mean_pure ..
theorem logged_shown (a : Fin 257 → ℤ) (left count : ℕ) (L : Log) (φ : Option Trial → ℝ≥0∞) :
    mean (logged a left count L) (fun r => φ r.1) = mean (trials (realTrial a) left count) φ := by
  induction left generalizing count L with
  | zero => rw [logged, trials, mean_pure, mean_pure']
  | succ left ih => simp only [mean_logged, mean_trials, ih]
theorem logged_fst (a : Fin 257 → ℤ) : (logged a 4096 1 fun _ => none).map Prod.fst = realTest a :=
  ext_mean fun φ => (mean_map ..).trans (logged_shown ..)
theorem few {n : ℝ≥0∞} (h : n ≤ 2 ^ 100) : n * 2⁻¹ ^ 1100 ≤ 2⁻¹ ^ 1000 := by
  rw [show 1100 = 100 + 1000 from rfl, pow_add, ← mul_assoc]
  refine mul_le_of_le_one_left' ((mul_le_mul_left h _).trans (le_of_eq ?_))
  rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
theorem mask_point (spread : MaskSpread) (v : Fin 70 → Score) : mean testMask (fun y => ind ((fun j => (y j : Score)) = v)) ≤ 2⁻¹ ^ 1100 :=
  (mean_ind_mono _ fun _ _ h => congrFun h).trans (spread.1 v)
theorem dropped (spread : MaskSpread) (a : Fin 257 → ℤ) :
    2⁻¹ ≤ mean testMask fun y => mean testMatrix fun G => mean (keeps y (y + G *ᵥ a)) fun k => ind (¬ k = true) := by
  rw [mean_comm]
  refine le_mean _ fun G _ => ?_
  rw [← mean_bind]
  have sum := mean_ind_add_not (testMask.bind fun y => keeps y (y + G *ᵥ a)) (· = true)
  have half : ENNReal.ofReal (1 / 6.5) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [mean_ind_eq] at sum
  refine (ENNReal.add_le_add_iff_left (a := 2⁻¹) (by simp)).1 ?_
  rw [ENNReal.inv_two_add_inv_two, ← sum]
  exact add_le_add_left ((spread.2 _).trans half) _
theorem logged_rare (spread : MaskSpread) (a : Fin 257 → ℤ) (τ v) (left count : ℕ) (L : Log) :
    mean (logged a left count L) (fun r => if r.1 = τ then ind (r.2 v ≠ none) else 0) ≤
      (ind (L v ≠ none) + left * (2 * 2⁻¹ ^ 1100)) * mean (trials (realTrial a) left count) fun o => ind (o = τ) := by
  induction left generalizing count L with
  | zero =>
    rw [logged, trials, mean_pure, mean_pure']
    split_ifs with c
    · simp [ind_pos c]
    · exact zero_le
  | succ left ih =>
    rw [mean_logged, mean_trials]
    generalize hP : mean (trials (realTrial a) left (count + 1)) (fun o => ind (o = τ)) = P
    set all := mean testMask fun y => mean testMatrix fun G => mean (keeps y (y + G *ᵥ a)) fun k => if k then ind (some (count, G, y + G *ᵥ a) = τ) else P with hall
    have low : 2⁻¹ * P ≤ all := by
      refine (mul_le_mul_left (dropped spread a) _).trans ?_
      simp only [← mean_mul_const]
      refine mean_mono _ fun y _ => mean_mono _ fun G _ => mean_mono _ fun k _ => ?_
      cases k <;> simp
    calc _ ≤ mean testMask fun y => mean testMatrix fun G => mean (keeps y (y + G *ᵥ a)) fun k =>
          (ind (L v ≠ none) + left * (2 * 2⁻¹ ^ 1100)) * (if k then ind (some (count, G, y + G *ᵥ a) = τ) else P) + ind ((fun j => (y j : Score)) = v) * P := by
          refine mean_mono _ fun y _ => mean_mono _ fun G _ => mean_mono _ fun k _ => ?_
          cases k
          · refine (ih ..).trans ?_
            rw [hP, if_neg Bool.false_ne_true, ← add_mul, add_right_comm]
            refine mul_le_mul_left (add_le_add_left ((ind_mono fun h => ?_).trans (ind_or_le ..)) _) _
            by_contra c
            rw [not_or] at c
            exact c.1 (by rwa [update_of_ne (Ne.symm c.2)] at h)
          · simp only [if_true]
            split_ifs with c
            · rw [ind_pos c, mul_one]; exact le_add_right le_self_add
            · exact zero_le
      _ = (ind (L v ≠ none) + left * (2 * 2⁻¹ ^ 1100)) * all + mean testMask (fun y => ind ((fun j => (y j : Score)) = v)) * P := by
          simp only [mean_add, mean_mul, mean_const, mean_mul_const, hall]
      _ ≤ (ind (L v ≠ none) + left * (2 * 2⁻¹ ^ 1100)) * all + 2 * 2⁻¹ ^ 1100 * all := by
          refine add_le_add_right ((mul_le_mul_left (mask_point spread v) _).trans (le_trans (le_of_eq ?_) (mul_le_mul_right low _))) _
          rw [mul_comm 2, mul_assoc, ← mul_assoc 2, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ = _ := by rw [Nat.cast_succ, add_mul (left : ℝ≥0∞), one_mul, ← add_assoc, add_mul (_ + _)]
/-- Given what the test shows, a residue is rarely in the log. -/
theorem logged_after (spread : MaskSpread) (a : Fin 257 → ℤ) : ∀ τ ∈ (realTest a).support, ∀ v,
    mean (JointTest.Store.after (logged a 4096 1 fun _ => none) τ) (fun L => ind (L v ≠ none)) ≤ 2⁻¹ ^ 1000 := fun τ hτ v => by
  have main (left : ℕ) (hτ : τ ∈ (trials (realTrial a) left 1).support) :
      mean (JointTest.Store.after (logged a left 1 fun _ => none) τ) (fun L => ind (L v ≠ none)) ≤ left * (2 * 2⁻¹ ^ 1100) := by
    have mass : (logged a left 1 fun _ => none).toOuterMeasure {x | x.1 = τ} = trials (realTrial a) left 1 τ := by
      rw [← mean_ind, logged_shown a left 1 _ fun o => ind (o = τ), mean_ind_eq]
    have := (mul_mean_given (logged a left 1 fun _ => none) (·.1 = τ) fun r => ind (r.2 v ≠ none)).le
    rw [mass, mul_comm] at this
    have rare := logged_rare spread a τ v left 1 fun _ => none
    rw [mean_ind_eq, ind_neg (not_not.2 rfl), zero_add] at rare
    rw [JointTest.Store.after, mean_map]
    refine (ENNReal.mul_le_mul_iff_left hτ (PMF.apply_ne_top _ _)).1 (this.trans (le_trans (le_of_eq ?_) rare))
    exact mean_congr _ fun _ _ => by congr
  refine (main 4096 hτ).trans ?_
  rw [← mul_assoc]
  exact few (by norm_num)
/-- The input of a trial with the masked `y` equal to `d`. -/
def trialAt (b : Name Γ) (f : Front .block) (s : Shown) (o : Opened × B32) (d : Fin 70 → Score) : Ora₃ Γ := .matrix ⟨b, f.tree.top, f.test, .early s o.1 o.2 d⟩
/-- The masked `y` of a kept trial. -/
def maskedY (a : Fin 257 → ℤ) (u : Spot .block → Score) (τ : Trial) (j : Fin 70) : Score := (τ.2.2 - τ.2.1 *ᵥ a) j - u (spot (533 + j))
theorem trialAt_inj (b : Name Γ) (f s o) : Injective (trialAt b f s o) := fun _ _ h => by
  simpa only [trialAt, Spoken.early, Ora₃.matrix.injEq, Start.mk.injEq, Spoken.mk.injEq, true_and, and_true] using h
theorem mean_trial (g : (z : Ora₃ Γ) → z.Ans) (pg : Page) (b : Name Γ) (s o a) (left count : ℕ) (T : Table₃ Γ) (φ) :
    mean (run g (reading (trials (pg.trial b s o a) (left + 1) count)) T) φ = mean testMask fun y =>
      let d (j : Fin 70) : Score := y j - held pg.sealed.col (spot (533 + j))
      mean (run g (reading (ora₃ (trialAt b pg.front s o d))) T) fun r => let G : Wide := r.1; mean (keeps y (y + G *ᵥ a)) fun k =>
        if k then φ (some (count, d, G, y + G *ᵥ a), r.2) else mean (run g (reading (trials (pg.trial b s o a) left (count + 1))) r.2) φ := by
  rw [trials, Page.trial]
  simp only [bind_assoc, pure_bind, reading_seq, reading_sample, run_draw, mean_bind]
  refine mean_congr _ fun y _ => ?_
  rw [run_seq, mean_bind]
  refine mean_congr _ fun r _ => ?_
  rw [run_draw, mean_bind]
  refine mean_congr _ fun k _ => ?_
  cases k
  · rfl
  · exact mean_pure ..
theorem read_free (g : (z : Ora₃ Γ) → z.Ans) {z : Ora₃ Γ} (c : ¬ IsChallenge z) {T : Table₃ Γ} (h : T z = none) :
    run g (reading (ora₃ z)) T = z.law.map fun v => (v, update T z (some v)) := by
  rw [run, book_read, booking, if_neg c, h, Option.elim_none, Game.Argument.fixed_map, Game.Argument.fixed_sample]
theorem trials_coupled (spread : MaskSpread) (g : (z : Ora₃ Γ) → z.Ans) (pg : Page) (b : Name Γ) (s : Shown) (o : Opened × B32) (a : Fin 257 → ℤ)
    (T : Table₃ Γ) (free : ∀ d, T (trialAt b pg.front s o d) = none) :
    let u := held pg.sealed.col
    Coupled (fun r x => r.1 = x.1.map (fun τ => (τ.1, maskedY a u τ, τ.2.1, τ.2.2)) ∧ (∀ y, (∀ d, y ≠ trialAt b pg.front s o d) → r.2 y = T y) ∧
        (∀ d, x.2 (fun j => d j + u (spot (533 + j))) = none → (∀ τ ∈ x.1, d ≠ maskedY a u τ) → r.2 (trialAt b pg.front s o d) = none) ∧
        ∀ τ ∈ x.1, r.2 (trialAt b pg.front s o (maskedY a u τ)) = some τ.2.1) 1 (2⁻¹ ^ 1000)
      (run g (reading (trials (pg.trial b s o a) 4096 1)) T) (logged a 4096 1 fun _ => none) := by
  intro u
  let pt := trialAt b pg.front s o
  have main (left count : ℕ) (L : Log) (T' : Table₃ Γ) (off : ∀ y, (∀ d, y ≠ pt d) → T' y = T y)
      (clear : ∀ d, L (fun j => d j + u (spot (533 + j))) = none → T' (pt d) = none)
      (mass : mean testMask (fun y => ind (L (fun j => y j) ≠ none)) + left * 2⁻¹ ^ 1100 ≤ 4096 * 2⁻¹ ^ 1100) :
      Coupled (fun r x => r.1 = x.1.map (fun τ => (τ.1, maskedY a u τ, τ.2.1, τ.2.2)) ∧ (∀ y, (∀ d, y ≠ pt d) → r.2 y = T y) ∧
        (∀ d, x.2 (fun j => d j + u (spot (533 + j))) = none → (∀ τ ∈ x.1, d ≠ maskedY a u τ) → r.2 (pt d) = none) ∧
        ∀ τ ∈ x.1, r.2 (pt (maskedY a u τ)) = some τ.2.1) 1 (left * (4096 * 2⁻¹ ^ 1100))
      (run g (reading (trials (pg.trial b s o a) left count)) T') (logged a left count L) := by
    induction left generalizing count L T' with
    | zero => exact (Coupled.pure ⟨rfl, off, fun d h _ => clear d h, fun _ h => nomatch h⟩).mono (fun _ _ h => h) le_rfl zero_le
    | succ left ih =>
      intro F F' one le
      rw [mean_trial, mean_logged, one_mul, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← mean_add_const _ _ (left * _)]
      refine (mean_le_add_bad _ (B := fun y => L (fun j => y j) ≠ none) (fun y => mean_le_one _ fun r => mean_le_one _ fun k => ?_) fun y _ good => ?_).trans
        (add_le_add_right (le_self_add.trans mass) _)
      · split_ifs
        exacts [one _, mean_le_one _ one]
      let d (j : Fin 70) : Score := y j - u (spot (533 + j))
      have back : (fun j => d j + u (spot (533 + j))) = fun j => (y j : Score) := funext fun _ => sub_add_cancel ..
      have other {d'} (ne : d' ≠ d) (G) : update T' (pt d) (some G) (pt d') = T' (pt d') := update_of_ne ((trialAt_inj ..).ne ne) ..
      have away (G) (z) (h : ∀ d, z ≠ pt d) : update T' (pt d) (some G) z = T z := (update_of_ne (h d) ..).trans (off z h)
      refine (congrArg (mean · _) (read_free g (z := pt d) id (clear d (back ▸ not_not.1 good)))).trans_le ?_
      rw [mean_map, ← mean_add_const]
      refine mean_mono testMatrix fun G _ => ?_
      rw [← mean_add_const]
      refine mean_mono _ fun k _ => ?_
      cases k
      · refine (ih (count + 1) (update L (fun j => y j) (some G)) _ (away G) (fun d' h => ?_) ?_ F F' one le).trans_eq (by rw [one_mul]; rfl)
        · have ne : (fun j => d' j + u (spot (533 + j))) ≠ fun j => (y j : Score) := fun e => by rw [e, update_self] at h; cases h
          exact (other (fun e : d' = d => ne (by rw [e]; exact back)) G).trans (clear d' (by rwa [update_of_ne ne] at h))
        · refine le_trans ?_ mass
          rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
          refine add_le_add_left ((mean_ind_mono _ fun y' _ h => ?_).trans ((mean_ind_or_le ..).trans (add_le_add_right (mask_point spread fun j => y j) _))) _
          by_contra c
          rw [not_or] at c
          exact c.1 (by rwa [update_of_ne c.2] at h)
      · have same : maskedY a u (count, G, y + G *ᵥ a) = d := funext fun j => by simp only [maskedY, add_sub_cancel_right, d]
        refine le_add_right (le _ _ ⟨by simp only [Option.map_some, same]; rfl, away G, fun d' h ne => (other (same ▸ ne _ rfl) G).trans (clear d' h), fun τ h => ?_⟩)
        obtain rfl := Option.some.inj h
        rw [same]
        exact update_self (pt d) (some G) T'
  refine (main 4096 1 _ T (fun _ _ => rfl) (fun d _ => free d) (by simp)).mono (fun _ _ h => h) le_rfl ?_
  rw [← mul_assoc]
  exact few (by norm_num)

end Glaze.Game.Joined.Argument.Hiding
