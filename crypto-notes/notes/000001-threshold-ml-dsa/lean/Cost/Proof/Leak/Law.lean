import Cost.Proof.Leak.Plan
import Flurry.Proof.GridStays
import Flurry.Proof.Rows
/-! # The solver on whole numbers is near the solver on the grid -/
noncomputable section
set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Flurry.Bridged Matrix Common.Ladder Clock
open scoped ENNReal MatrixOrder
variable {σ β : Type} (h : Ask → σ → PMF (Option Pair × σ))

/-- The probability that a player accepts beside the host. -/
def played : Pl → Bridged.Tab → σ → ℝ≥0∞
  | .ret a, _, _ => if a then 1 else 0
  | .draw p k, T, s => mean p fun x => played (k x) T s
  | .ask (.inl y) k, T, s => match T y with
    | some o => played (k o) T s
    | none => mean (unif Out) fun o => played (k o) (update T y (some o)) s
  | .ask (.inr x) k, T, s => mean (h x s) fun r => played (k r.1) T r.2
theorem mean_le_one (p : PMF β) {f : β → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) : mean p f ≤ 1 := (mean_mono p fun x _ => hf x).trans_eq (mean_const p 1)
theorem played_le_one (p : Pl) : ∀ T s, played h p T s ≤ 1 := by
  induction p with
  | ret a => intro T s; rw [played]; split_ifs <;> simp
  | draw p k ih => exact fun T s => mean_le_one _ fun x => ih x T s
  | ask x k ih =>
    intro T s
    rcases x with y | x
    · rw [played]
      cases hT : T y with
      | some o => exact ih o T s
      | none => exact mean_le_one _ fun o => ih o _ s
    · exact mean_le_one _ fun r => ih _ _ _
def server : (x : Bytes ⊕ Ask) → σ → P (Reply x × σ) | .inl y, s => (·, s) <$> call y | .inr x, s => sample (h x s)
theorem beside_eq {α : Type} (p : Beside (fun _ : Ask => Option Pair) α) (s : σ) : beside h p s = Prod.fst <$> p.serve (server h) s := by
  unfold Flurry.beside; congr 2; funext x s; cases x <;> rfl
theorem win_played (p : Pl) (T : Bridged.Tab) (s : σ) : Ladder.win H (beside h p s) T = played h p T s := by
  rw [beside_eq, win_fst]
  induction p generalizing T s with
  | ret a =>
    simp only [Prog.serve, wins, lawWith, PMF.pure_map, PMF.pure_apply, played]
    by_cases ha : a <;> simp [ha]
  | draw q k ih =>
    simp only [Prog.serve, wins, lawWith, PMF.map_bind, PMF.bind_apply, played]
    exact tsum_congr fun x => congrArg _ (ih x T s)
  | ask x k ih =>
    rcases x with y | x
    · have e : (Prog.ask (Sum.inl y) k).serve (server h) s = Prog.ask y fun o => (k o).serve (server h) s := rfl
      rw [e]
      simp only [wins, lawWith, PMF.map_bind]
      cases hT : T y with
      | some o => simp only [played, hT, H_some hT, PMF.pure_bind]; exact ih o T s
      | none =>
        simp only [played, hT, H_none hT, PMF.bind_map, PMF.bind_apply, Function.comp_def]
        exact tsum_congr fun o => congrArg _ (ih o _ s)
    · have e : (Prog.ask (Sum.inr x) k).serve (server h) s = Prog.draw (h x s) fun r => (k r.1).serve (server h) r.2 := rfl
      rw [e]
      simp only [wins, lawWith, PMF.map_bind, PMF.bind_apply, played]
      exact tsum_congr fun r => congrArg _ (ih r.1 T r.2)
theorem near_dist {p q : PMF β} {ε : ℝ} (e : statDist p q ≤ ε) {G : β → ℝ≥0∞} (hG : ∀ z, G z ≤ 1) : Near ε (mean p G) (mean q G) := by
  have k (p q : PMF β) : mean p G ≤ mean q G + .ofReal (statDist p q) := by rw [ofReal_statDist]; exact mean_le_add_excess p q hG
  exact Near.mono ⟨k _ _, statDist_comm q p ▸ k _ _⟩ e
theorem dist_pair {p p' : Fin (5 * 256) → PMF ℤ} {r r' : Fin (6 * 256) → PMF ℤ} {ε : ℝ} (h : ∀ i, statDist (p i) (p' i) ≤ ε)
    (h' : ∀ i, statDist (r i) (r' i) ≤ ε) : statDist (indep₂ p r) (indep₂ p' r') ≤ 2816 * ε :=
  (statDist_indep₂ ..).trans ((add_le_add (sum_le_sum fun i _ => h i) (sum_le_sum fun i _ => h' i)).trans_eq (by simp; ring))
theorem mem_each {n : ℕ} {p : Fin n → PMF β} {x : Fin n → β} (h : x ∈ (each n p).support) (i : Fin n) : x i ∈ (p i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact Fin.cases ha (ih hy) i
theorem mem_indep {p : Fin (5 * 256) → PMF ℤ} {r : Fin (6 * 256) → PMF ℤ} {x : Pair} (h : x ∈ (indep₂ p r).support) :
    (∀ i, x.1 i ∈ (p i).support) ∧ ∀ i, x.2 i ∈ (r i).support := by
  obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact ⟨mem_each ha, mem_each hy⟩
theorem roomy_iff {M : Machine} {μ : ℝ} (p : Pl) : ∀ T b, Keeps M μ p T b ↔ Roomy M μ p T b := by
  induction p with
  | ret a => exact fun _ _ => .rfl
  | draw q k ih => exact fun T b => forall₂_congr fun x _ => ih x T b
  | ask x k ih =>
    intro T b
    rcases x with y | x
    · simp only [Keeps, Roomy, hashing, ih]
      cases hT : T y with
      | some o =>
        simp only [PMF.mem_support_pure_iff, forall_eq, Option.mem_def, Option.some.injEq, forall_eq']
        rw [← hT, update_eq_self]
      | none => simp
    · simp only [Keeps, Roomy, ih, not_not]
theorem kept_claim : SimulatorKeeps := fun large N T U C few tn nq E 𝒜 τ A t => by
  have k := (Rows.rowsFit.1 large N T U C few tn nq).2.1
  exact (roomy_iff ..).2 (roomy_of k.1 _ _ _ (leak_zero k (rowsMargin.1 large N T U C) few (by show 0 < 640; decide) E 𝒜 τ A t))
theorem machine_fits (large : Bool) : (machine large).Fits := (Rows.rowsFit.1 large 1 1 0 ∅ (by simp) le_rfl (by decide)).2.1.1
theorem under (large : Bool) : (machine large).Under (2 ^ 15) := keyOnGrid.2 large 0 0 0 ∅ _ _
theorem serves (large : Bool) : (grid large).Stores (512 + 19) :=
  ⟨show 0 < 512 by decide, (Bridged.onGrid.1.1 512 0 (by decide)).2.1, fun l xs b V i => by
    simp only [grid]; split_ifs with e; exacts [e i, by rw [sub_self, abs_zero]; positivity], fun χ => by
    simp only [grid, id, statDist_self]; positivity⟩
theorem first_spares (large : Bool) : ((machine large).first - (1 / 2 ^ 26 : ℝ) • (1 : Precision)).PosSemidef :=
  not_not.1 (first_spare (Rows.rowsFit.1 large 1 1 0 ∅ (by simp) le_rfl (by decide)).2.1 (rowsMargin.1 large 1 1 0 ∅))
theorem window_lt {a d k : ℕ} (h : a / d < k ^ 2) : window a d ≤ 28 * k + 2 := by have := Nat.sqrt_lt'.2 h; unfold window; omega
def Foot (a d k : ℕ) : Prop := 49 * (foot (a * 4 ^ 512) d 254).2 ≤ (foot (a * 4 ^ 512) d 254).1 ∧ (foot (a * 4 ^ 512) d 254).1 ≤ 2 ^ 18 * (foot (a * 4 ^ 512) d 254).2 ∧
  (foot (a * 4 ^ 512) d 254).1 / (foot (a * 4 ^ 512) d 254).2 < k ^ 2
theorem foot_one : Foot 1 1 15 := by unfold Foot; decide +kernel
theorem foot_first : Foot 625 1 400 := by unfold Foot; decide +kernel
theorem foot_left (large : Bool) : Foot (left large).1 (left large).2 400 := by cases large <;> unfold Foot <;> decide +kernel
variable (dn : DrawNear) (rn : RestNear) (ln : LadderNear) (cn : CellNear) (sp : Supports) (wn : WalkNear)
  (fr : ∀ g : Pair, (∀ i, (fracPart (gridPoint 512 g)).1 i = (frac (g.1 i) : ℝ) / 2 ^ 512) ∧ ∀ i, (fracPart (gridPoint 512 g)).2 i = (frac (g.2 i) : ℝ) / 2 ^ 512)
include ln cn in
theorem cell_near {σ : ℝ} {a d : ℕ} (hσ : 1 ≤ σ) (hd : 0 < d) (e : σ ^ 2 = a / d) {k : ℕ} (f : Foot a d k) :
    statDist (Flurry.cell 512 σ) (ladder (a * 4 ^ 512) d 254) ≤ 1 / 2 ^ 508 := by
  have := ln _ d 254 hd le_rfl f.1 f.2.1
  rw [show √(((a * 4 ^ 512 : ℕ) : ℝ) / d) = 2 ^ 512 * σ by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; push_cast
    rw [mul_div_right_comm, ← e]; ring] at this
  exact (statDist_triangle _ _ _).trans ((add_le_add (cn σ hσ) this).trans (by norm_num))
include sp in
theorem cells_within {a₁ d₁ a₂ d₂ k m : ℕ} (h₁ : Foot a₁ d₁ m) (h₂ : Foot a₂ d₂ m) (hm : 28 * m + 242 ≤ 2 ^ k) {g : Pair} (hg : g ∈ (cellsBy a₁ d₁ a₂ d₂).support) :
    Within (508 + k) g := by
  have e {x : ℕ} (h : x ≤ 2 ^ k) : (4 : ℤ) ^ 254 * (x : ℕ) ≤ 2 ^ (508 + k) := by
    rw [pow_add, show (2 : ℤ) ^ 508 = 4 ^ 254 by norm_num]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
  exact ⟨fun i => (sp.2 _ _ _ _ ((mem_indep hg).1 i)).trans (e (by have := window_lt h₁.2.2; omega)), fun i => (sp.2 _ _ _ _ ((mem_indep hg).2 i)).trans (e (by have := window_lt h₂.2.2; omega))⟩
include dn ln cn sp in
theorem walk_near {large : Bool} {Inv : ℕ → Mem → Walk → Prop} (step : let M := machine large; let Γ := grid large
    ∀ n s w x g, n < 2 ^ 64 → Inv n s w → Small x → M.Takes x w.b → (M.less x w.b - (1 / 2 ^ 26 : ℝ) • (1 : Precision)).PosSemidef → Within 518 g →
    (∀ i, |((Sum.elim (centres x s g).1 (centres x s g).2 i : ℤ) : ℝ) / 2 ^ 512 - pointOf M x w g i| ≤ 1 / 2 ^ 510) ∧
    Inv (n + 1) (after x s g) ⟨M.less x w.b, Γ.keep (g :: w.drawn) (x :: w.asked) (M.less x w.b)
      (w.V - onCopy ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) (pointOf M x w g)), g :: w.drawn, x :: w.asked⟩) (p : Pl) :
    ∀ T s w n m, Inv n s w → Keeps (machine large) (1 / 2 ^ 26) p T w.b → Law.Calls Sum.isRight p m →
      Law.Calls (Sum.elim (fun _ => false) fun x => decide (¬ Small x)) p 0 → n + m ≤ 2 ^ 64 →
      Near (m * (1 / 2 ^ 495)) (walked (machine large) (grid large) p T w) (played hintBy p T s) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ _ _ _ => Near.refl ..
  | draw q k ih => exact fun T s w n m i a b c l => Near.mean _ fun x hx => ih x T s w n m i (a x hx) (b x hx) (c x hx) l
  | ask x k ih =>
    intro T s w n m i a b c l
    rcases x with y | x
    · simp only [walked, played]
      cases hT : T y with
      | some o => exact ih o T s w n m i (by have := a o (by simp [hT]); rwa [← hT, update_eq_self] at this) (b.2 o) (c.2 o) l
      | none => exact Near.mean _ fun o _ => ih o _ s w n m i (a o (by simp [hT])) (b.2 o) (c.2 o) l
    · have sm : Small x := by have := c.1; by_contra e; simp [e] at this
      obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by have : 1 ≤ m := b.1; omega⟩
      have k1 : max x.k 1 = x.k := max_eq_left a.1.1
      have one := cell_near ln cn (σ := 1) (a := 1) (d := 1) le_rfl one_pos (by norm_num) foot_one
      simp only [walked, played, Machine.walk, if_pos a.1, hintBy, mean_bind', mean_pure', k1]
      refine ((near_dist (dist_pair (fun _ => one) fun _ => one) fun g => mean_le_one _ fun _ => walked_le_one ..).trans
        (Near.mean _ fun g hg => ?_) (by positivity) (by positivity : (0 : ℝ) ≤ 9 / 2 ^ 499 + m * (1 / 2 ^ 495))).mono
        (by push_cast; linarith [show (2816 * (1 / 2 ^ 508) + 9 / 2 ^ 499 : ℝ) ≤ 1 / 2 ^ 495 by norm_num])
      obtain ⟨near, next⟩ := step n s w x g (by omega) i sm a.1 a.2.1 (cells_within sp (k := 10) foot_one foot_one (by decide) hg)
      have s2 : (2 : ℝ) ≤ 2 * √x.k := by have := Real.one_le_sqrt.2 (show (1 : ℝ) ≤ x.k by exact_mod_cast a.1.1); linarith
      have w4 : √(((4 * x.k : ℕ) : ℝ) / (1 : ℕ)) = 2 * √x.k := by
        push_cast; rw [div_one, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have d (u : ℤ) := w4 ▸ dn (4 * x.k) 1 u one_pos (by have := a.1.1; omega) (by have := sm.2.1; omega)
      refine (((near_around (s := 2) (ε := 1 / 2 ^ 496) le_rfl (fun _ => s2) (u' := fun i => ((Sum.elim (centres x s g).1 (centres x s g).2 i : ℤ) : ℝ) / 2 ^ 512)
        (fun _ => walked_le_one ..) ?_).trans (near_dist (dist_pair (fun i => d _) fun i => d _) fun _ => walked_le_one ..) (by positivity) (by positivity)).trans
        (Near.mean _ fun z _ => ih (some z) T _ _ (n + 1) m next (a.2.2 z) (b.2 _) (by simpa [sm] using c.2 (some z)) (by omega)) (by positivity) (by positivity)).mono
        (by linarith [show (1 / 2 ^ 496 + 2816 * (1 / 2 ^ 545) : ℝ) ≤ 9 / 2 ^ 499 by norm_num])
      refine (mul_le_mul_of_nonneg_left (sum_le (δ := 1 / 2 ^ 512 + 1 / 2 ^ 510) fun i => ?_) (by norm_num)).trans (by norm_num)
      exact (abs_sub_le _ (pointOf (machine large) x w g i) _).trans (add_le_add (cut_near 512 _) ((abs_sub_comm ..).trans_le (near i)))
theorem sqrt_of {x y : ℝ} (h : 0 ≤ y) (e : y ^ 2 = x) : √x = y := e ▸ Real.sqrt_sq h
theorem left_sq (large : Bool) : (machine large).a2 ^ 2 = (left large).1 / (left large).2 := by
  cases large <;> simp [machine, Setting.machine, left] <;> norm_num
include rn fr in
theorem rest_near (large : Bool) (g : Pair) : statDist ((machine large).rest (gridPoint 512 g))
    (indep₂ (fun i => restAt' 625 1 (window 625 1) (base 625 1 (window 625 1)) (-frac (g.1 i))) fun i => restAt' (left large).1 (left large).2
      (window (left large).1 (left large).2) (base (left large).1 (left large).2 (window (left large).1 (left large).2)) (-frac (g.2 i))) ≤ 2816 * (1 / 2 ^ 530) := by
  rw [Machine.rest, restAt]
  refine dist_pair (fun i => ?_) fun i => ?_
  · have := rn 625 1 (-frac (g.1 i)) one_pos (by norm_num) (by norm_num)
    rwa [sqrt_of (x := ((625 : ℕ) : ℝ) / (1 : ℕ)) (y := 25) (by norm_num) (by norm_num), Int.cast_neg, neg_div, ← (fr g).1 i] at this
  · have := rn (left large).1 (left large).2 (-frac (g.2 i)) (by cases large <;> decide) (by cases large <;> decide) (by cases large <;> decide)
    rwa [sqrt_of (by linarith [(machine_fits large).2.2.1]) (left_sq large), Int.cast_neg, neg_div, ← (fr g).2 i] at this
include dn fr in
theorem wide_near (large : Bool) (g : Pair) : statDist ((machine large).wide (gridPoint 512 g))
    (aroundBy (4096 * 50 - 25 * 625) 25 (4096 * 10 * (left large).2 - 25 * (left large).1) (25 * (left large).2)
      (fun i => frac (g.1 i), fun i => frac (g.2 i))) ≤ 2816 * (1 / 2 ^ 545) := by
  have e₁ : ((4096 * 50 - 25 * 625 : ℕ) : ℝ) / (25 : ℕ) = (machine large).π1 ^ 2 - (machine large).a1 ^ 2 := by
    simp only [machine, Setting.machine, Rows.setting, Rows.sq_piece.1]; norm_num
  have e₂ : ((4096 * 10 * (left large).2 - 25 * (left large).1 : ℕ) : ℝ) / (25 * (left large).2 : ℕ) = (machine large).π2 ^ 2 - (machine large).a2 ^ 2 := by
    rw [left_sq]; simp only [machine, Setting.machine, Rows.setting, Rows.sq_piece.2]; cases large <;> norm_num [left]
  refine dist_pair (p := fun i => gauss √((machine large).π1 ^ 2 - (machine large).a1 ^ 2) ((fracPart (gridPoint 512 g)).1 i))
    (r := fun i => gauss √((machine large).π2 ^ 2 - (machine large).a2 ^ 2) ((fracPart (gridPoint 512 g)).2 i)) (fun i => ?_) fun i => ?_
  · rw [← e₁, (fr g).1 i]; exact dn _ _ _ (by decide) (by decide) (by decide)
  · rw [← e₂, (fr g).2 i]; exact dn _ _ _ (by cases large <;> decide) (by cases large <;> decide) (by cases large <;> decide)
include sp in
theorem wide_within (large : Bool) (g : Pair) {j : Pair} (hj : j ∈ (aroundBy (4096 * 50 - 25 * 625) 25 (4096 * 10 * (left large).2 - 25 * (left large).1)
    (25 * (left large).2) (fun i => frac (g.1 i), fun i => frac (g.2 i))).support) : Within 13 j := by
  have f (x : ℤ) : |frac x / 2 ^ 512| ≤ 1 := by unfold frac; rw [abs_le]; omega
  have t {a d : ℕ} {x z : ℤ} (hw : a / d < 100 ^ 2) (hz : z ∈ (drawAt a d (window a d) (base a d (window a d)) (frac x)).support) : |z| ≤ 2 ^ 13 := by
    have := sp.1 _ _ _ _ _ (by simp [base]) z hz; have := f x; have := window_lt hw; rw [abs_le] at *; omega
  exact ⟨fun i => t (by decide) ((mem_indep hj).1 i), fun i => t (by cases large <;> decide) ((mem_indep hj).2 i)⟩
include dn rn ln cn sp wn fr in
/-- **The law.** -/
theorem solver_near (large : Bool) {D : Hinted Prop} {v : ℕ} (hD : Capped D v) (hv : v ≤ 2 ^ 64)
    (hk : ∀ A t, Keeps (machine large) (1 / 2 ^ 26) (D A t) (fun _ => none) (machine large).first) :
    |World.rom.mlwe65 ((machine large).onGrid (grid large) D) - World.rom.mlwe65 (solver large D)| ≤ (v + 1) / 2 ^ 490 := by
  obtain ⟨Inv, start, step⟩ := wn large
  let acc (A : Mat) (b : Vec 6 Fq) := mean (startBy large) fun x => played hintBy (D A (b + image A x.1)) (fun _ => none) x.2
  have e (a : Rho × Mat) (b) : win H (solver large D a b) (fun _ => none) = acc a.2 b :=
    (win_sample_bind H (startBy large) _ _).trans (by simp only [win_played]; rfl)
  have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have near (A b) : Near ((v + 1) * (1 / 2 ^ 495)) (drawnAccepts (machine large) (grid large) D A b) (acc A b) := by
    have c1 := cell_near ln cn (σ := 25) (a := 625) (d := 1) (by norm_num) one_pos (by norm_num) foot_first
    have c2 := cell_near ln cn (by linarith [(machine_fits large).2.2.1]) (by cases large <;> decide) (left_sq large) (foot_left large)
    have cs : statDist (cells 512 (machine large).a1 (machine large).a2) (cellsBy 625 1 (left large).1 (left large).2) ≤ 2816 * (1 / 2 ^ 508) :=
      dist_pair (fun _ => c1) fun _ => c2
    have e₀ : drawnAccepts (machine large) (grid large) D A b = mean (cells 512 (machine large).a1 (machine large).a2) fun g =>
        mean ((machine large).rest (gridPoint 512 g)) fun ν => mean ((machine large).wide (gridPoint 512 g)) fun j =>
          walked (machine large) (grid large) (D A (b + image A (ν + j))) (fun _ => none) ⟨(machine large).first,
            (grid large).keep [j, g] [] (machine large).first ((machine large).copy j (gridPoint 512 g)), [j, g], []⟩ := by
      refine mean_congr _ fun g _ => mean_congr _ fun ν _ => mean_congr _ fun j _ => ?_
      rw [show b + image A (ν + j) = b + image A ν + image A j from by rw [Common.image_add, add_assoc]]; rfl
    rw [e₀]
    simp only [acc, startBy, mean_bind', mean_pure']
    refine ((near_dist cs fun g => mean_le_one _ fun _ => mean_le_one _ fun _ => walked_le_one ..).trans (Near.mean _ fun g hg =>
      (near_dist (rest_near rn fr large g) fun _ => mean_le_one _ fun _ => walked_le_one ..).trans (Near.mean _ fun ν _ =>
        (near_dist (wide_near dn fr large g) fun _ => walked_le_one ..).trans (Near.mean _ fun j hj => walk_near dn ln cn sp step _ _ _ _ 0 v
          (start j g (wide_within sp large g hj) (cells_within sp (k := 14) foot_first (foot_left large) (by decide) hg)) (hk ..) (hD ..).1 (hD ..).2 (by omega))
          (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)).mono ?_
    linarith [show (2816 * (1 / 2 ^ 508) + 2816 * (1 / 2 ^ 530) + 2816 * (1 / 2 ^ 545) : ℝ) ≤ 1 / 2 ^ 495 by norm_num]
  have le (A b) : acc A b ≤ 1 := mean_le_one _ fun _ => played_le_one ..
  have r := (Near.mean (unif Mat) fun A _ => Near.mean Stock.key fun s _ => near A (image A s)).toReal (by positivity)
    (mean_le_one _ fun _ => mean_le_one _ fun _ => drawnAccepts_le_one ..) (mean_le_one _ fun _ => mean_le_one _ fun _ => le ..)
  have u := (Near.mean (unif Mat) fun A _ => Near.mean (unif _) fun b _ => near A b).toReal (by positivity)
    (mean_le_one _ fun _ => mean_le_one _ fun _ => drawnAccepts_le_one ..) (mean_le_one _ fun _ => mean_le_one _ fun _ => le ..)
  rw [mlwe_of _ _ (win_onGrid _ _ D), mlwe_of _ _ e, sub_sub_sub_comm]
  refine ((abs_sub _ _).trans (add_le_add r u)).trans ?_
  rw [div_eq_mul_one_div (v + 1 : ℝ)]
  nlinarith [show (2 * (1 / 2 ^ 495) : ℝ) ≤ 1 / 2 ^ 490 by norm_num]
/-- The named reduction and the one on this grid. -/
theorem grid_near' (large : Bool) {D : Hinted Prop} {v : ℕ} (hD : ∀ A t, Law.Calls Sum.isRight (D A t) v)
    (hk : ∀ A t, Keeps (machine large) (1 / 2 ^ 26) (D A t) (fun _ => none) (machine large).first) :
    |World.rom.mlwe65 ((machine large).toMlwe D) - World.rom.mlwe65 ((machine large).onGrid (grid large) D)| ≤ cutting 512 v (2 ^ 15) := by
  have e : drawnAccepts (machine large) (grid large) D = drawnAccepts (machine large) ((grid large).above (1 / 2 ^ 26)) D := by
    funext A b
    refine mean_congr _ fun g _ => mean_congr _ fun ν _ => mean_congr _ fun j _ => (walked_above _ _ _ ((roomy_iff ..).1 (hk A _))).trans ?_
    simp only [Grid.above, if_pos (first_spares large)]
  rw [mlwe_of _ _ (win_onGrid _ (grid large) D), e, ← mlwe_of _ _ (win_onGrid _ _ D)]
  exact Bridged.onGrid.2 _ (machine_fits large) _ (under large) _ (rowsMargin.2 _ (serves large)) D v hD
theorem small_claim : TermSmall := fun v hv => by
  have a := cutting_le (p := 512) le_rfl hv
  have b : ((v : ℝ) + 1) / 2 ^ 490 ≤ 1 / 2 ^ 330 := by
    have : (v : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hv
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  unfold inexact; linarith [show (1 / 2 ^ 330 + 1 / 2 ^ 330 : ℝ) = 1 / 2 ^ 329 by norm_num]
end Cost.Leak
