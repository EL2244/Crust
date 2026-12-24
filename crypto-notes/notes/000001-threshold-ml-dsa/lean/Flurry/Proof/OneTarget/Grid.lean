import Flurry.Statement.OneTargetGrid
import Flurry.Proof.OneTarget.Bridge
import Flurry.Proof.OneTarget.Figures
import Flurry.Proof.OneTarget.Leaks
import Flurry.Proof.OneTarget.Solvers
import Flurry.Proof.GridGame
/-! # The solver of MLWE-G on the grid -/
set_option exponentiation.threshold 600
noncomputable section
open MeasureTheory Matrix Classical Function Finset
open scoped ENNReal
open Common
namespace Flurry.OneTarget
open Common.Gauss Bridged Ladder Strong Setup
variable {M : Machine} {σ1 σ2 S : ℝ} {Γ : Grid} {D : Hinted Prop} {n cap : ℕ}

theorem oneSample : OneSample := fun M F σ1 σ2 D a b => by
  rw [World.Pr, pr_eq]
  exact congrArg ENNReal.toReal ((mean_pure (fun _ => none) fun T => win H (toMlwe M σ1 σ2 D a b) T).trans (win_toMlwe F D a b))
theorem walked_trim (p : Pl) : ∀ T (s : Walk), walked M Γ (trim M p s.b) T s = walked M Γ p T s := by
  induction p with
  | ret a => exact fun _ _ => rfl
  | draw p k ih => intro T s; simp only [trim, walked, ih]
  | ask x k ih =>
    intro T s
    rcases x with y | x
    · simp only [trim, walked, ih]
    · rw [trim]
      split_ifs with hx
      · simp only [walked, Machine.walk, if_pos hx, mean_bind', mean_pure']
        exact congrArg _ (funext fun g => congrArg _ (funext fun z => ih (some z) T ⟨M.less x s.b, _, _, _⟩))
      · rw [ih, walked, Machine.walk, if_neg hx, mean_pure']
theorem lifted_trim (D : Hinted Prop) : lifted M Γ (fun A t => trim M (D A t) M.first) = lifted M Γ D := by
  funext A g b
  exact congrArg _ (funext fun j => walked_trim _ _ ⟨M.first, _, _, _⟩)
/-- The probability with which the reduction on the grid accepts the sample b. -/
def gridAccepts (M : Machine) (σ1 σ2 : ℝ) (Γ : Grid) (D : Hinted Prop) (A : Mat) (b : Vec 6 Fq) : ℝ≥0∞ :=
  mean (cells Γ.p M.a1 M.a2) fun g => mean (rest M σ1 σ2 (gridPoint Γ.p g)) fun ν => lifted M Γ D A g (b + image A ν)
/-- The same with the samplers of the grid. -/
def drawnAccepts (M : Machine) (σ1 σ2 : ℝ) (Γ : Grid) (D : Hinted Prop) (A : Mat) (b : Vec 6 Fq) : ℝ≥0∞ :=
  mean (Γ.draw (cells Γ.p M.a1 M.a2)) fun g => mean (Γ.draw (rest M σ1 σ2 (gridPoint Γ.p g))) fun ν => lifted M Γ D A g (b + image A ν)
theorem drawnAccepts_le_one (A b) : drawnAccepts M σ1 σ2 Γ D A b ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => lifted_le_one ..
theorem drawn_near (ok : Γ.Ok) (A b) :
    Near (1 / 2 ^ Γ.p + 1 / 2 ^ Γ.p) (gridAccepts M σ1 σ2 Γ D A b) (drawnAccepts M σ1 σ2 Γ D A b) :=
  (Near.mean _ fun _ _ => near_draw ok _ fun _ => lifted_le_one ..).trans
    (near_draw ok _ fun _ => mean_le _ fun _ _ => lifted_le_one ..) (by positivity) (by positivity)
theorem win_onGrid (a : Rho × Mat) (b : Vec 6 Fq) :
    win H (onGrid M σ1 σ2 Γ D a b) (fun _ => none) = drawnAccepts M σ1 σ2 Γ D a.2 b := by
  refine (win_sample_bind H (start M σ1 σ2 Γ) _ _).trans ?_
  simp only [win_walk]
  change mean (start M σ1 σ2 Γ) (fun x => walked M Γ (D a.2 (b + image a.2 x.1)) (fun _ => none) x.2) = _
  simp only [start, mean_bind', mean_pure', drawnAccepts, lifted, HintMlwe.image_add, add_assoc]
  rfl
theorem mlwe_of (χ : PMF Pair) (X : World.rom.Distinguisher (Vec 6 Fq)) (acc : Mat → Vec 6 Fq → ℝ≥0∞)
    (h : ∀ a b, win H (X a b) (fun _ => none) = acc a.2 b) : World.rom.mlwe χ X =
    (mean (unif Mat) fun A => mean χ fun s => acc A (image A s)).toReal - (mean (unif Mat) fun A => mean (unif _) (acc A)).toReal := by
  have pr {β : Type} (χ : PMF β) (g : Mat → β → Vec 6 Fq) :
      World.rom.Pr (World.rom.matrix >>= fun a => sample χ >>= fun s => X a (g a.2 s)) =
        (mean (unif Mat) fun A => mean χ fun s => acc A (g A s)).toReal := by
    rw [World.Pr, pr_eq]
    congr 1
    refine (mean_pure (fun _ => none) fun T => win H (World.rom.matrix >>= fun a => sample χ >>= fun s => X a (g a.2 s)) T).trans ?_
    refine (win_sample_bind _ (unif (Rho × Mat)) _ _).trans ?_
    refine (tsum_congr fun a => congrArg _ ((win_sample_bind H χ _ _).trans (tsum_congr fun s => congrArg _ (h a _)))).trans ?_
    exact (mean_unif_prod fun a : Rho × Mat => mean χ fun s => acc a.2 (g a.2 s)).trans
      (mean_const (unif Rho) (mean (unif Mat) fun A => mean χ fun s => acc A (g A s)))
  rw [← pr χ image, ← pr (unif _) fun _ t => t]
  rfl
/-- The rest has widths of 2 or more, so a small move of its centre moves it little. -/
theorem rest_near (sp : Splits M σ1 σ2) (hp : 0 < Γ.p) (e : Reals) {G : Pair → ℝ≥0∞} (hG : ∀ z, G z ≤ 1) :
    Near (7040 * (1 / 2 ^ Γ.p)) (mean (rest M σ1 σ2 e) G) (mean (rest M σ1 σ2 (gridPoint Γ.p (floors Γ.p e))) G) := by
  obtain ⟨p1, p2, l1, l2, w1, w2⟩ := sp
  have wide {a σ r : ℝ} (p : 0 < σ) (l : σ < a) (w : 2 * a ≤ σ * r) : 2 ≤ r := by nlinarith
  have l := sum_le (f := joined (-fracPart e)) (g := joined (-fracPart (gridPoint Γ.p (floors Γ.p e)))) fun i => by
    refine le_of_eq_of_le ?_ (frac_near hp e i)
    rcases i with i | i <;> exact congrArg abs (neg_sub_neg _ _)
  exact near_around (σ := perBlock √(M.a1 ^ 2 - σ1 ^ 2) √(M.a2 ^ 2 - σ2 ^ 2)) (s := 2) le_rfl
    (by rintro (i | i); exacts [wide p1 l1 w1, wide p2 l2 w2]) (u := joined (-fracPart e))
    (u' := joined (-fracPart (gridPoint Γ.p (floors Γ.p e)))) hG (by linarith)
theorem accepts_near (F : M.Fits) (sp : Splits M σ1 σ2) (hc : Caps M n cap) (U : M.Under S) (ok : Γ.Ok)
    (hv : ∀ A t, Law.Calls (idle n) (D A t) 0) (A b) :
    Near (7040 * (1 / 2 ^ Γ.p) + (7040 * (1 / 2 ^ Γ.p) + drift S (1 / 2 ^ Γ.p) cap (14 * S * (1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p))
      (accepts M σ1 σ2 D A b) (gridAccepts M σ1 σ2 Γ D A b) := by
  have S0 : 0 ≤ S := by linarith [(F.1 0).1, (U.1 0).1]
  rw [accepts, gridAccepts, mean_cells]
  refine .lintegral _ fun e => (rest_near sp ok.1 e fun _ => lift_le_one ..).trans (.mean _ fun ν _ => ?_) (by positivity)
    (by unfold drift; positivity)
  have := lift_near F U ok (calls_trimmed F hc hv) A e (b + image A ν)
  rwa [lift_trim, lifted_trim] at this
theorem onGrid_holds : OnGrid := by
  intro M F σ1 σ2 sp n cap hc S U Γ ok D hv
  have S2 : 2 ≤ S := by linarith [(F.1 0).1, (U.1 0).1]
  have near {β : Type} (χ : PMF β) (g : Mat → β → Vec 6 Fq) :=
    (Near.mean (unif Mat) fun A _ => Near.mean χ fun s _ => (accepts_near F sp hc U ok hv A (g A s)).trans
      (drawn_near ok A _) (by unfold drift; positivity) (by positivity)).toReal
      (by unfold drift; positivity) (mean_le _ fun _ _ => mean_le _ fun _ _ => accepts_le_one ..)
      (mean_le _ fun _ _ => mean_le _ fun _ _ => drawnAccepts_le_one ..)
  rw [mlwe_eq F, mlweG, mlwe_of _ _ _ win_onGrid, sub_sub_sub_comm]
  refine ((abs_sub _ _).trans (add_le_add (near (gauss₂ σ1 σ2) image) (near (unif _) fun _ t => t))).trans ?_
  rw [cutting, div_eq_mul_one_div (_ * S ^ 2), drift]
  generalize hδ : (1 / 2 ^ Γ.p : ℝ) = δ
  have δ0 : 0 ≤ δ := hδ ▸ by positivity
  have v0 : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
  have k : 28166 + 2 * (cap * (135 * S * (14 * S + 1 + 55 * cap) + 7042)) ≤ 2 ^ 20 * (cap + 1) ^ 2 * S ^ 2 := by
    have s4 : 4 ≤ S ^ 2 := by nlinarith
    have s2 : S ≤ S ^ 2 := by nlinarith
    nlinarith [mul_nonneg v0 (sub_nonneg.2 s2), mul_nonneg v0 (sub_nonneg.2 s4), mul_nonneg (sq_nonneg (cap : ℝ)) (sub_nonneg.2 s2), sq_nonneg (cap * S : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right k δ0]

/-! ## In the game -/
/-- On the rows, each key's term at toKey is at most that on the grid plus 2^-330. -/
theorem grid_key_le {N T U : ℕ} {C : Finset (Fin N)} (h : N ≤ 128) (ok : Γ.Ok) (hp : 512 ≤ Γ.p) (E)
    (𝒜 : Player (Rows.setting true N T U C) _) (τ : ℕ) : |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 E 𝒜 τ)| ≤
      |mlweG 25.2 5.6 (toKeyGrid Γ 25.28 6 25.2 5.6 E 𝒜 τ)| + 1 / 2 ^ 330 := by
  have := (onGrid_holds _ (keeps N T U C).1 _ _ (splits rfl rfl) _ _ (caps h) _ (keyOnGrid.2 ..) Γ ok (toLeak E 𝒜 τ)
    fun _ _ => Turn.idle_calls 𝒜).trans (cutting_le hp (by norm_num))
  exact sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans this)
theorem gridSolver : GridSolver := fun G I _ K S qI w N0 bd Γ a1 a2 σ1 σ2 τ =>
  solves_beside S N0 bd (J := Mat × Vec 6 Fq) (·.1) (fun j => leaking j.1 τ j.2) (won Past) (fun _ _ => rfl)
    (fun m j => ⟨fun _ => .act fun K h => by dsimp only [leaking]; split_ifs; exacts [h, fun _ _ _ _ => h],
      fun _ => putOff_within _ _, fun _ _ _ => .act fun K h => by
        dsimp only [leaking]; split_ifs; exacts [⟨Bool.toNat_le _, fun _ => h⟩, h, fun _ _ => h]⟩)
    (fun j => still_leaking j.1 τ j.2) (fun _ => start (G.machine a1 a2) σ1 σ2 Γ)
    (fun i x => ((i.1.2, i.2 + image i.1.2 x.1), (), x.2)) (fun _ => (G.machine a1 a2).walk Γ)
    fun _ _ => by unfold toKeyGrid onGrid toLeak; rfl
end Flurry.OneTarget
