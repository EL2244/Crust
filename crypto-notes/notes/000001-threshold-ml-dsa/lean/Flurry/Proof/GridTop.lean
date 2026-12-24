import Flurry.Proof.GridWalk
import Flurry.Proof.HintForm
import ShortLived.Proof.Kept
/-! # The reduction on the grid has nearly the advantage of the exact one -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function Finset
open scoped ENNReal
open Common
namespace Flurry.Bridged
open Common.Gauss Ladder
variable {M : Machine} {Γ : Grid} {S : ℝ} {D : Hinted Prop} {v : ℕ}

theorem mlwe_of (X : World.rom.Distinguisher (Vec 6 Fq)) (acc : Mat → Vec 6 Fq → ℝ≥0∞)
    (h : ∀ a b, win H (X a b) (fun _ => none) = acc a.2 b) : World.rom.mlwe65 X =
    (mean (unif Mat) fun A => mean Stock.key fun s => acc A (image A s)).toReal -
      (mean (unif Mat) fun A => mean (unif _) (acc A)).toReal := by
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
  rw [← pr Stock.key image, ← pr (unif _) fun _ t => t]
  rfl
variable (M Γ D)
/-- What follows the draw of the cells `g` and of the rest. -/
def lifted (A : Mat) (g : Pair) (b : Vec 6 Fq) : ℝ≥0∞ := mean (Γ.draw (M.wide (gridPoint Γ.p g))) fun j =>
  walked M Γ (D A (b + image A j)) (fun _ => none)
    ⟨M.first, Γ.keep [j, g] [] M.first (M.copy j (gridPoint Γ.p g)), [j, g], []⟩
def gridAccepts (A : Mat) (b : Vec 6 Fq) : ℝ≥0∞ :=
  mean (cells Γ.p M.a1 M.a2) fun g => mean (M.rest (gridPoint Γ.p g)) fun ν => lifted M Γ D A g (b + image A ν)
def drawnAccepts (A : Mat) (b : Vec 6 Fq) : ℝ≥0∞ := mean (Γ.draw (cells Γ.p M.a1 M.a2)) fun g =>
  mean (Γ.draw (M.rest (gridPoint Γ.p g))) fun ν => lifted M Γ D A g (b + image A ν)
theorem lifted_le_one (A g b) : lifted M Γ D A g b ≤ 1 := mean_le _ fun _ _ => walked_le_one ..
theorem drawnAccepts_le_one (A b) : drawnAccepts M Γ D A b ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => lifted_le_one ..
theorem win_onGrid (a : Rho × Mat) (b : Vec 6 Fq) : win H (M.onGrid Γ D a b) (fun _ => none) = drawnAccepts M Γ D a.2 b := by
  refine (win_sample_bind H (M.start Γ) _ _).trans ?_
  simp only [win_walk]
  change mean (M.start Γ) (fun x => walked M Γ (D a.2 (b + image a.2 x.1)) (fun _ => none) x.2) = _
  simp only [Machine.start, mean_bind', mean_pure', drawnAccepts, lifted, HintMlwe.image_add, add_assoc]
  rfl
variable {M Γ D}
theorem drawn_near (ok : Γ.Ok) (A b) : Near (1 / 2 ^ Γ.p + 1 / 2 ^ Γ.p) (gridAccepts M Γ D A b) (drawnAccepts M Γ D A b) :=
  (Near.mean _ fun _ _ => near_draw ok _ fun _ => lifted_le_one ..).trans
    (near_draw ok _ fun _ => mean_le _ fun _ _ => lifted_le_one ..) (by positivity) (by positivity)
theorem sum_le {f g : Place → ℝ} {δ : ℝ} (h : ∀ i, |f i - g i| ≤ δ) : ∑ i, |f i - g i| ≤ 2816 * δ := by
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [sum_const, card_univ, card_place, nsmul_eq_mul]; norm_num
theorem near_key {a1 a2 ε : ℝ} (h1 : 2 ≤ a1) (h2 : 2 ≤ a2) {u u' : Vec 5 ℝ × Vec 6 ℝ} {G : Pair → ℝ≥0∞} (hG : ∀ z, G z ≤ 1)
    (l : 40 * ∑ i, |joined u i - joined u' i| ≤ ε) :
    Near ε (mean (conv Stock.key (restAt a1 a2 u)) G) (mean (conv Stock.key (restAt a1 a2 u')) G) :=
  Near.mono ⟨key_near h1 h2 u u' hG, (key_near h1 h2 u' u hG).trans_eq
    (congrArg (fun x => _ + ENNReal.ofReal (40 * x)) (sum_congr rfl fun _ _ => abs_sub_comm _ _))⟩ l
theorem tight_keep {b : Precision} {V V' W : Copy} {z h : ℝ} (t : Tight b (V - V').ofLp z) (t' : Tight b (W - V').ofLp h) :
    Tight b (V - W).ofLp (z + h) := by
  refine (congrArg (Tight _ · _) ?_).mpr (t.sub t')
  simp only [WithLp.ofLp_sub]; abel
theorem lift_near (F : M.Fits) (U : M.Under S) (ok : Γ.Ok) (hv : ∀ A t, Law.Calls Sum.isRight (D A t) v) (A e b) :
    Near (7040 * (1 / 2 ^ Γ.p) + drift S (1 / 2 ^ Γ.p) v (14 * S * (1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p) (M.lift D A (fracPart e) b)
      (lifted M Γ D A (floors Γ.p e) b) := by
  set δ : ℝ := 1 / 2 ^ Γ.p
  have δ0 : 0 ≤ δ := by positivity
  have S0 : 0 ≤ S := by linarith [(F.1 0).1, (U.1 0).1]
  have ⟨_, ha1, ha2, hp1, hp2, w1, w2⟩ := F
  have ha : ∀ i, 2 ≤ perBlock M.a1 M.a2 i := by rintro (i | i); exacts [ha1, ha2]
  have hp : ∀ i, 0 < perBlock M.π1 M.π2 i ∧ perBlock M.π1 M.π2 i ≤ S := by rintro (i | i); exacts [⟨hp1, U.2.1⟩, ⟨hp2, U.2.2⟩]
  have hw : ∀ i, 4 ≤ perBlock M.π1 M.π2 i ^ 2 - perBlock M.a1 M.a2 i ^ 2 := by rintro (i | i); exacts [w1, w2]
  have hP : ∀ i, 0 < 1 / perBlock M.a1 M.a2 i ^ 2 - 1 / perBlock M.π1 M.π2 i ^ 2 := fun i =>
    sub_pos.2 (one_div_lt_one_div_of_lt (pow_pos (by linarith [ha i]) 2) (by linarith [hw i]))
  have near := frac_near ok.1 e
  set f := joined (fracPart e); set f' := joined (fracPart (gridPoint Γ.p (floors Γ.p e)))
  refine ((near_around (u := f) (u' := f') (s := 2) le_rfl (fun i => Real.le_sqrt_of_sq_le (by linarith [hw i]))
    (fun _ => bridged_le_one M _ _ _ _) (by linarith [sum_le fun i => abs_sub_comm (f i) _ ▸ near i])).trans
    (.mean _ fun j _ => walk_near F U ok _ v _ ⟨M.first, Γ.keep [j, floors Γ.p e] [] M.first (M.copy j (gridPoint Γ.p (floors Γ.p e))),
      [j, floors Γ.p e], []⟩ _ (14 * S * δ + δ) (PosDef.diagonal hP) (by positivity)
      (tight_keep (b := M.first) (V' := M.copy j (gridPoint Γ.p (floors Γ.p e))) (z := 14 * S * δ) (h := δ)
        (tight_diagonal hP (by positivity) ?_) (ok.2.2.1 _ _ M.first _ (PosDef.diagonal hP))) (hv _ _)) (by positivity) (by unfold drift; positivity)).trans
    (near_draw ok _ fun _ => walked_le_one ..) (by unfold drift; positivity) δ0
  refine (sum_le_sum (g := fun _ => δ ^ 2 * S ^ 2 / 16) fun i _ => ?_).trans ?_
  · have n : (f' i - f i) ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 (near i)).1 (abs_le.1 (near i)).2
    have a := ha i; have p := hp i; have w := hw i
    have e : ∀ x : ℝ, (x - f i) / perBlock M.a1 M.a2 i ^ 2 - (x - f' i) / perBlock M.a1 M.a2 i ^ 2 =
        (f' i - f i) / perBlock M.a1 M.a2 i ^ 2 := fun x => by ring
    refine (congrArg (· ^ 2 / _) (e _)).trans_le ?_
    generalize perBlock M.a1 M.a2 i = a' at *; generalize perBlock M.π1 M.π2 i = π at *
    have a0 : 0 < a' := by linarith
    have p0 := p.1
    have w0 : 0 < π ^ 2 - a' ^ 2 := by linarith
    rw [show ((f' i - f i) / a' ^ 2) ^ 2 / (1 / a' ^ 2 - 1 / π ^ 2) = (f' i - f i) ^ 2 * π ^ 2 / (a' ^ 2 * (π ^ 2 - a' ^ 2)) by
      field_simp]
    exact div_le_div₀ (by positivity) (mul_le_mul n (pow_le_pow_left₀ p0.le p.2 2) (by positivity) (by positivity)) (by norm_num)
      (by nlinarith)
  · rw [sum_const, card_univ, card_place, nsmul_eq_mul]; push_cast
    nlinarith [sq_nonneg (δ * S)]
theorem real_near (F : M.Fits) (U : M.Under S) (ok : Γ.Ok) (hv : ∀ A t, Law.Calls Sum.isRight (D A t) v) (A : Mat) :
    Near (112640 * (1 / 2 ^ Γ.p) + (7040 * (1 / 2 ^ Γ.p) + drift S (1 / 2 ^ Γ.p) v (14 * S * (1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p))
      (mean Stock.key fun s => accepts M D A (image A s)) (mean Stock.key fun s => gridAccepts M Γ D A (image A s)) := by
  have S0 : 0 ≤ S := by linarith [(F.1 0).1, (U.1 0).1]
  have sum (u) (G : Vec 6 Fq → ℝ≥0∞) : (mean Stock.key fun s => mean (restAt M.a1 M.a2 u) fun ν => G (image A s + image A ν)) =
      mean (conv Stock.key (restAt M.a1 M.a2 u)) fun w => G (image A w) := by
    simp only [conv, mean_bind', mean_pure', HintMlwe.image_add]; rfl
  simp only [accepts, gridAccepts]
  rw [← lintegral_mean _ _ fun s => measurable_inner F D A (image A s), mean_comm, mean_cells]
  refine .lintegral _ fun e => ?_
  have l : 40 * ∑ i, |joined (-fracPart e) i - joined (-fracPart (gridPoint Γ.p (floors Γ.p e))) i| ≤ 112640 * (1 / 2 ^ Γ.p) := by
    have := sum_le (f := joined (-fracPart e)) (g := joined (-fracPart (gridPoint Γ.p (floors Γ.p e)))) fun i => by
      refine le_of_eq_of_le ?_ (frac_near ok.1 e i)
      rcases i with i | i <;> exact congrArg abs (neg_sub_neg _ _)
    linarith
  have one (w) : M.lift D A (fracPart e) (image A w) ≤ 1 := lift_le_one ..
  rw [Machine.rest, sum _ (lifted M Γ D A (floors Γ.p e))]
  refine (sum _ (M.lift D A (fracPart e))).symm ▸ ?_
  exact (near_key F.2.1 F.2.2.1 one l).trans
    (.mean _ fun w _ => lift_near F U ok hv A e _) (by positivity) (by unfold drift; positivity)
theorem uniform_near (F : M.Fits) (U : M.Under S) (ok : Γ.Ok) (hv : ∀ A t, Law.Calls Sum.isRight (D A t) v) (A : Mat) :
    Near (7040 * (1 / 2 ^ Γ.p) + drift S (1 / 2 ^ Γ.p) v (14 * S * (1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p) + 1 / 2 ^ Γ.p)
      (mean (unif _) (accepts M D A)) (mean (unif _) (gridAccepts M Γ D A)) := by
  have free (p : PMF Pair) (G : Vec 6 Fq → ℝ≥0∞) : (mean (unif _) fun b => mean p fun ν => G (b + image A ν)) = mean (unif _) G := by
    rw [mean_comm]
    exact (mean_congr _ fun ν _ => (mean_unif_equiv (Equiv.addRight (image A ν)) _)).trans (mean_const _ _)
  unfold accepts gridAccepts
  rw [← lintegral_mean _ _ fun b => measurable_inner F D A b, mean_comm, mean_cells]
  refine .lintegral _ fun e => ?_
  rw [free, free]
  exact .mean _ fun b _ => lift_near F U ok hv A e b
theorem onGrid : OnGrid := by
  refine ⟨⟨cut_stores, above_ok⟩, fun M F S U Γ ok D v hv => ?_⟩
  have S2 : 2 ≤ S := by linarith [(F.1 0).1, (U.1 0).1]
  have r := (Near.mean (unif Mat) fun A _ => (real_near F U ok hv A).trans (.mean _ fun _ _ => drawn_near ok A _)
    (by unfold drift; positivity) (by positivity)).toReal (by unfold drift; positivity)
    (mean_le _ fun _ _ => mean_le _ fun _ _ => accepts_le_one ..) (mean_le _ fun _ _ => mean_le _ fun _ _ => drawnAccepts_le_one ..)
  have u := (Near.mean (unif Mat) fun A _ => (uniform_near F U ok hv A).trans (.mean _ fun _ _ => drawn_near ok A _)
    (by unfold drift; positivity) (by positivity)).toReal (by unfold drift; positivity)
    (mean_le _ fun _ _ => mean_le _ fun _ _ => accepts_le_one ..) (mean_le _ fun _ _ => mean_le _ fun _ _ => drawnAccepts_le_one ..)
  rw [mlwe_eq F, mlwe_of _ _ (win_onGrid M Γ D), sub_sub_sub_comm]
  refine ((abs_sub _ _).trans (add_le_add r u)).trans ?_
  rw [cutting, div_eq_mul_one_div (_ * S ^ 2), drift]
  generalize hδ : (1 / 2 ^ Γ.p : ℝ) = δ
  have δ0 : 0 ≤ δ := hδ ▸ by positivity
  have v0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have k : 126726 + 2 * (v * (135 * S * (14 * S + 1 + 55 * v) + 7042)) ≤ 2 ^ 20 * (v + 1) ^ 2 * S ^ 2 := by
    have s4 : 4 ≤ S ^ 2 := by nlinarith
    have s2 : S ≤ S ^ 2 := by nlinarith
    nlinarith [mul_nonneg v0 (sub_nonneg.2 s2), mul_nonneg v0 (sub_nonneg.2 s4), mul_nonneg (sq_nonneg (v : ℝ)) (sub_nonneg.2 s2), sq_nonneg (v * S : ℝ)]
  nlinarith [mul_le_mul_of_nonneg_right k δ0]
theorem Form.spare {M : Machine} {P1 P2 B μ : ℝ} {T S b} (form : Form M P1 P2 T S b) (h1 : 2 < (M.row T).σ1) (h2 : 2 < (M.row T).σ2)
    (b1 : B / ((M.row T).σ1 ^ 2 - 4) + μ ≤ P1) (b2 : B / ((M.row T).σ2 ^ 2 - 4) + μ ≤ P2) (hS : ∀ j, S (Challenge.zeta j) ≤ B) :
    (b - μ • (1 : Precision)).PosSemidef := by
  have s1 : 0 < (M.row T).σ1 ^ 2 - 4 := by nlinarith
  have s2 : 0 < (M.row T).σ2 ^ 2 - 4 := by nlinarith
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian, form.1], fun y => ?_⟩
  rw [star_trivial, sub_mulVec, dotProduct_sub, form.2, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have e1 := div_le_div_of_nonneg_right (energy_le hS fun i => y (.inl i)) s1.le
  have e2 := div_le_div_of_nonneg_right (energy_le hS fun i => y (.inr i)) s2.le
  rw [mul_div_right_comm] at e1 e2
  have n1 : 0 ≤ ∑ i, y (.inl i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ ∑ i, y (.inr i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : y ⬝ᵥ y = ∑ i, y (.inl i) ^ 2 + ∑ i, y (.inr i) ^ 2 := by simp only [dotProduct, Fintype.sum_sum_type, sq]
  have m1 := mul_le_mul_of_nonneg_right b1 n1
  have m2 := mul_le_mul_of_nonneg_right b2 n2
  rw [e]; linarith
theorem margin : Margin := by
  intro M T B μ xs h1 h2 hT hB b1 b2
  have form : Form M (1 / M.a1 ^ 2 - 1 / M.π1 ^ 2) (1 / M.a2 ^ 2 - 1 / M.π2 ^ 2) T
      (fun ζ => (xs.map fun x => 1 / x.k * Challenge.spec x.c ζ).sum) (xs.foldr M.less M.first) := by
    clear hB
    induction xs with
    | nil => exact first_eq ▸ form_start M _ _ T
    | cons x xs ih =>
      obtain rfl := hT x List.mem_cons_self
      simpa only [List.map_cons, List.sum_cons, add_comm, List.foldr_cons] using (ih fun y hy => hT y (List.mem_cons_of_mem _ hy)).step
  have hS (j) : (xs.map fun x => 1 / x.k * Challenge.spec x.c (Challenge.zeta j)).sum ≤ B := by
    obtain ⟨i, hi⟩ := ShortLived.spec_zeta j
    simpa only [hi, one_div_mul_eq_div] using hB i
  exact form.spare h1 h2 b1 b2 hS
end Flurry.Bridged
