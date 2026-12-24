import Flurry.Proof.StrongRead
import Flurry.Proof.Base.SgTwoCore
import Common.Tools.Verify
import Common.Prog
import Common.Oracle
import Common.Laws
import Common.Basic
import Common.OracleGames.Proof.Move
import Common.Dist
import Common.Tools.Mean
import Common.Tools.Law
import Common.OracleGames.Proof.Mean
import Common.MLDSA
import Common.Coin
import Common.OracleGames.Statement.Base
/-! # The one-more form: two signatures at one point solve MSIS, and else the wrapper wins -/
noncomputable section
open Common
namespace Flurry.Strong
open Classical Finset Function MeasureTheory
open scoped ENNReal
variable {G : Setting} {Z Z' σ φ α β : Type} {V : Z → Type} {V' : Z' → Type} {w : ℕ}

/-! ## Laws -/
theorem aside_map' (ν : (z : Z') → PMF (V' z)) (f : α → β) (p : Prog (Z ⊕ Z') (Two V V') α) :
    aside ν (f <$> p) = f <$> aside ν p := by
  have e := Law.serve_bind (h := keeps (V := V) ν) p (fun a => pure (f a)) fun _ => none
  unfold aside
  rw [map_eq_pure_bind f p]
  erw [e]
  show Prod.fst <$> (_ >>= fun r : α × _ => pure (f r.1, r.2)) = _
  simp only [bind_pure_comp, Functor.map_map]
def lowLaw : (z : Bytes ⊕ GIn G) → PMF (Low G z) | .inl _ => unif Out | .inr x => x.law
instance (z : Bytes ⊕ GIn G) : Countable (Low G z) := by
  rcases z with _ | x
  · exact inferInstanceAs (Countable Out)
  · exact inferInstanceAs (Countable x.Ans)
theorem Pr_low (p : Prog (Bytes ⊕ GIn G) (Low G) Prop) :
    Pr (aside GIn.law p) = (lazy lowLaw p (fun _ => none) True).toReal := by
  rw [Pr, older.1]
  refine congrArg (fun l : PMF Prop => (l True).toReal) ((Common.moved _ _ _ _ _ _ _ p _ _).trans ?_)
  congr 1 <;> funext z <;> cases z <;> rfl
theorem Pr_le_add {p p₁ p₂ : Prog (Bytes ⊕ GIn G) (Low G) Prop}
    (h : ∀ g, mean (Common.fixed g p) ind ≤ mean (Common.fixed g p₁) ind + mean (Common.fixed g p₂) ind) :
    Pr (aside GIn.law p) ≤ Pr (aside GIn.law p₁) + Pr (aside GIn.law p₂) := by
  let _ : ∀ z, MeasurableSpace (Low G z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (Low G z) := fun _ => ⟨fun _ => trivial⟩
  have e : ∀ q : Prog (Bytes ⊕ GIn G) (Low G) Prop,
      lazy lowLaw q (fun _ => none) True = ∫⁻ g, avg (Common.fixed g q) ind ∂whole lowLaw :=
    fun q => (mean_ind_true _).symm.trans (lazy_eq_integral lowLaw q ind fun _ => none)
  rw [Pr_low, Pr_low, Pr_low, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  rw [e, e, e, ← lintegral_add_left (measurable_fixed p₁ ind)]
  exact lintegral_mono h
/-- The mean of ψ after a run and its last check, at a fixed oracle. -/
theorem mean_play (g : (z : Z) → V z) (c : Code G σ V) (A : Mat) (s : σ) (𝒜 : Player G φ) (last : Last G φ σ V α)
    (ψ : α → ℝ≥0∞) : mean (Common.fixed g (play c A s 𝒜 last)) ψ = mean (unif Rho) fun rho => worth (atFixed g c rho A)
      (fun f x => mean (Common.fixed g (last rho f x.2)) fun r => ψ (r.1 x.1 r.2)) (𝒜 rho A) (.empty, s) := by
  simp only [play, fx_bind, fx_sample, mean_bind, worth, fixed_serve, fx_pure, mean_pure]
  rfl

/-! ## Two signatures at one point -/
/-- A solution of MSIS at the bounds of ML-DSA-65. -/
def Two.Sol (A : Mat) (y : Vec 5 Fq × Vec 6 Fq) : Prop :=
  y ≠ 0 ∧ A.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧ size (centred y.2) ≤ 1047554
/-- What toMsis gives. -/
def twin (A : Mat) (f : Many G w) (x : Fin f.m → Read) : Vec 5 Fq × Vec 6 Fq :=
  let d := epsilon fun d => ∃ i j, i ≠ j ∧ (x i).2.1 = (x j).2.1 ∧ d = (f.sig i).z - (f.sig j).z
  (d, -A.app d)
theorem twin_solves {F : Bytes → Out} {rho A} {f : Many G w} (ok : allBy F rho A f) (hA : f.pk.A = A)
    (two : ¬ Injective fun i => (pointsBy F f i).2.1) : Two.Sol A (twin A f (pointsBy F f)) := by
  have ex : ∃ d, ∃ i j, i ≠ j ∧ (pointsBy F f i).2.1 = (pointsBy F f j).2.1 ∧ d = (f.sig i).z - (f.sig j).z := by
    simp only [Injective, not_forall] at two
    obtain ⟨i, j, e, ne⟩ := two
    exact ⟨_, i, j, ne, e, rfl⟩
  obtain ⟨i, j, ne, e, hx⟩ := epsilon_spec ex
  obtain ⟨s1, c1⟩ := ok.1 i
  obtain ⟨s1', c1'⟩ := ok.1 j
  have e' : w1At f.pk (f.sig i) (F (f.sig i).ct) = w1At f.pk (f.sig j) (F (f.sig j).ct) := e
  have hct : (f.sig j).ct = (f.sig i).ct := by rw [c1, c1', e']
  rw [hct] at e'
  have hz : (f.sig i).z ≠ (f.sig j).z := fun hz => by
    have hh := Common.hints_eq hz e'
    have : f.sig i = f.sig j := by
      clear * - hz hh hct
      generalize f.sig i = a at *; generalize f.sig j = b at *
      cases a; cases b; cases hz; cases hh; cases hct; rfl
    exact ne (ok.2.1 this)
  show Two.Sol A (epsilon fun d => ∃ i j, i ≠ j ∧ (pointsBy F f i).2.1 = (pointsBy F f j).2.1 ∧
    d = (f.sig i).z - (f.sig j).z, _)
  rw [hx]
  exact Flurry.Strong.Two.solution hA e' s1 s1' hz

/-! ## The split -/
theorem msis_eq (𝒜 : Player G (Many G w)) : World.rom.msis65 (toMsis 𝒜) = Pr (aside GIn.law do
    let a ← sample (unif (Rho × Mat)); let p ← sample (unif _)
    Two.Sol a.2 <$> play (real a.2) a.2 ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (readingAll (real a.2) a.2 fun f _ x _ _ => twin a.2 f x)) := by
  unfold World.msis65 World.msis
  refine (World.rom_pr _).trans (congrArg Pr ?_)
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun p => ?_))
  refine Eq.trans ?_ (aside_map' GIn.law (Two.Sol a.2) (play (real a.2) a.2 ⟨(pairKey · p), 0, 0, 0⟩ 𝒜
    (readingAll (real a.2) a.2 fun f _ x _ _ => twin a.2 f x))).symm
  rw [map_eq_pure_bind]; rfl
theorem mean_snd (F : Mat → ℝ≥0∞) : mean (unif (Rho × Mat)) (fun a => F a.2) = mean (unif Mat) F := by
  rw [unif_prod]; simp only [mean_bind, mean_map, mean_const]
theorem real_fips (g : (z : Bytes ⊕ GIn G) → Low G z) (A : Mat) (y) :
    Gives g (fun _ => True) _ ((real (G := G) A).callH y) (g (.inl y)) :=
  gives_fips (c := real A) (F := fun y => g (.inl y)) (fun _ _ _ => rfl) (fun _ _ _ _ => trivial) y
theorem split (𝒜 : Player G (Many G w)) :
    odds 𝒜 Beyond ≤ (if 1 < w then World.rom.msis65 (toMsis 𝒜) else 0) + Flurry.odds (wrap 𝒜) Past := by
  have key (W : Mat → Vec 5 Fq × Vec 6 Fq → Prop) (hW : ∀ (F : Bytes → Out) rho A (f : Many G w), allBy F rho A f → f.pk.A = A →
      ¬ Injective (fun i => (pointsBy F f i).2.1) → W A (twin A f (pointsBy F f))) :
      odds 𝒜 Beyond ≤ Pr (aside GIn.law do
        let a ← sample (unif (Rho × Mat)); let p ← sample (unif _)
        W a.2 <$> play (real a.2) a.2 ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (readingAll (real a.2) a.2 fun f _ x _ _ => twin a.2 f x)) +
        Flurry.odds (wrap 𝒜) Past := by
    refine Pr_le_add fun g => ?_
    simp only [fx_bind, fx_sample, fx_map, mean_bind, mean_map, mean_play]
    rw [mean_snd fun A => mean (unif (Party G → Party G → PairKey)) fun p => mean (unif Rho) fun rho =>
      worth (atFixed g (real A) rho A) (fun f x => mean (Common.fixed g
        (readingAll (real A) A (fun f _ x _ _ => twin A f x) rho f x.2)) fun r => ind (W A (r.1 x.1 r.2))) (𝒜 rho A)
        (.empty, ⟨(pairKey · p), 0, 0, 0⟩)]
    simp only [← mean_add]
    refine mean_mono _ fun A _ => mean_mono _ fun p _ => mean_mono _ fun rho _ => ?_
    rw [worth_wrap _ (fun _ y => g (.inl y)) (atFixed_f (c := real A) (F := fun _ y => g (.inl y)) (fun _ _ => rfl) rho A)]
    simp only [worth, ← mean_add]
    refine mean_mono _ fun r _ => ?_
    obtain ⟨f, m, K⟩ := r
    obtain ⟨_, -, e1⟩ := gives_readingAll (real_fips g A) A (fun f ok _ m _ => Beyond f ok m) rho f K trivial
    obtain ⟨_, -, e2⟩ := gives_readingAll (real_fips g A) A (fun f _ x _ _ => twin A f x) rho f K trivial
    obtain ⟨_, -, e3⟩ := gives_reading (real_fips g A) A (fun f ok _ m _ => Past f ok m) rho
      (wrapped (fun y => g (.inl y)) rho A f) K trivial
    dsimp only
    rw [e1, e2, e3, mean_pure, mean_pure, mean_pure]
    refine (ind_mono fun h => ?_).trans (ind_or_le _ _)
    obtain ⟨hb, ok, hm⟩ := h
    by_cases a : Apart (fun y => g (.inl y)) rho A f
    · exact .inr ⟨hb, by simpa only [wrapped, if_pos a, List.length_replicate] using hm⟩
    · refine .inl ?_
      by_contra n
      exact a ⟨ok.1, ok.2.2.1, fun e => ⟨ok.2.2.2 e, by_contra fun two => n (hW _ rho A f ok (ok.2.2.2 e) two)⟩⟩
  split_ifs with hw
  · rw [msis_eq]; exact key Two.Sol fun F rho A f => twin_solves
  · refine (key (fun _ _ => False) fun F rho A f _ _ two => two fun i j _ => Fin.ext (by
      have := f.few; have := i.isLt; have := j.isLt; omega)).trans (add_le_add (le_of_eq ?_) le_rfl)
    have := Pr_le_add (G := G) (p₁ := pure False) (p₂ := pure False) (p := do
      let a ← sample (unif (Rho × Mat)); let p ← sample (unif _)
      (fun _ => False) <$> play (real a.2) a.2 ⟨(pairKey · p), 0, 0, 0⟩ 𝒜
        (readingAll (real a.2) a.2 fun f _ x _ _ => twin a.2 f x)) fun g => by
      simp [fx_bind, fx_map, mean_bind, mean_map, ind]
    refine le_antisymm (this.trans ?_) ENNReal.toReal_nonneg
    rw [Pr_low, lazy_pure, PMF.pure_apply_of_ne _ _ (by simp)]; simp
end Flurry.Strong
