import Ml87.Glaze.Moulin.Proof.Engine.HintLinePost
import Ml87.Glaze.Moulin.Proof.Engine.HintLoss
import Ml87.Glaze.Moulin.Proof.Engine.HintPaid
-- A copy of `Moulin.Proof.Engine.HintStep`, cut to what is used here, with no constant changed.
open Common.Coin Common.Subgaussian
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Matrix
open _root_.Common (gauss)
variable {G : Setup} {α σ ι : Type} [Fintype ι] {d : ι → ℕ} (h : Network G σ) (g : α → σ → ℝ≥0∞)

def masked (x : ι → O) : Answers ι := fun _ l _ d' f =>
  ((Common.Subgaussian.pi fun _ : Coord d' => gauss l.aim.1 l.aim.2).map build).map (f x + ·)
def fromReal (d : ι → ℕ) (a : ℕ) (μ : List ℝ) (b : Coord d → ℝ) : Answers ι := fun j l _ d' f =>
  (rounding (rows d d' f) (root d d' f l.aim.1 (a ^ 2 / μ.getD j 0)) b).map build
def late (a : ℕ) (μ : List ℝ) (x : Coord d → ℤ) : Answers ι := fun j l m d' f =>
  (Common.Subgaussian.pi fun _ : Coord d => fine (a / √(μ.getD j 0))).bind fun y => fromReal d a μ ((fun k => (x k : ℝ)) + y) j l m d' f

omit [Fintype ι] in
theorem worth_on (x : ι → O) (p : Prog (Asked G ι) Asked.Reply (Option α)) (s : σ) :
    worth true h (hintsOn x p) s g = paid h g (masked x) p s :=
  worth_served h g _ _ (fun _ => rfl) (fun _ l _ d' f => by
    simpa only [masked, PMF.map_comp, Function.comp_def] using (gives_list d' l).map fun y => (f x + y, ())) p s
theorem worth_from (H : Hidden d) (p : Prog (Asked G ι) Asked.Reply (Option α)) (s : σ) :
    worth true h (hintsFrom H p) s g = paid h g (fun j => fromReal d H.a H.μ (H.χ j) j) p s :=
  worth_served h g _ _ (fun _ => rfl) (fun j l _ d' f => by
    simpa only [fromReal, PMF.map_comp, Function.comp_def, Option.getD_some] using
      (gives_hint H j l d' f).map fun y => (y.getD 0, ())) p s

theorem late_close {a : ℕ} (ha : 0 < a) {μ : List ℝ} (hμ : ∀ x ∈ μ, 0 < x ∧ x ≤ 1) (x : Coord d → ℤ) (j : ℕ) (l : Dist)
    (m : ℕ) (d' : Fin m → ℕ) (f : (ι → O) → Fin m → O) (hf : Fair d a μ j l d' f) :
    Close (ENNReal.ofReal (spreadOf 2.5 * spreadOf 8) ^ (∑ r, 16384 / d' r) *
      .ofReal (spreadOf 8 ^ Fintype.card (Coord d))) (late a μ x j l m d' f) (masked (build x) j l m d' f) := by
  obtain ⟨hj, h0, h3, h150, hd, hadd, hin, hnorm⟩ := hf
  obtain ⟨hb0, hb1⟩ : 0 < μ.getD j 0 ∧ μ.getD j 0 ≤ 1 := hμ _ (by simp [hj])
  obtain ⟨t, ht, ht'⟩ := image_rows hd hadd hin x
  have hs : l.aim.1 ≠ 0 := by linarith
  have hσ : (1 : ℝ) ≤ a / √(μ.getD j 0) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hb0), one_mul]
    exact (Real.sqrt_le_one.2 hb1).trans (by exact_mod_cast ha)
  have hW := root_spec hd hadd hin hb0 h3 hnorm
  have hc := (rounding_close (rows d d' f) (root d d' f l.aim.1 (a ^ 2 / μ.getD j 0)) (fun k => (x k : ℝ)) h3 h150 hσ
    (by rw [div_pow, Real.sq_sqrt hb0.le]; convert hW)).map build
  have h1 : 0 ≤ spreadOf 2.5 * spreadOf 8 :=
    mul_nonneg (zero_le_one.trans (one_le_spreadOf (by norm_num))) (zero_le_one.trans (one_le_spreadOf (by norm_num)))
  have hm : masked (build x) j l m d' f = (Common.Subgaussian.pi fun r => gauss l.aim.1 ((rows d d' f *ᵥ fun k => (x k : ℝ)) r)).map build := by
    have (r : Coord d') : gauss l.aim.1 ((rows d d' f *ᵥ fun k => (x k : ℝ)) r) = (gauss l.aim.1 0).map (· + t r) := by
      rw [← gauss_shift hs, zero_add, ht']
    simp only [this, pi_map, masked, PMF.map_comp, h0, ht]
    congr 1
    funext y
    exact (add_comm _ _).trans (build_add y t).symm
  rw [ENNReal.ofReal_mul (pow_nonneg h1 _), ENNReal.ofReal_pow h1, PMF.map_bind, ← hm] at hc
  rw [Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  exact hc
end Moulin.Engine.Hint
