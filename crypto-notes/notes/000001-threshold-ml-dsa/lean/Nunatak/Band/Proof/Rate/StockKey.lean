import Nunatak.Band.Statement.StockKey
import Nunatak.Band.Proof.Rate.Line
import Nunatak.Band.Proof.Rate.LowMean
import Nunatak.Band.Proof.FromStart
import Nunatak.Band.Proof.Small
import Nunatak.Proof.Rate.StockKey
/-! # A number in the mean over keys

For one seed and key, the calm share and the chance to sign are bounded below by linear functions of the mean size of `c t₀`. Over
a uniform table `t` is uniform for most keys, the challenge reads `t₁` alone, and the mean size is at most `20,650,000`. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Function Common Common.Regularity RateProof
open Finset hiding image
open Nunatak.Protocol (Party Roles Signer lackedBy Corruption ModPair keyPieceAt Eta seedMu pr_seeded pr_fixed pr_mem
  fixedLaw_bind fixedLaw_sample fixedLaw_pure mean_linear entry_table expect_linear sum_update_piece)
open Nunatak.Protocol.RateProof (key_mean_le)
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal

/-- The size on a scale `d`, capped at 1. -/
def loadAt (d : ℝ) (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : ℝ := min 1 (sizeAt H mu t / d)
/-- Its mean over the key, at a seed and a matrix. -/
def keyLoad (d : ℝ) (H : Bytes → Out) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (rho : Rho) (A : Mat) : ℝ :=
  (mean Stock.key fun s => .ofReal (loadAt d H (seedMu H msg rho (high (image A s))) (image A s))).toReal

theorem loadAt_mem {d : ℝ} (hd : 0 < d) (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) :
    0 ≤ loadAt d H mu t ∧ loadAt d H mu t ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (sizeAt_nonneg H mu t) hd.le), min_le_left _ _⟩

theorem load_uniform {d : ℝ} (hd : 0 < d) (H : Bytes → Out) (mu : Vec 6 (Fin 1024) → Bytes) :
    𝔼 t : Vec 6 Fq, loadAt d H (mu (high t)) t ≤ 20650000 / d := by
  refine (expect_le_expect fun t _ => min_le_right _ _).trans ?_
  rw [← expect_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  unfold sizeAt
  rw [expect_comm]
  exact expect_le univ_nonempty fun w1 _ => size_mean fun t1 => H (ctOf H (mu t1) w1)

theorem keyLoad_table {d : ℝ} (hd : 0 < d) (H : Bytes → Out) (msg : Rho → Vec 6 (Fin 1024) → Bytes) :
    𝔼 E : Rho → Mat, 𝔼 rho, keyLoad d H msg rho (E rho) ≤ 20650000 / d + 256 / 9 ^ 5 :=
  entry_table (keyLoad d H msg) _ fun rho =>
    (key_mean_le (fun t => loadAt d H (seedMu H msg rho (high t)) t) (fun _ => (loadAt_mem hd _ _ _).1)
      fun _ => (loadAt_mem hd _ _ _).2).trans (add_le_add (load_uniform hd H (seedMu H msg rho)) le_rfl)

/-- A bound for each seed and short key passes to the mean over the table, the seed and the key. -/
theorem table_ge {d k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (H : Bytes → Out) (msg : Rho → Vec 6 (Fin 1024) → Bytes)
    (u : (E : Rho → Mat) → Rho × Mat → Pair → (World.plain H E).Prog Prop) (ε : Mat → ℝ) (e : ℝ) (ε0 : ∀ A, 0 ≤ ε A)
    (he : 𝔼 A, ε A ≤ e)
    (h : ∀ E rho s, size s.1 ≤ 4 → size s.2 ≤ 4 → k * (1 - loadAt d H (seedMu H msg rho (high (image (E rho) s)))
      (image (E rho) s)) - ε (E rho) ≤ (World.plain H E).Pr (u E (rho, E rho) s)) :
    k * (1 - (20650000 / d + 256 / 9 ^ 5)) - e ≤ 𝔼 E : Rho → Mat,
      (World.plain H E).Pr (do let a ← (World.plain H E).matrix; let s ← sample Stock.key; u E a s) := by
  have one (E : Rho → Mat) (rho : Rho) : k ≤
      (mean Stock.key fun s => .ofReal ((World.plain H E).Pr (u E (rho, E rho) s))).toReal +
        k * keyLoad d H msg rho (E rho) + ε (E rho) := by
    have m := mean_linear Stock.key (fun _ => 1) (fun s => (World.plain H E).Pr (u E (rho, E rho) s))
      (fun s => loadAt d H (seedMu H msg rho (high (image (E rho) s))) (image (E rho) s)) k k (ε (E rho)) hk hk (ε0 _)
      (fun _ => pr_mem H E _) (fun _ => loadAt_mem hd _ _ _) fun s hs => by
        linarith [h E rho s (Stock.key_short hs).1 (Stock.key_short hs).2]
    rwa [mean_const, ENNReal.toReal_ofReal zero_le_one, mul_one] at m
  have all := expect_le_expect (s := univ) fun (E : Rho → Mat) _ => expect_le_expect (s := univ) fun rho _ => one E rho
  simp only [expect_add_distrib, ← mul_expect, expect_const univ_nonempty, ← pr_seeded] at all
  have l := mul_le_mul_of_nonneg_left (keyLoad_table hd H msg) hk
  have t := entry_table (ι := Rho) (fun _ A => ε A) e fun _ => he
  linarith

/-- Markov's bound on the calm share. -/
theorem calm_ge (H : Bytes → Out) (E : Rho → Mat) (mu : Bytes) (t : Vec 6 Fq) :
    1 - loadAt 21504000 H mu t ≤ (World.plain H E).Pr (do
      let w1 ← sample (unif (Vec 6 (ZMod 16)))
      pure (Calm t (cOf H mu w1))) := by
  have e : (World.plain H E).Pr (do
      let w1 ← sample (unif (Vec 6 (ZMod 16)))
      pure (Calm t (cOf H mu w1))) = 𝔼 w1 : Vec 6 (ZMod 16), (ind (Calm t (cOf H mu w1))).toReal := by
    rw [pr_fixed]
    simp only [fixedLaw_bind, fixedLaw_sample, fixedLaw_pure, mean_bind, mean_pure]
    exact toReal_mean_unif' fun _ => ind_le_one _
  have m : 1 - sizeAt H mu t / 21504000 ≤ 𝔼 w1 : Vec 6 (ZMod 16), (ind (Calm t (cOf H mu w1))).toReal := by
    rw [sizeAt, expect_div, ← expect_const (s := (univ : Finset (Vec 6 (ZMod 16)))) univ_nonempty (1 : ℝ), ← expect_sub_distrib]
    refine expect_le_expect fun w1 _ => ?_
    have z : (0 : ℝ) ≤ ((∑ k, |scale (cOf H mu w1) (low t) k| : ℤ) : ℝ) := Int.cast_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    by_cases c : Calm t (cOf H mu w1)
    · rw [show (ind (Calm t (cOf H mu w1))).toReal = 1 by simp [ind, c]]
      linarith
    · have c' : (21504000 : ℝ) ≤ ((∑ k, |scale (cOf H mu w1) (low t) k| : ℤ) : ℝ) := by exact_mod_cast (not_le.1 c).le
      linarith [ENNReal.toReal_nonneg (a := ind (Calm t (cOf H mu w1)))]
  have p := (pr_mem H E (do
      let w1 ← sample (unif (Vec 6 (ZMod 16)))
      pure (Calm t (cOf H mu w1)))).1
  unfold loadAt
  rcases le_total 1 (sizeAt H mu t / 21504000) with l | l
  · rw [min_eq_left l]; linarith
  · rw [min_eq_right l]; linarith

/-- **The calm share in the mean.** -/
theorem calmMean : CalmMean := by
  intro H msg
  refine le_trans (by norm_num) (table_ge (d := 21504000) (k := 1) (by norm_num) zero_le_one H msg
    (fun E a s => do
      let w1 ← sample (unif (Vec 6 (ZMod 16)))
      pure (Calm (image a.2 s) (cOf H (fixedMu H (.of a (image a.2 s)) (msg a.1 (high (image a.2 s)))) w1)))
    (fun _ => 0) 0 (fun _ => le_rfl) (expect_const univ_nonempty _).le fun E rho s _ _ => ?_)
  rw [one_mul, sub_zero]
  exact calm_ge H E _ _

/-- A bound on the chance of a pass, whatever is named, bounds the chance that an honest run signs. -/
theorem signs_ge {M : Mac} (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (st : State M) (roles : Roles) (X u own keys tags) (msg : Bytes) (m₁ : Opening M) (m₂ m₃ m₄) (h1 : size s.1 ≤ 4)
    (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hT : ∀ ω, st.table (st.attempts.length, ω) = none) (b : ℝ)
    (h : ∀ n, b ≤ Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) a.2 s n (fixedMu H (.of a (image a.2 s)) msg))) :
    b ≤ signsFrom H E p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ := by
  rw [fromStart H E M p a s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT]
  show _ ≤ (law _ True).toReal
  refine (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mp ?_
  rw [← mean_ind_true]
  simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, mean_bind]
  refine le_trans (le_of_eq (mean_const (unif (Vec 5 (ZMod 8))) _).symm) (mean_mono _ fun g _ => ?_)
  refine le_trans (le_of_eq (mean_const (unif Offsets) _).symm) (mean_mono _ fun ζ _ => ?_)
  have hp := h ⟨lackedBy ((⟨p, false⟩ : Corruption).role roles), g, X, u, keyPieceAt piece roles, ζ⟩
  refine le_of_le_of_eq ((ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).mpr hp) ?_
  change law _ True = _
  rw [← mean_ind_true, LowerBounds.Exact.law_map, mean_map]
  simp only [LowerBounds.Exact.law_pure, mean_pure]

theorem capped {k x ε S : ℝ} (k1 : k ≤ 1) (k0 : 0 ≤ k) (x0 : 0 ≤ x) (ε0 : 0 ≤ ε) (s0 : 0 ≤ S) (h : k * (1 - x) - ε ≤ S) :
    k * (1 - min 1 x) - min 1 ε ≤ S := by
  rcases le_total 1 x with l | l
  · rw [min_eq_left l]; linarith [le_min zero_le_one ε0]
  rw [min_eq_right l]
  rcases le_total 1 ε with g | g
  · rw [min_eq_left g]; nlinarith
  · rw [min_eq_right g]; exact h

/-- **A number in the mean over keys.** -/
theorem stockKeyRate : StockKeyRate := by
  intro H M p named v msg m₁ m₂ m₃ m₄
  have z (A : Mat) : 0 ≤ lossOf A := (attempt_line H A 0 ⟨0, 0, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩ []
    (by simp [size]) (by simp [size])).2
  refine le_trans (by norm_num) (table_ge (d := 24176640) (k := 0.1683) (by norm_num) (by norm_num) H msg
    (fun E a s => do
      let (out, st) ← (honestRun (.plain H E) (v (a, image a.2 s)).roles (v (a, image a.2 s)).X (v (a, image a.2 s)).u
        (v (a, image a.2 s)).own (v (a, image a.2 s)).keys (v (a, image a.2 s)).tags 0 (msg a.1 (high (image a.2 s)))
        m₁ m₂ m₃ m₄).serve (parties (.plain H E) ⟨p, false⟩ a s
          (update (named (a, image a.2 s)) p ((modq s.1, modq s.2) - ∑ p' ∈ univ.erase p, named (a, image a.2 s) p')))
        ⟨fun _ => none, [], []⟩
      out.elim (pure False) fun σ => do
        pure ((← accepts (World.plain H E).hash 55 (.of a (image a.2 s)) (msg a.1 (high (image a.2 s))) σ) ∧
          st.log = [(msg a.1 (high (image a.2 s)), some σ)]))
    (fun A => min 1 (lossOf A)) (1 / 2 ^ 199) (fun A => le_min zero_le_one (z A)) small fun E rho s h1 h2 => ?_)
  exact capped (by norm_num) (by norm_num) (div_nonneg (sizeAt_nonneg _ _ _) (by norm_num)) (z _) (pr_mem H E _).1
    (signs_ge H E p (rho, E rho) s _ ⟨fun _ => none, [], []⟩ _ _ _ _ _ _ _ m₁ m₂ m₃ m₄ h1 h2 (sum_update_piece _ _ _)
      (fun _ => rfl) _ fun n => (attempt_line H (E rho) s n _ h1 h2).1)

theorem sizeMean : SizeMean := by
  intro H mu
  unfold meanSize
  rw [expect_comm]
  exact expect_le univ_nonempty fun w1 _ => size_mean fun t1 => H (ctOf H (mu t1) w1)

theorem linearPass : LinearPass := fun H A s n mu h1 h2 => (attempt_line H A s n mu h1 h2).1

theorem calmTie : CalmTie := fun H E _ => pr_seeded H E _
end Nunatak.Band.Protocol
