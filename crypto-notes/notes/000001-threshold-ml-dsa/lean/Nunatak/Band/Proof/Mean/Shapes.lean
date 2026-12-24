import Nunatak.Band.Proof.Env
import Common.Regularity.Proof.WindowsDirichlet
/-! # The envelopes of a signer's view are shapes

Each envelope of the bounds on a signer's view is 1 at the frequency 0 and lies between 0 and 1 elsewhere. The squared
envelopes of the opened views are the exception: at 0 they exceed 1 by `θ(1 - θ₃)/q`, because a coefficient in the band adds
`1/q`. They are divided by their value at 0, and a part of the Fourier sum scales by a power of that value. -/
noncomputable section
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

theorem consts : (0 ≤ Env.chiZ ∧ Env.chiZ ≤ 1) ∧ (0 ≤ Env.chiR ∧ Env.chiR ≤ 1) ∧ (0 ≤ Env.lastZ ∧ Env.lastZ ≤ 1) ∧
    (0 ≤ Env.lastR ∧ Env.lastR ≤ 1) ∧ (0 ≤ Env.crossZ ∧ Env.crossZ ≤ 1) ∧ (0 ≤ Env.crossR ∧ Env.crossR ≤ 1) := by
  simp only [Env.chiZ, Env.chiR, Env.lastZ, Env.lastR, Env.crossZ, Env.crossR]
  norm_num [q]

theorem shape_max {f g : Fq → ℝ} (hf : Shape f) (hg : Shape g) : Shape fun x => max (f x) (g x) :=
  ⟨by simp [hf.1, hg.1], fun x => ⟨le_max_of_le_left (hf.2 x).1, max_le (hf.2 x).2 (hg.2 x).2⟩⟩

theorem shape_comb {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {f g : Fq → ℝ} (hf : Shape f) (hg : Shape g) :
    Shape fun x => (1 - c) * f x + c * g x := by
  refine ⟨by simp [hf.1, hg.1], fun x => ⟨?_, ?_⟩⟩
  · have := (hf.2 x).1; have := (hg.2 x).1; nlinarith
  · have := (hf.2 x).2; have := (hg.2 x).2; nlinarith

theorem shape_sq {f : Fq → ℝ} (hf : Shape f) : Shape fun x => f x ^ 2 :=
  ⟨by simp [hf.1], fun x => ⟨sq_nonneg _, pow_le_one₀ (hf.2 x).1 (hf.2 x).2⟩⟩

theorem shape_const {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) {f : Fq → ℝ} (hf : Shape f) : Shape fun x => (1 - c) * f x + c :=
  by simpa using shape_comb c0 c1 hf (g := fun _ => 1) ⟨rfl, fun _ => ⟨zero_le_one, le_rfl⟩⟩

theorem shape_dirW {W : ℕ} (h0 : 0 < W) (h1 : W ≤ q) : Shape (dir W) := shape_dir h0 h1

theorem shape_dirLZ : Shape Env.dirLZ := shape_max (shape_dirW (by norm_num) (by norm_num [q]))
  (shape_dirW (by norm_num) (by norm_num [q]))
theorem shape_dirLR : Shape Env.dirLR := shape_max (shape_dirW (by norm_num) (by norm_num [q]))
  (shape_dirW (by norm_num) (by norm_num [q]))

theorem shape_lenZ : Shape Env.lenZ :=
  shape_comb consts.2.2.1.1 consts.2.2.1.2 (shape_dirW (by norm_num) (by norm_num [q])) shape_dirLZ
theorem shape_lenR : Shape Env.lenR :=
  shape_comb consts.2.2.2.1.1 consts.2.2.2.1.2 (shape_dirW (by norm_num) (by norm_num [q])) shape_dirLR
theorem shape_lenZ2 : Shape Env.lenZ2 :=
  shape_comb consts.2.2.1.1 consts.2.2.1.2 (shape_sq (shape_dirW (by norm_num) (by norm_num [q]))) (shape_sq shape_dirLZ)
theorem shape_lenR2 : Shape Env.lenR2 :=
  shape_comb consts.2.2.2.1.1 consts.2.2.2.1.2 (shape_sq (shape_dirW (by norm_num) (by norm_num [q])))
    (shape_sq shape_dirLR)

theorem shape_modZ : Shape Env.modZ := shape_const consts.1.1 consts.1.2 shape_lenZ
theorem shape_modR : Shape Env.modR := shape_const consts.2.1.1 consts.2.1.2 shape_lenR
theorem shape_modRs : Shape Env.modRs := shape_const consts.2.2.2.2.2.1 consts.2.2.2.2.2.2 shape_lenR
theorem shape_sqRs {th : ℝ} (t0 : 0 ≤ th) (t1 : th ≤ 1) : Shape (Env.sqRs th) := shape_const t0 t1 shape_lenR2

theorem sin_pos_of_ne {x : Fq} (hx : x ≠ 0) : 0 < Real.sin (Real.pi * x.valMinAbs.natAbs / q) := by
  have := sin_ang_pos hx
  rwa [Num.ang, show (8380417 : ℝ) = ((q : ℕ) : ℝ) by norm_num [q]] at this

theorem twoWin_mem (W : ℕ) (x : Fq) : 0 ≤ Env.twoWin W x ∧ Env.twoWin W x ≤ 1 := by
  unfold Env.twoWin
  split_ifs with hx
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg W) (sin_pos_of_ne hx).le)),
      min_le_left _ _⟩

theorem twoWin_zero (W : ℕ) : Env.twoWin W 0 = 1 := by simp [Env.twoWin]

theorem shape_min_add {f g : Fq → ℝ} (hf : Shape f) (hg : ∀ x, 0 ≤ g x) : Shape fun x => min 1 (f x + g x) :=
  ⟨by simp only [hf.1]; exact min_eq_left (le_add_of_nonneg_right (hg 0)),
    fun x => ⟨le_min zero_le_one (add_nonneg (hf.2 x).1 (hg x)), min_le_left _ _⟩⟩

theorem shape_modZs : Shape Env.modZs :=
  shape_min_add shape_lenZ fun x => mul_nonneg consts.2.2.2.2.1.1 (twoWin_mem _ x).1
theorem shape_sqZs : Shape Env.sqZs :=
  shape_min_add shape_lenZ2 fun _ => mul_nonneg consts.2.2.2.2.1.1 (sq_nonneg _)

/-! ## The squared envelopes of the opened views -/

/-- The value of the squared envelopes at 0. -/
def topZ (w : Env.Weights) : ℝ := 1 + w.th * (1 - w.th3) / q
def topR (w : Env.Weights) : ℝ := 1 + w.th' * (1 - w.th3') / q

theorem sqZ_zero (w : Env.Weights) : Env.sqZ w 0 = topZ w := by
  simp only [Env.sqZ, topZ, shape_lenZ2.1, (shape_dirW (W := 8) (by norm_num) (by norm_num [q])).1]
  ring
theorem sqR_zero (w : Env.Weights) : Env.sqR w 0 = topR w := by
  simp only [Env.sqR, topR, shape_lenR2.1, (shape_dirW (W := 4) (by norm_num) (by norm_num [q])).1]
  ring

theorem sq_mem {a b t t3 : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 ≤ t3) (s1 : t3 ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    0 ≤ (1 - t) * a + t * (1 - t3) * (b ^ 2 + 1 / q) + t * t3 ∧
      (1 - t) * a + t * (1 - t3) * (b ^ 2 + 1 / q) + t * t3 ≤ 1 + t * (1 - t3) / q := by
  have q0 : (0 : ℝ) < q := by norm_num [q]
  have b2 : b ^ 2 ≤ 1 := pow_le_one₀ b0 b1
  have e : t * (1 - t3) * (b ^ 2 + 1 / q) = t * (1 - t3) * b ^ 2 + t * (1 - t3) / q := by ring
  have h1 : 0 ≤ t * (1 - t3) := mul_nonneg t0 (by linarith)
  refine ⟨by positivity, ?_⟩
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left b2 h1, mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1 - t by linarith)]

/-- The squared envelope of the nonce, divided by its value at 0. -/
def nsqZ (w : Env.Weights) (x : Fq) : ℝ := Env.sqZ w x / topZ w
/-- The squared envelope of the commitment, divided by its value at 0. -/
def nsqR (w : Env.Weights) (x : Fq) : ℝ := Env.sqR w x / topR w

theorem topZ_pos {w : Env.Weights} (h : w.Ok) : 0 < topZ w := by
  obtain ⟨t0, t1, s0, s1, -⟩ := h
  unfold topZ
  have : 0 ≤ w.th * (1 - w.th3) / q := div_nonneg (by nlinarith) (by positivity)
  linarith
theorem topR_pos {w : Env.Weights} (h : w.Ok) : 0 < topR w := by
  obtain ⟨-, -, -, -, t0, t1, s0, s1, -⟩ := h
  unfold topR
  have : 0 ≤ w.th' * (1 - w.th3') / q := div_nonneg (by nlinarith) (by positivity)
  linarith

theorem shape_nsqZ {w : Env.Weights} (h : w.Ok) : Shape (nsqZ w) := by
  have p := topZ_pos h
  obtain ⟨t0, t1, s0, s1, -⟩ := h
  refine ⟨by rw [nsqZ, sqZ_zero, div_self p.ne'], fun x => ?_⟩
  have m := sq_mem t0.le t1.le s0.le (by linarith) (shape_lenZ2.2 x).1 (shape_lenZ2.2 x).2
    ((shape_dirW (W := 8) (by norm_num) (by norm_num [q])).2 x).1
    ((shape_dirW (W := 8) (by norm_num) (by norm_num [q])).2 x).2
  exact ⟨div_nonneg m.1 p.le, (div_le_one p).2 m.2⟩

theorem shape_nsqR {w : Env.Weights} (h : w.Ok) : Shape (nsqR w) := by
  have p := topR_pos h
  obtain ⟨-, -, -, -, t0, t1, s0, s1, -⟩ := h
  refine ⟨by rw [nsqR, sqR_zero, div_self p.ne'], fun x => ?_⟩
  have m := sq_mem t0.le t1.le s0.le (by linarith) (shape_lenR2.2 x).1 (shape_lenR2.2 x).2
    ((shape_dirW (W := 4) (by norm_num) (by norm_num [q])).2 x).1
    ((shape_dirW (W := 4) (by norm_num) (by norm_num [q])).2 x).2
  exact ⟨div_nonneg m.1 p.le, (div_le_one p).2 m.2⟩

/-- A part of the Fourier sum scales by the 1280th and 1536th powers of constant factors on the two envelopes. -/
theorem part_smul (a b : ℕ) (psiY psiW : Fq → ℝ) (c d : ℝ) (A : Mat) :
    part a b (fun x => c * psiY x) (fun x => d * psiW x) A = c ^ 1280 * d ^ 1536 * part a b psiY psiW A := by
  simp only [part, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem part_sq (a b : ℕ) {w : Env.Weights} (h : w.Ok) (A : Mat) :
    part a b (Env.sqZ w) (Env.sqR w) A = topZ w ^ 1280 * topR w ^ 1536 * part a b (nsqZ w) (nsqR w) A := by
  rw [← part_smul]
  congr 1 <;> funext x
  · rw [nsqZ, mul_div_cancel₀ _ (topZ_pos h).ne']
  · rw [nsqR, mul_div_cancel₀ _ (topR_pos h).ne']

end Nunatak.Band.Mean
