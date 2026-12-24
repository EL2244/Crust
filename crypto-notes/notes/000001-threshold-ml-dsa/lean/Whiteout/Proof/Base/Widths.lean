import Whiteout.Proof.Base.GoodMatrices
import Whiteout.Hints.Invariant
/-! # The widths meet the conditions of the hint machine -/

section
open Matrix
namespace Whiteout.Base.Good
open Whiteout.Smoothing
def rv (b : ℕ) : ℕ := 4 ^ b / 12
def nuD (σ2 kc : ℕ) : ℕ := Nat.findGreatest (fun b => 100 * kc * 1 * rv b ≤ 2 * σ2 ^ 2) 12
def key (kt s : ℕ) : ℕ := 49 * kt * s ^ 2
def hide1 (σ1 kt kc : ℕ) : ℕ := (σ1 ^ 2 - key kt 64) / kc
def hide2 (σ2 kt kc : ℕ) : ℕ := (σ2 ^ 2 - key kt 8) / kc - rv (nuD σ2 kc)
def divCeil (a b : ℕ) : ℕ := (a + b - 1) / b

def dil (σ1 σ2 kt kc : ℕ) : ℕ :=
  max (divCeil (1024 * σ1 ^ 2) (hide1 σ1 kt kc - 9)) (divCeil (1024 * σ2 ^ 2) (hide2 σ2 kt kc - 9))

def Valid (σ1 σ2 kt kc : ℕ) : Prop :=
  1700 * 1700 ≤ hide1 σ1 kt kc ∧ 100 * 100 ≤ hide2 σ2 kt kc ∧ 2 * dil σ1 σ2 kt kc < 3 * 1024 * kc
instance (σ1 σ2 kt kc : ℕ) : Decidable (Valid σ1 σ2 kt kc) := by unfold Valid; infer_instance
noncomputable def wt (σ1 σ2 kt kc : ℕ) : ℝ := (dil σ1 σ2 kt kc : ℝ) / 1024

lemma nuD_spec (σ2 kc : ℕ) : 100 * kc * 1 * rv (nuD σ2 kc) ≤ 2 * σ2 ^ 2 :=
  Nat.findGreatest_spec (P := fun b => 100 * kc * 1 * rv b ≤ 2 * σ2 ^ 2) (Nat.zero_le 12) (by simp [rv])

lemma le_divCeil_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ divCeil a b * b := by
  have h := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  unfold divCeil
  rw [mul_comm]
  omega

lemma room_of {σ h d : ℕ} (hσ : 0 < σ) (hh : 9 < h) (hd : divCeil (1024 * σ ^ 2) (h - 9) ≤ d) :
    0 < (d : ℝ) / 1024 ∧ (σ : ℝ) ^ 2 / ((d : ℝ) / 1024) + 9 ≤ h := by
  have h1 : 1024 * σ ^ 2 ≤ d * (h - 9) :=
    (le_divCeil_mul _ (by omega)).trans (Nat.mul_le_mul_right _ hd)
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; have := pow_pos hσ 2; omega
    · exact h0
  have hd' : (0 : ℝ) < (d : ℝ) / 1024 := by positivity
  refine ⟨hd', ?_⟩
  have h2 : (1024 : ℝ) * σ ^ 2 ≤ d * ((h : ℝ) - 9) := by
    have : ((1024 * σ ^ 2 : ℕ) : ℝ) ≤ ((d * (h - 9) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub hh.le] at this
    exact this
  rw [← le_sub_iff_add_le, div_le_iff₀ hd']
  linarith

theorem room_valid {σ1 σ2 kt kc : ℕ} (h1 : 0 < σ1) (h2 : 0 < σ2) (hv : Valid σ1 σ2 kt kc) :
    0 < wt σ1 σ2 kt kc ∧ (σ1 : ℝ) ^ 2 / wt σ1 σ2 kt kc + 9 ≤ hide1 σ1 kt kc ∧
      (σ2 : ℝ) ^ 2 / wt σ1 σ2 kt kc + 9 ≤ hide2 σ2 kt kc := by
  obtain ⟨a, b, _⟩ := hv
  have r1 := room_of (d := dil σ1 σ2 kt kc) h1 (by omega : 9 < hide1 σ1 kt kc) (le_max_left _ _)
  have r2 := room_of (d := dil σ1 σ2 kt kc) h2 (by omega : 9 < hide2 σ2 kt kc) (le_max_right _ _)
  exact ⟨r1.1, r1.2, r2.2⟩

lemma hide1_lb {σ1 p SL kt kc : ℕ} (hkt : kt ≤ 4096) (h0 : 0 < kc) (hkc : kc ≤ SL)
    (hp : p + SL + 822083584 ≤ σ1 ^ 2) : p ≤ SL * hide1 σ1 kt kc := by
  have hk : key kt 64 ≤ 822083584 := by unfold key; omega
  have h := Nat.div_add_mod (σ1 ^ 2 - key kt 64) kc
  have h2 := Nat.mod_lt (σ1 ^ 2 - key kt 64) h0
  have h3 : kc * hide1 σ1 kt kc ≤ SL * hide1 σ1 kt kc := Nat.mul_le_mul_right _ hkc
  unfold hide1 at *
  omega

lemma hide2_lb {σ2 p SL kt kc : ℕ} (hkt : kt ≤ 4096) (h0 : 0 < kc) (hkc : kc ≤ SL)
    (hp : 50 * (p + SL + 12845056) ≤ 49 * σ2 ^ 2) : p ≤ SL * hide2 σ2 kt kc := by
  have hk : key kt 8 ≤ 12845056 := by unfold key; omega
  have h := Nat.div_add_mod (σ2 ^ 2 - key kt 8) kc
  have h2 := Nat.mod_lt (σ2 ^ 2 - key kt 8) h0
  have h3 : kc * hide2 σ2 kt kc ≤ SL * hide2 σ2 kt kc := Nat.mul_le_mul_right _ hkc
  have h4 := nuD_spec σ2 kc
  have h5 : kc * hide2 σ2 kt kc = kc * ((σ2 ^ 2 - key kt 8) / kc) - kc * rv (nuD σ2 kc) := by
    unfold hide2; rw [Nat.mul_sub]
  have h6 : 100 * kc * 1 * rv (nuD σ2 kc) = 100 * (kc * rv (nuD σ2 kc)) := by ring
  omega

structure BlockOK (h g v : ℝ) : Prop where
  g_pos : 0 < g
  room : g + 9 ≤ h
  smooth : v ≤ h - 1 / 10 * g
  below : v ≤ h

lemma blockOK_of {h p SL : ℕ} {g : ℝ} (hg : 0 < g) (hr : g + 9 ≤ h) (hS : 0 < SL) (hp : p ≤ SL * h) :
    BlockOK h g ((p : ℝ) * (9 / 10) / SL) := by
  have hS' : (0 : ℝ) < SL := by exact_mod_cast hS
  have h1 : (p : ℝ) ≤ SL * h := by exact_mod_cast hp
  have h2 : (p : ℝ) * (9 / 10) / SL ≤ 9 / 10 * h := by rw [div_le_iff₀ hS']; nlinarith
  exact ⟨hg, hr, by linarith, by linarith⟩

def ClassOK (σ1 σ2 kt kc : ℕ) (v1 v2 : ℝ) : Prop :=
  0 < wt σ1 σ2 kt kc ∧ BlockOK (hide1 σ1 kt kc) ((σ1 : ℝ) ^ 2 / wt σ1 σ2 kt kc) v1 ∧
    BlockOK (hide2 σ2 kt kc) ((σ2 : ℝ) ^ 2 / wt σ1 σ2 kt kc) v2

lemma kc_pos {σ1 σ2 kt kc : ℕ} (hv : Valid σ1 σ2 kt kc) : 0 < kc := by
  obtain ⟨_, _, c⟩ := hv; omega

theorem class_rowsA {kt kc : ℕ} (hkt : kt ≤ 4096) (hkc : kc ≤ 256) (hv : Valid 124000 24500 kt kc) :
    ClassOK 124000 24500 kt kc (120500 ^ 2 * (9 / 10) / 256) (23900 ^ 2 * (9 / 10) / 256) := by
  obtain ⟨w, r1, r2⟩ := room_valid (by norm_num) (by norm_num) hv
  have a := blockOK_of (p := 120500 ^ 2) (by positivity) r1 (by norm_num)
    (hide1_lb hkt (kc_pos hv) hkc (by norm_num))
  have b := blockOK_of (p := 23900 ^ 2) (by positivity) r2 (by norm_num)
    (hide2_lb hkt (kc_pos hv) hkc (by norm_num))
  exact ⟨w, by exact_mod_cast a, by exact_mod_cast b⟩

theorem class_rowsB {kt kc : ℕ} (hkt : kt ≤ 4096) (hkc : kc ≤ 224) (hv : Valid 117000 22000 kt kc) :
    ClassOK 117000 22000 kt kc (113400 ^ 2 * (9 / 10) / 224) (21450 ^ 2 * (9 / 10) / 224) := by
  obtain ⟨w, r1, r2⟩ := room_valid (by norm_num) (by norm_num) hv
  have a := blockOK_of (p := 113400 ^ 2) (by positivity) r1 (by norm_num)
    (hide1_lb hkt (kc_pos hv) hkc (by norm_num))
  have b := blockOK_of (p := 21450 ^ 2) (by positivity) r2 (by norm_num)
    (hide2_lb hkt (kc_pos hv) hkc (by norm_num))
  exact ⟨w, by exact_mod_cast a, by exact_mod_cast b⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem room_diag {sg g : ι → ℝ} {α : ℝ} (h : ∀ i, g i + α ^ 2 ≤ sg i ^ 2) :
    ((diagonal fun i => sg i ^ 2) - diagonal g - α ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  have := h i
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  linarith

theorem smooth_diag {sg g s' : ι → ℝ} {η : ℝ} (h : ∀ i, s' i ^ 2 ≤ sg i ^ 2 - (1 - η) * g i) :
    ((diagonal fun j => sg j ^ 2) - (1 - η) • diagonal g - diagonal fun j => s' j ^ 2).PosSemidef := by
  rw [← diagonal_smul, diagonal_sub, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  have := h i
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

end

noncomputable def sbOf (σ1 σ2 kt kc : ℕ) : Ix → ℝ :=
  fun i => √(blocks (hide1 σ1 kt kc) (hide2 σ2 kt kc) i)
def s0Of (σ1 σ2 : ℕ) : Ix → ℝ := blocks σ1 σ2
noncomputable def sOf (v1 v2 : ℝ) : Ix → ℝ := fun i => √(blocks v1 v2 i)

lemma ClassOK.coord {σ1 σ2 kt kc : ℕ} {v1 v2 : ℝ} (h : ClassOK σ1 σ2 kt kc v1 v2) (h1 : 0 < v1)
    (h2 : 0 < v2) (i : Ix) :
    BlockOK (sbOf σ1 σ2 kt kc i ^ 2) (s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc) (sOf v1 v2 i ^ 2) := by
  rcases i with i | i
  · simp only [sbOf, s0Of, sOf, blocks, Sum.elim_inl]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt h1.le]; exact h.2.1
  · simp only [sbOf, s0Of, sOf, blocks, Sum.elim_inr]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt h2.le]; exact h.2.2

theorem ClassOK.machine {σ1 σ2 kt kc : ℕ} {v1 v2 : ℝ} (h : ClassOK σ1 σ2 kt kc v1 v2) (h1 : 0 < v1)
    (h2 : 0 < v2) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 3) :
    (∀ i, 0 < sOf v1 v2 i) ∧ (∀ i, sOf v1 v2 i ≤ sbOf σ1 σ2 kt kc i) ∧
    (∀ i, s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc + α ^ 2 ≤ sbOf σ1 σ2 kt kc i ^ 2) ∧
    (∀ i, sOf v1 v2 i ^ 2 ≤
      sbOf σ1 σ2 kt kc i ^ 2 - (1 - 9 / (9 + 1)) * (s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc)) ∧
    (diagonal fun i => s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc).PosDef ∧
    ((diagonal fun i => sbOf σ1 σ2 kt kc i ^ 2) - (diagonal fun i => s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc)
      - α ^ 2 • (1 : Matrix Ix Ix ℝ)).PosSemidef ∧
    ((diagonal fun j => sbOf σ1 σ2 kt kc j ^ 2)
      - (1 - 9 / (9 + 1) : ℝ) • (diagonal fun i => s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc)
      - diagonal fun j => sOf v1 v2 j ^ 2).PosSemidef := by
  have c := h.coord h1 h2
  have hp : ∀ i, 0 < sOf v1 v2 i := fun i => Real.sqrt_pos.2 (blocks_pos h1 h2 i)
  have hr : ∀ i, s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc + α ^ 2 ≤ sbOf σ1 σ2 kt kc i ^ 2 := fun i => by
    have := (c i).room; nlinarith
  have hs : ∀ i, sOf v1 v2 i ^ 2 ≤
      sbOf σ1 σ2 kt kc i ^ 2 - (1 - 9 / (9 + 1)) * (s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc) := fun i => by
    have := (c i).smooth; norm_num; linarith
  exact ⟨hp, fun i => (pow_le_pow_iff_left₀ (hp i).le (Real.sqrt_nonneg _) two_ne_zero).1 (c i).below,
    hr, hs, posDef_diagonal_iff.2 fun i => (c i).g_pos, room_diag hr, smooth_diag hs⟩

end Whiteout.Base.Good
end

section
namespace Whiteout.Base.Good
open AdaptiveHints.Proof

theorem r0_three_le' : r0 3 2816 ≤ 1 / 2 ^ 242 := by
  refine r0_three_le.trans ?_
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem log_ratio_le {ε : ℝ} (h0 : 0 ≤ ε) (h : ε ≤ 1 / 3) : Real.log ((1 + ε) / (1 - ε)) ≤ 3 * ε := by
  have h1 : 0 < 1 - ε := by linarith
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one h1.ne', div_le_iff₀ h1]
  nlinarith

theorem step_cost : 2 * r0 3 2816 + lam1 3 (1 / 2 ^ 240) 2816 ≤ 1 / 2 ^ 238 := by
  have h1 := r0_three_le'
  have h2 := log_ratio_le (ε := 1 / 2 ^ 240) (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ 240 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith)
  unfold lam1
  have e1 : (1 / 2 ^ 240 : ℝ) = 4 * (1 / 2 ^ 242) := by
    rw [show (242 : ℕ) = 240 + 2 from rfl, pow_add]; field_simp; norm_num
  have e2 : (1 / 2 ^ 238 : ℝ) = 16 * (1 / 2 ^ 242) := by
    rw [show (242 : ℕ) = 238 + 4 from rfl, pow_add]; field_simp; norm_num
  have hp : (0 : ℝ) < 1 / 2 ^ 242 := by positivity
  generalize Real.log ((1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240)) = x at *
  rw [e1] at h2
  rw [e2]
  linarith

theorem total_cost {n : ℕ} (hn : n ≤ 2 ^ 207) :
    n * (2 * r0 3 2816 + lam1 3 (1 / 2 ^ 240) 2816) + r0 3 2816 ≤ 1 / 2 ^ 30 := by
  have hn' : (n : ℝ) ≤ 2 ^ 207 := by exact_mod_cast hn
  have h1 : n * (2 * r0 3 2816 + lam1 3 (1 / 2 ^ 240) 2816) ≤ 2 ^ 207 * (1 / 2 ^ 238) :=
    (mul_le_mul_of_nonneg_left step_cost (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_right hn' (by positivity))
  have e : (2 : ℝ) ^ 207 * (1 / 2 ^ 238) = 1 / 2 ^ 31 := by
    rw [show (238 : ℕ) = 207 + 31 from rfl, pow_add]; field_simp
  have h2 : (1 / 2 ^ 242 : ℝ) ≤ 1 / 2 ^ 31 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have := r0_three_le'
  have e3 : (1 / 2 ^ 30 : ℝ) = 1 / 2 ^ 31 + 1 / 2 ^ 31 := by norm_num
  linarith

end Whiteout.Base.Good
end

section
open scoped ENNReal BigOperators Classical
namespace Whiteout.Base.Good
open Whiteout.Base.Ring

theorem ncard_eq {α : Type} [Fintype α] (E : α → Prop) [DecidablePred E] :
    {x | E x}.ncard = (Finset.univ.filter E).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

theorem sbOf_eq (σ1 σ2 kt kc : ℕ) :
    sbOf σ1 σ2 kt kc = blk √(hide1 σ1 kt kc) √(hide2 σ2 kt kc) := by
  funext i; rcases i with i | i <;> rfl

theorem class_fields {σ1 σ2 kt kc : ℕ} {v1 v2 : ℝ} (h : ClassOK σ1 σ2 kt kc v1 v2) (h1 : 0 < v1)
    (h2 : 0 < v2) :
    let sb := blk √(hide1 σ1 kt kc) √(hide2 σ2 kt kc)
    (∀ i, widths v1 v2 i ≤ sb i) ∧ (∀ i, blk σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc + 3 ^ 2 ≤ sb i ^ 2) ∧
      ∀ i, widths v1 v2 i ^ 2 + (1 / 10) * (blk σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc) ≤ sb i ^ 2 := by
  obtain ⟨-, a, b, c, -⟩ := h.machine h1 h2 (α := 3) (by norm_num) le_rfl
  rw [sbOf_eq] at a b c
  refine ⟨a, b, fun i => ?_⟩
  have := c i
  norm_num at this
  change sOf v1 v2 i ^ 2 + (1 / 10) * (s0Of σ1 σ2 i ^ 2 / wt σ1 σ2 kt kc) ≤ _
  linarith

end Whiteout.Base.Good
end
