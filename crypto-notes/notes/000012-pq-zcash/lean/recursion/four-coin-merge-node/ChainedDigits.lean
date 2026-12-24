import Mathlib
/-! Chained digits. Indices run 1..f. -/
namespace ChainedDigits
open Finset

/-- the sum sum_{l=1..i} (-b)^(i-l) z_l -/
def acc (b : ℕ) (z : ℕ → ℤ) (i : ℕ) : ℤ := ∑ l ∈ Icc 1 i, (-(b:ℤ))^(i-l) * z l

lemma acc_succ (b : ℕ) (z : ℕ → ℤ) (i : ℕ) : acc b z (i+1) = z (i+1) - b * acc b z i := by
  unfold acc
  rw [Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
  have : ∑ l ∈ Icc 1 i, (-(b:ℤ))^(i+1-l) * z l = - ∑ l ∈ Icc 1 i, (b:ℤ) * ((-(b:ℤ))^(i-l) * z l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : i + 1 - l = (i - l) + 1 := by have := (mem_Icc.1 hl).2; omega
    rw [this, pow_succ]; ring
  rw [this]; simp; ring

/-- t k = s_(f+1-k), computed in ℚ: s_(f+1) = centred residue,
    s_i = (z_i - s_(i+1))/b. -/
def tQ (b f : ℕ) (z : ℕ → ℤ) : ℕ → ℚ
  | 0 => (Int.bmod (acc b z f) (b^f) : ℤ)
  | k+1 => ((z (f-k) : ℚ) - tQ b f z k) / b

/-- s_i (rational a priori), 1 ≤ i ≤ f+1 -/
def sQ (b f : ℕ) (z : ℕ → ℤ) (i : ℕ) : ℚ := tQ b f z (f+1-i)

lemma sQ_top (b f : ℕ) (z : ℕ → ℤ) : sQ b f z (f+1) = (Int.bmod (acc b z f) (b^f) : ℤ) := by
  simp [sQ, tQ]

lemma sQ_step (b f : ℕ) (z : ℕ → ℤ) (i : ℕ) (hi : i ≤ f) :
    sQ b f z i = (z i - sQ b f z (i+1)) / b := by
  unfold sQ
  have h1 : f + 1 - i = (f - i) + 1 := by omega
  have h2 : f + 1 - (i+1) = f - i := by omega
  have h3 : f - (f - i) = i := by omega
  rw [h1, h2, tQ, h3]

lemma tQ_int (b f : ℕ) (hb : 0 < b) (z : ℕ → ℤ) (k : ℕ) (hk : k ≤ f) :
    ∃ n : ℤ, tQ b f z k = n ∧ ((b:ℤ)^(f-k)) ∣ n - acc b z (f-k) := by
  induction k with
  | zero =>
    refine ⟨_, rfl, ?_⟩
    have := Int.dvd_bmod_sub_self (x := acc b z f) (m := b^f)
    simpa using this
  | succ k ih =>
    obtain ⟨n, hn, m, hm⟩ := ih (by omega)
    have h1 : f - k = (f - (k+1)) + 1 := by omega
    have hb' : (b:ℚ) ≠ 0 := by positivity
    refine ⟨acc b z (f-(k+1)) - (b:ℤ)^(f-(k+1)) * m, ?_, ⟨-m, by ring⟩⟩
    rw [tQ, hn, div_eq_iff hb']
    have h2 : n = acc b z (f-k) + (b:ℤ)^(f-k) * m := by linarith
    rw [h2]
    generalize f - (k+1) = j at h1 ⊢
    rw [h1, acc_succ]; push_cast; ring

/-- integral digit -/
def s (b f : ℕ) (z : ℕ → ℤ) (i : ℕ) : ℤ := (sQ b f z i).num

/-- All s_i (1 ≤ i ≤ f+1) are integral. -/
theorem integral (b f : ℕ) (hb : 0 < b) (z : ℕ → ℤ) (i : ℕ) (h1 : 1 ≤ i) :
    sQ b f z i = (s b f z i : ℚ) := by
  obtain ⟨n, hn, -⟩ := tQ_int b f hb z (f+1-i) (by omega)
  unfold s sQ; rw [hn]; simp

theorem recompose (b f : ℕ) (hb : 0 < b) (z : ℕ → ℤ) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ f) :
    z i = b * s b f z i + s b f z (i+1) := by
  have h := sQ_step b f z i hi
  rw [integral b f hb z i h1, integral b f hb z (i+1) (by omega)] at h
  have hb' : (b:ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hb'] at h
  have : (z i : ℚ) = b * s b f z i + s b f z (i+1) := by linarith
  exact_mod_cast this

theorem top_bound (b f : ℕ) (hb : 0 < b) (z : ℕ → ℤ) :
    2 * |s b f z (f+1)| ≤ (b:ℤ)^f := by
  have e : s b f z (f+1) = Int.bmod (acc b z f) (b^f) := by
    unfold s; rw [sQ_top]; simp
  have hp : 0 < b^f := by positivity
  have h1 := Int.le_bmod (x := acc b z f) hp
  have h2 := Int.bmod_le (x := acc b z f) hp
  rw [e]
  have : ((b^f : ℕ) : ℤ) = (b:ℤ)^f := by push_cast; rfl
  rw [← this]
  generalize Int.bmod (acc b z f) (b^f) = x at *
  generalize ((b^f : ℕ) : ℤ) = P at *
  rcases abs_cases x with h | h <;> omega

/-! ### vectors in Z^ι -/
variable {ι : Type*}

def S (b f : ℕ) (z : ℕ → ι → ℤ) (i : ℕ) : ι → ℤ := fun x => s b f (fun l => z l x) i

theorem recomposeV (b f : ℕ) (hb : 0 < b) (z : ℕ → ι → ℤ) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ f) :
    z i = b • S b f z i + S b f z (i+1) := by
  funext x
  have := recompose b f hb (fun l => z l x) i h1 hi
  simpa [S] using this

/-- |s_i| ≤ (|z_i|+|s_(i+1)|)/b for ANY size that is homogeneous for b and has N(x-y) ≤ Nx+Ny. -/
theorem normV (b f : ℕ) (hb : 0 < b) (z : ℕ → ι → ℤ) (N : (ι → ℤ) → ℝ)
    (hsub : ∀ x y, N (x - y) ≤ N x + N y) (hhom : ∀ x, (b:ℝ) * N x ≤ N (b • x))
    (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ f) :
    N (S b f z i) ≤ (N (z i) + N (S b f z (i+1))) / b := by
  have hb' : (0:ℝ) < b := by positivity
  rw [le_div_iff₀ hb', mul_comm]
  have e : b • S b f z i = z i - S b f z (i+1) := by rw [recomposeV b f hb z i h1 hi]; abel
  exact (hhom _).trans (e ▸ hsub _ _)

/-- Names: for any additive map A (e.g. Ajtai mod q), the names D_i = A(s_i) and U_i = A(z_i) satisfy b D_i + D_(i+1) = U_i. -/
theorem names {Y : Type*} [AddCommGroup Y] (A : (ι → ℤ) →+ Y) (b f : ℕ) (hb : 0 < b)
    (z : ℕ → ι → ℤ) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ f) :
    b • A (S b f z i) + A (S b f z (i+1)) = A (z i) := by
  rw [recomposeV b f hb z i h1 hi, map_add, map_nsmul]

/-- verifier's derivation of D_2..D_(f+1) from D_1 and the U_i: der k = D_(k+1) -/
def der {Y : Type*} [AddCommGroup Y] (b : ℕ) (D1 : Y) (U : ℕ → Y) : ℕ → Y
  | 0 => D1
  | k+1 => U (k+1) - b • der b D1 U k

theorem names_derived {Y : Type*} [AddCommGroup Y] (A : (ι → ℤ) →+ Y) (b f : ℕ) (hb : 0 < b)
    (z : ℕ → ι → ℤ) (k : ℕ) (hk : k ≤ f) :
    der b (A (S b f z 1)) (fun i => A (z i)) k = A (S b f z (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [der, ih (by omega), ← names A b f hb z (k+1) (by omega) hk]; abel

/-- Soundness: for ANY sent D_1 and any openings W_k of the derived names (in any group, e.g. views
    mod q or fractions), b W_i + W_(i+1) opens U_i. -/
theorem sound {M Y : Type*} [AddCommGroup M] [AddCommGroup Y] (A : M →+ Y) (b : ℕ) (D1 : Y)
    (U : ℕ → Y) (W : ℕ → M) (i : ℕ) (h1 : 1 ≤ i)
    (hW : A (W i) = der b D1 U (i-1)) (hW' : A (W (i+1)) = der b D1 U i) :
    A (b • W i + W (i+1)) = U i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
  rw [map_add, map_nsmul, hW, hW', der]; simp

/-! ### the l2 and sup instances, and the hostile-input numbers -/
variable [Fintype ι]

noncomputable def l2 (x : ι → ℤ) : ℝ := ‖(WithLp.toLp 2 (fun i => (x i : ℝ)) : EuclideanSpace ℝ ι)‖
noncomputable def linf (x : ι → ℤ) : ℝ := ‖(fun i => (x i : ℝ))‖

lemma l2_sq (x : ι → ℤ) : l2 x ^ 2 = ∑ i, (x i : ℝ)^2 := by
  unfold l2; rw [EuclideanSpace.norm_sq_eq]; simp

lemma l2_sub (x y : ι → ℤ) : l2 (x - y) ≤ l2 x + l2 y := by
  unfold l2
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  congr 1; ext i; simp
lemma l2_hom (b : ℕ) (x : ι → ℤ) : (b:ℝ) * l2 x ≤ l2 (b • x) := by
  unfold l2
  have : (WithLp.toLp 2 (fun i => (((b • x) i : ℤ) : ℝ)) : EuclideanSpace ℝ ι)
      = (b:ℝ) • WithLp.toLp 2 (fun i => (x i : ℝ)) := by ext i; simp
  rw [this, norm_smul]; simp
lemma linf_sub (x y : ι → ℤ) : linf (x - y) ≤ linf x + linf y := by
  unfold linf
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  congr 1; ext i; simp
lemma linf_hom (b : ℕ) (x : ι → ℤ) : (b:ℝ) * linf x ≤ linf (b • x) := by
  unfold linf
  have : (fun i => (((b • x) i : ℤ) : ℝ)) = (b:ℝ) • (fun i => (x i : ℝ)) := by ext i; simp
  rw [this, norm_smul]; simp

/-- Chained digits, both norms. -/
theorem chained_digits (b f : ℕ) (hb : 0 < b) (z : ℕ → ι → ℤ) :
    (∀ i x, 1 ≤ i → sQ b f (fun l => z l x) i = (S b f z i x : ℚ)) ∧
    linf (S b f z (f+1)) ≤ (b:ℝ)^f / 2 ∧
    (∀ i, 1 ≤ i → i ≤ f → z i = b • S b f z i + S b f z (i+1) ∧
      l2 (S b f z i) ≤ (l2 (z i) + l2 (S b f z (i+1))) / b ∧
      linf (S b f z i) ≤ (linf (z i) + linf (S b f z (i+1))) / b) := by
  refine ⟨fun i x h => integral b f hb _ i h, ?_, fun i h1 hi => ⟨recomposeV b f hb z i h1 hi,
    normV b f hb z _ l2_sub (l2_hom b) i h1 hi, normV b f hb z _ linf_sub (linf_hom b) i h1 hi⟩⟩
  unfold linf
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  have := top_bound b f hb (fun l => z l x)
  have h : (2:ℝ) * |(S b f z (f+1) x : ℝ)| ≤ (b:ℝ)^f := by unfold S; exact_mod_cast this
  rw [Real.norm_eq_abs]; linarith

/-- Hostile inputs, f=2, b=11, |c|^2=27: if |z_1|,|z_2| ≤ β = ρ√N with ρ ≥ 611,
    then 1.25·27·Σ|s_i|² ≤ β². -/
theorem hostile (z : ℕ → ι → ℤ) (ρ : ℝ) (hρ : 611 ≤ ρ)
    (h1 : l2 (z 1) ≤ ρ * √(Fintype.card ι)) (h2 : l2 (z 2) ≤ ρ * √(Fintype.card ι)) :
    1.25 * 27 * (l2 (S 11 2 z 1)^2 + l2 (S 11 2 z 2)^2 + l2 (S 11 2 z 3)^2)
      ≤ (ρ * √(Fintype.card ι))^2 := by
  set r := √(Fintype.card ι : ℝ) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have n0 : ∀ x : ι → ℤ, 0 ≤ l2 x := fun x => norm_nonneg _
  have h3 : l2 (S 11 2 z 3) ≤ 60 * r := by
    have : l2 (S 11 2 z 3)^2 ≤ (60 * r)^2 := by
      rw [l2_sq, mul_pow, hr, Real.sq_sqrt (by positivity)]
      calc ∑ i, ((S 11 2 z 3 i : ℤ) : ℝ)^2 ≤ ∑ _i : ι, (60:ℝ)^2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := top_bound 11 2 (by norm_num) (fun l => z l x)
            have h : |S 11 2 z 3 x| ≤ 60 := by unfold S; norm_num at this ⊢; omega
            have h' : |((S 11 2 z 3 x : ℤ) : ℝ)| ≤ 60 := by exact_mod_cast h
            exact sq_le_sq' (abs_le.1 h').1 (abs_le.1 h').2
        _ = _ := by simp; ring
    exact le_of_sq_le_sq_aux this (by positivity)
  have a2 := normV 11 2 (by norm_num) z _ l2_sub (l2_hom 11) 2 (by norm_num) le_rfl
  have a1 := normV 11 2 (by norm_num) z _ l2_sub (l2_hom 11) 1 le_rfl (by norm_num)
  norm_num at a1 a2
  have b2 : l2 (S 11 2 z 2) ≤ (ρ + 60) / 11 * r := by linarith
  have b1 : l2 (S 11 2 z 1) ≤ (12 * ρ + 60) / 121 * r := by linarith
  have c1 := pow_le_pow_left₀ (n0 _) b1 2
  have c2 := pow_le_pow_left₀ (n0 _) b2 2
  have c3 := pow_le_pow_left₀ (n0 _) h3 2
  have key : 1.25 * 27 * (((12 * ρ + 60) / 121)^2 + ((ρ + 60) / 11)^2 + 60^2) ≤ ρ^2 := by nlinarith
  have := mul_le_mul_of_nonneg_right key (sq_nonneg r)
  simp only [mul_pow] at c1 c2 c3 ⊢
  nlinarith
where le_of_sq_le_sq_aux {a b : ℝ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b := by nlinarith

end ChainedDigits
#print axioms ChainedDigits.chained_digits
#print axioms ChainedDigits.normV
#print axioms ChainedDigits.names_derived
#print axioms ChainedDigits.sound
#print axioms ChainedDigits.hostile
