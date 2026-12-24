import Ml87.ShortLived.Statement.Rounded
import Ml87.Common.Tools.Entropy
import Ml87.Common.Tools.RingRot
-- A copy of `ShortLived.Proof.Mass` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # No value of `w₁` is likely, for the rounded signer

Two nonces that give one `w₁` at one offset and one shift have images that differ by a short vector, since `Enc_b` and
`Dec_b` move a difference by at most `q/2^b + 1` a coefficient. For most matrices that is unlikely. The steering rule
picks one of 16 shifts, which costs a factor 16. -/
noncomputable section
namespace ShortLived.Mass
open Common Common.Entropy Classical Finset Function
open scoped ENNReal

theorem enc_int (b : ℕ) (w : Vec 8 Fq) (k) :
    ∃ m : ℤ, enc b w k = m ∧ 2 * |8380417 * m - 2 ^ b * ((w k).val : ℤ)| ≤ 8380417 := by
  refine ⟨((2 ^ (b + 1) * (w k).val + q) / (2 * q) : ℕ), by simp only [enc, Int.cast_natCast], ?_⟩
  have e : ((2 ^ (b + 1) * (w k).val : ℕ) : ℤ) = 2 * (2 ^ b * ((w k).val : ℤ)) := by push_cast; ring
  generalize 2 ^ (b + 1) * (w k).val = N at e ⊢
  generalize 2 ^ b * ((w k).val : ℤ) = Y at e ⊢
  simp only [q]
  rcases abs_cases (8380417 * (((N + 8380417) / (2 * 8380417) : ℕ) : ℤ) - Y) with h | h <;> omega

theorem dec_int {b : ℕ} (x : Pad b) (k) (X : ℤ) (hX : x k = X) :
    ∃ n : ℤ, dec x k = n ∧ 2 * |2 ^ b * n - 8380417 * X| ≤ 2 ^ b := by
  have hd : ((2 ^ b : ℕ) : ℤ) ∣ X - (x k).val :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ X (2 ^ b)).1 (by rw [← hX]; simp)
  obtain ⟨j, hj⟩ := hd
  set n0 : ℕ := (2 * q * (x k).val + 2 ^ b) / 2 ^ (b + 1) with hn
  refine ⟨n0 + q * j, ?_, ?_⟩
  · simp only [dec, ← hn, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · have h1 := Nat.div_add_mod (2 * q * (x k).val + 2 ^ b) (2 ^ (b + 1))
    have h2 := Nat.mod_lt (2 * q * (x k).val + 2 ^ b) (show 0 < 2 ^ (b + 1) by positivity)
    rw [← hn] at h1
    generalize (2 * q * (x k).val + 2 ^ b) % 2 ^ (b + 1) = r at h1 h2
    zify at h1 h2
    simp only [q, pow_succ] at h1 h2 ⊢
    push_cast at hj h1 h2 ⊢
    have e : 2 ^ b * ((n0 : ℤ) + 8380417 * j) - 8380417 * X = 2 ^ b * n0 - 8380417 * ((x k).val : ℤ) := by
      have : X = (x k).val + 2 ^ b * j := by linarith
      rw [this]; ring
    rw [e]
    have h3 : (0 : ℤ) ≤ r := by positivity
    rcases abs_cases (2 ^ b * (n0 : ℤ) - 8380417 * ((x k).val : ℤ)) with h | h <;> linarith [h.1]

theorem small {P d : ℤ} (hP : 128 ≤ P) (h : |P * d| ≤ P + 8380417) : |d| ≤ 65473 := by
  rw [abs_mul, abs_of_pos (by linarith)] at h
  by_contra hd
  nlinarith [abs_nonneg d]

/-- Two vectors that give one `w₁` through `Enc_b`, one offset, `Dec_b` and one shift differ by a short vector. -/
theorem short_of_w1 {b : ℕ} (hb : 7 ≤ b) (o : Pad b) (a u u' : Vec 8 Fq)
    (h : highBits (dec (o + enc b u) + a) = highBits (dec (o + enc b u') + a)) : Short (u - u') := by
  intro i
  obtain ⟨z, hz, hzz⟩ := same_high (congrFun h i)
  obtain ⟨m, hm, hm2⟩ := enc_int b u i
  obtain ⟨m', hm', hm2'⟩ := enc_int b u' i
  have hx : ∀ (v : Pad b) (y : ℤ), v i = y → (o + v) i = (((o i).val + y : ℤ) : ZMod (2 ^ b)) := by
    intro v y hy
    simp [hy]
  obtain ⟨n, hn, hn2⟩ := dec_int _ i _ (hx _ _ hm)
  obtain ⟨n', hn', hn2'⟩ := dec_int _ i _ (hx _ _ hm')
  have hP : (128 : ℤ) ≤ 2 ^ b := by
    calc (128 : ℤ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  set U : ℤ := ((u i).val : ℤ)
  set U' : ℤ := ((u' i).val : ℤ)
  have hd : |n - n' - (U - U')| ≤ 65473 := by
    refine small hP ?_
    generalize (2 : ℤ) ^ b = P at *
    have e1 : P * (n - n' - (U - U')) = (P * n - 8380417 * ((o i).val + m)) -
        (P * n' - 8380417 * ((o i).val + m')) + (8380417 * m - P * U) - (8380417 * m' - P * U') := by ring
    rw [e1]
    generalize P * n - 8380417 * ((o i).val + m) = x1 at *
    generalize P * n' - 8380417 * ((o i).val + m') = x2 at *
    generalize 8380417 * m - P * U = x3 at *
    generalize 8380417 * m' - P * U' = x4 at *
    rw [abs_le]
    constructor <;> linarith [le_abs_self x1, neg_abs_le x1, le_abs_self x2, neg_abs_le x2, le_abs_self x3,
      neg_abs_le x3, le_abs_self x4, neg_abs_le x4]
  refine ⟨z - (n - n' - (U - U')), ?_, ?_⟩
  · rw [abs_le] at *; omega
  · simp only [Pi.add_apply] at hzz
    rw [hn, hn'] at hzz
    have hu : u i = (U : Fq) := by simp [U]
    have hu' : u' i = (U' : Fq) := by simp [U']
    rw [Pi.sub_apply, hu, hu']
    push_cast
    linear_combination hzz

theorem short_rot (g : ZMod 512) {v : Vec 8 Fq} (h : Short v) : Short (rot g v) := fun i => by
  rw [Negacyclic.rot_apply]
  obtain ⟨z, hz, e⟩ := h (Negacyclic.shiftE g 8 i)
  split_ifs
  · exact ⟨-z, by rwa [abs_neg], by rw [e]; simp⟩
  · exact ⟨z, hz, e⟩

variable (p : PMF ℤ) (ν : PMF (Vec 8 ℤ))
/-- A nonce whose first part has independent coefficients from `p`, and whose second part is independent of it. -/
def nonce : PMF Pair := do pure (← each _ fun _ => p, ← ν)

/-- At one shift, no value of the high bits is more likely than this bound, which reads the matrix alone. -/
theorem one_shift {b : ℕ} (hb : 7 ≤ b) (A : Mat) (o : Pad b) (a : Vec 8 Fq) (g : ZMod 512) (w : Vec 8 (ZMod 16)) :
    mean (nonce p ν) (fun y => ind (highBits (dec (o + enc b (image A (rotP g y))) + a) = w)) ≤
      eps + eps⁻¹ * clash p (fun x : ℤ => (x : Fq)) A := by
  simp only [nonce, mean_bind', mean_pure']
  rw [mean_comm]
  refine mean_le _ fun e _ => le_of_sq (sq_le_pair _ _ _ fun y y' h h' => ?_) eps_ne_zero eps_ne_top
  have hs := short_rot (-g) (short_of_w1 hb o a _ _ (h.trans h'.symm))
  simp only [rotP] at hs
  rw [image_rot A g (y, e), image_rot A g (y', e), ← rot_sub, rot_neg_rot] at hs
  simp only [Common.image, add_sub_add_right_eq_sub, ← app_sub] at hs
  exact hs

/-- **The mass of a value of `w₁`** for the rounded signer, as a mean over the matrix, is at most `16/2^1000` when each
coefficient of the nonce's first part puts at most `1/8` on each residue and commitments keep at least 7 bits. -/
theorem rounded_mass (hp : ∀ c : Fq, mean p (fun x => ind ((x : Fq) = c)) ≤ 1 / 8) {b : ℕ} (hb : 7 ≤ b) (R : ℤ) :
    mean (unif Mat) (fun A => ⨆ (o : Mat × Pad b) (g : ZMod 512) (w : Vec 8 (ZMod 16)),
      (nonce p ν).toOuterMeasure {y | steered R o.1 (dec (o.2 + enc b (image A (rotP g y)))) = w}) ≤
      .ofReal (16 / 2 ^ 1000) := by
  calc _ ≤ mean (unif Mat) fun A => 16 * (eps + eps⁻¹ * clash p (fun x : ℤ => (x : Fq)) A) := by
        refine mean_mono _ fun A _ => iSup_le fun o => iSup_le fun g => iSup_le fun w => ?_
        rw [← mean_ind]
        calc _ ≤ mean (nonce p ν) fun y => ind (∃ κ ∈ (univ : Finset (Fin 16)),
              highBits (dec (o.2 + enc b (image A (rotP g y))) + rot κ.val (column o.1)) = w) :=
              mean_mono _ fun y _ => ind_mono fun h => ⟨_, mem_univ _, h⟩
          _ ≤ ∑ _κ : Fin 16, (eps + eps⁻¹ * clash p (fun x : ℤ => (x : Fq)) A) :=
              (mean_ind_exists_le _ _ _).trans (sum_le_sum fun κ _ => one_shift p ν hb A o.2 _ g w)
          _ = _ := by simp [mul_add]
    _ ≤ 16 * 2⁻¹ ^ 1000 := by
        rw [mean_mul]
        refine mul_le_mul_right (le_trans ?_ numbers) _
        rw [mean_add, mean_const, mean_mul]
        gcongr
        exact mean_clash _ _ hp
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ← ENNReal.inv_pow]
        simp [div_eq_mul_inv]
end ShortLived.Mass
