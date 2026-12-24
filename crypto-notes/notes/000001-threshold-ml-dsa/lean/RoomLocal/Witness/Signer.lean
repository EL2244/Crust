import RoomLocal.Proof.Smooth
import RoomLocal.Proof.Tests
import RoomLocal.Proof.Inputs
import RoomLocal.Proof.Masks
import Common.Smoothing.Main
/-! # Witnesses and controls for the claims of `RoomLocal/Statement/Signer` -/
noncomputable section
namespace RoomLocal.Witness
open Classical Common Real
open Finset hiding image
open scoped ENNReal
open AllLive (Filter shift εs)
open Pingo.Room (High pack)
open Rime (B le times conj)

/-- Control: the zero matrix is not good. -/
def ZeroFails : Prop := ¬ Good 0
/-- The rest with the constant `κ` in each of its eleven polynomials. -/
def flat (κ : ℤ) : Pair := (fun j => if j.modNat = 0 then κ else 0, fun j => if j.modNat = 0 then κ else 0)
/-- At the numbers of the ramp for 17 of 25 at the width 2.7 and its scale `D = 2¹⁰ · 2520`, the rest with the constant 20 passes KeyCheck. The rest
with the constant 21 fails it, and its shift passes `γ B²` under a challenge that the filter admits. These rests have no autocorrelation, so only the first test is shown tight. -/
def CheckIsTight : Prop := ∀ m tab, let t : Test := ⟨170957770, 175, m, tab⟩; let D := 2 ^ 10 * 2520
  t.KeyCheck D (flat (20 * D)) ∧ ¬ t.KeyCheck D (flat (21 * D)) ∧ ∃ o, Filter (sampleInBall o) ∧
    t.γ * t.B ^ 2 < inner t.V (shift (sampleInBall o) (flat (21 * D))) (shift (sampleInBall o) (flat (21 * D))) / D ^ 2
/-- For a uniform image some string is an input with chance at least `2⁻⁹²¹⁶`, so the bound of `Inputs` is within 16 bits of the truth. -/
def InputsNear : Prop := ∀ (bits n : ℕ) (off : Pad bits) (mu : Bytes), ∃ s, 1 / 2 ^ 9216 ≤
  (unif (Vec 6 Fq)).toOuterMeasure {w | ∃ i, s = input mu (fun j => opened bits (cell bits n (w j) + off j)) i}
/-- Control: with two honest signers, the second response is not uniform and independent of the first. -/
def LastShows : Prop := ∀ v : Fin 2 → Vec 5 Fp,
  (unif _).map (fun u => (fun j : ({0} : Finset (Fin 2)) => response v u j, response v u 1)) ≠
    ((unif _).map fun u (j : ({0} : Finset (Fin 2))) => response v u j).bind fun seen => (unif _).map (seen, ·)
/-- Controls: at the scale `p` a bare response no longer holds `c s`, and a vector of size 524,287 is not its centred residue. -/
def SumsNeed : Prop := (∃ c y s, bare 1048573 c y (1048573 • s) ≠ modp (y + shift c s).1) ∧
  ∃ z : Vec 5 ℤ, size z = 524287 ∧ (fun j => (modp z j).valMinAbs) ≠ z
/-- Control: nine bytes in place of ten break the bound on a value of a mask. -/
def NineBytes : Prop :=
  ENNReal.ofReal (exp (16383 * 2 ^ (-105.1 : ℝ))) < renyi 16384 ((unif (B 9)).map fun b => ((le b : ℕ) : Fp)) (unif _)

theorem zeroFails : ZeroFails := fun h => Smoothing.zeroFails fun w u a b => by
  have r : ENNReal.ofReal ((1 + εs) / (1 - εs)) ≤ .ofReal ((1 + 1 / 2) / (1 - 1 / 2)) := ENNReal.ofReal_le_ofReal (by unfold εs; norm_num)
  have := ((Proof.Good.smooths h).mono (t1 := 11000) (t2 := 7000) (sqrt_le_iff.2 (by norm_num [V₀])) (sqrt_le_iff.2 (by norm_num [V₀]))) w u a b
  exact ⟨this.1.mono r, this.2.mono r⟩

theorem gram_flat {n : ℕ} (κ : ℤ) (l : Fin n) (d : Fin 256) : let x : Vec n ℤ := fun j => if j.modNat = 0 then κ else 0
    times (part x l) (conj (part x l)) d = if d = 0 then κ ^ 2 else 0 := by
  intro x
  have e : part x l = fun k => if k = 0 then κ else 0 := by funext k; simp only [part, x, Negacyclic.modNat_pair]
  rw [e, times, sum_eq_single 0 (fun b _ h => by simp [conj, h]) (by simp)]
  by_cases h : d = 0 <;> simp [conj, h, sq]
theorem check_flat (t : Test) (D : ℕ) (κ : ℤ) :
    t.KeyCheck D (flat κ) ↔ 49 * 10 ^ 8 * (50 * κ ^ 2) ≤ 20 * t.bnd ^ 2 * (t.V - V₀ : ℤ) * D ^ 2 := by
  have z : ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127,
      (4 * ∑ _l : Fin 5, (if d = 0 then κ ^ 2 else 0) + 5 * ∑ _l : Fin 6, if d = 0 then κ ^ 2 else 0) ^ 2 = 0 :=
    sum_eq_zero fun d hd => by
      have : d ≠ 0 := fun e => by simp [e] at hd
      simp [this]
  simp only [Test.KeyCheck, flat, gram_flat]
  simp only [z, mul_zero, sq_nonneg, and_true, sub_nonneg]
  exact iff_of_eq (congrArg (· ≤ _) (by simp; ring))
theorem energy_flat {n : ℕ} (c : Fin 256 → ℤ) (κ : ℤ) : let x : Vec n ℤ := fun j => if j.modNat = 0 then κ else 0
    ∑ j, scale c x j * scale c x j = n * (κ ^ 2 * ∑ k, c k * c k) := by
  intro x
  have e (j : Fin (n * 256)) : scale c x j = c j.modNat * κ := by
    rw [scale, ringMul, sum_eq_single 0 (fun b _ h => by simp only [x, Negacyclic.modNat_pair, if_neg h, mul_zero]) (by simp)]
    simp [x, Negacyclic.modNat_pair]
  simp only [e]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Negacyclic.modNat_pair, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
/-- An answer of the hash, and the places of the signs of its challenge. -/
def answer : Out := fun k => Fin.ofNat 256
  (0xc432b0f7f02e34a0ade08a32504a2adf2a37c63501df002120719e9e2312ccc32863c42e476837bb033f921a8b613f785f39501a7fee0eb782 / 256 ^ k.val)
def signs (k : Fin 256) : ℤ := (Nat.testBit 0x8080002100400010000120004004080000020102800000000014010904000002 k).toInt -
  (Nat.testBit 0x4c034000800010480800000100000400010000080001048080a0440200040009 k).toInt
theorem answer_eq : sampleInBall answer = signs := funext (by decide +kernel)
theorem signs_pass : Filter signs ∧ ∑ k, signs k * signs k = 49 := by unfold AllLive.Filter; decide +kernel
theorem checkIsTight : CheckIsTight := fun m tab => by
  intro t D
  refine ⟨(check_flat ..).2 (by norm_num [t, D, V₀]), fun h => absurd ((check_flat ..).1 h) (by norm_num [t, D, V₀]),
    answer, answer_eq ▸ signs_pass.1, ?_⟩
  rw [Proof.inner_eq (by norm_num [t]), answer_eq]
  simp only [wt, shift, flat, energy_flat, signs_pass.2]
  norm_num [t, D, V₀, Test.γ, Test.B]

theorem inputsNear : InputsNear := fun bits n off mu => by
  set f : Vec 6 Fq → High := fun w j => Pingo.Room.useHint 0 (opened bits (cell bits n (w j) + off j))
  have c : (Fintype.card High : ℝ≥0∞) = 2 ^ 9216 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, show 64 = 2 ^ 6 from rfl, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨y, hy⟩ : ∃ y, unif High y ≤ (unif _).map f y := by
    by_contra! n
    have := ENNReal.sum_lt_sum_of_nonempty univ_nonempty fun y _ => n y
    rw [← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _), PMF.tsum_coe, PMF.tsum_coe] at this
    exact this.false
  refine ⟨mu ++ pack y, ?_⟩
  rw [unif_apply, c, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at hy
  refine (one_div _).trans_le (hy.trans (MeasureTheory.OuterMeasure.mono _ fun w (h : f w = y) => ⟨0, ?_⟩))
  simp [input, ← h, f]

theorem lastShows : LastShows := fun v h => by
  have m : ((fun j : ({0} : Finset (Fin 2)) => response v 0 j, response v 0 1 + 1) : _ × Vec 5 Fp) ∈
      ((unif _).map fun u => (fun j : ({0} : Finset (Fin 2)) => response v u j, response v u 1)).support := by
    rw [h]; simp
  obtain ⟨u, -, e⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨e₀, e₁⟩ := Prod.mk.inj e
  have a := (Proof.masks 2 v).2 u; have b := (Proof.masks 2 v).2 0
  rw [Fin.sum_univ_two, show response v u 0 = response v 0 0 from congrFun e₀ ⟨0, by simp⟩, e₁, ← b, Fin.sum_univ_two, add_right_inj,
    add_eq_left] at a
  exact absurd (congrFun a 0) (by decide)

theorem sumsNeed : SumsNeed := by
  refine ⟨⟨Pi.single 0 1, 0, (fun _ => 1, 0), fun h => ?_⟩, fun _ => 524287, Finset.sup_const univ_nonempty _, fun h => absurd (congrFun h 0) (by decide +kernel)⟩
  have := congrFun h 0
  have p : ((1048573 : ℕ) : Fp) = 0 := ZMod.natCast_self _
  simp only [bare, shift, one_scale, modp, zero_add, p, ZMod.inv_zero, mul_zero, Pi.add_apply, Prod.fst_zero, Pi.zero_apply, Int.cast_zero,
    Int.cast_one] at this
  exact absurd this (by decide +kernel)

theorem moment_ge {x y s t : ℝ} (n : ℕ) (hx : 0 ≤ x) (hy : y ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s * (1 + n * x) ^ 2 + t * (1 - n * 2 * y) ≤ s * (1 + x) ^ (n * 2) + t * (1 - y) ^ (n * 2) := by
  have a := pow_le_pow_left₀ (by positivity) (one_add_mul_le_pow (a := x) (by linarith) n) 2
  have b := one_add_mul_le_pow (a := -y) (by linarith) (n * 2)
  rw [← pow_mul] at a
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg, Nat.cast_mul, Nat.cast_ofNat] at b
  gcongr
theorem nineBytes : NineBytes := by
  have l : (2 : ℝ) ^ (-105.1 : ℝ) ≤ 2 ^ (-105 : ℤ) := by
    rw [← Real.rpow_intCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have l0 : (0 : ℝ) < 2 ^ (-105.1 : ℝ) := by positivity
  rw [NineBytes, Proof.renyi_mask 9 (by norm_num), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le,
    show (16384 : ℝ) = (8192 * 2 : ℕ) by norm_num]
  refine lt_of_lt_of_le ?_ ((moment_ge 8192 (by positivity) (by norm_num) (by positivity) (by positivity)).trans_eq
    (Rime.Lemmas.Sampler.maskS_eq 1048573 (8 * 9) (8192 * 2) (by norm_num) (by norm_num)).symm)
  generalize (2 : ℝ) ^ (-105.1 : ℝ) = z at *
  have up := (abs_le.1 (abs_exp_sub_one_le (x := 16383 * z) (by rw [abs_of_pos (by positivity)]; norm_num at l ⊢; linarith))).2
  rw [abs_of_pos (by positivity)] at up
  norm_num at l ⊢; linarith
end RoomLocal.Witness
