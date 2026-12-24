import LowerBounds.Trapdoor.Proof.Run
/-! # A signature of ML-DSA-65 fixes its nonce -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal

/-- A loop of `n` passes gives a value with at most `n` times the chance of one pass. -/
theorem firstSome_le {α : Type} (p : Prog Empty (fun _ => Unit) (Option α)) (a : α) :
    ∀ n : ℕ, distr (firstSome p n) (some a) ≤ n * distr p (some a)
  | 0 => by
    have : distr (firstSome p 0) = PMF.pure none := distr_ret _
    rw [this]; simp [PMF.pure_apply]
  | n + 1 => by
    have : firstSome p (n + 1) = p.bind fun o => o.elim (firstSome p n) fun b => .ret (some b) := rfl
    rw [this, distr_bind, bind_apply_ex, Nat.cast_succ, add_mul, one_mul]
    calc _ ≤ ex (distr p) fun o => n * distr p (some a) + if o = some a then 1 else 0 := ex_mono _ fun o => by
          cases o with
          | none => exact (firstSome_le p a n).trans le_self_add
          | some b =>
            simp only [Option.elim, distr_ret, PMF.pure_apply, eq_comm (a := some a)]
            refine le_add_left (le_of_eq ?_); congr
      _ = _ := by rw [ex_add, ex_const]; congr 1; convert (apply_eq_ex (distr p) (some a)).symm

theorem nonce_injective : Injective fun v : Vec 5 (Fin (1048575 + 1)) =>
    (modq (fun i => (-524287 : ℤ) + (v i).val) : Vec 5 Fq) := by
  intro v v' h
  funext i
  have e : (((-524287 : ℤ) + (v i).val : ℤ) : Fq) = (((-524287 : ℤ) + (v' i).val : ℤ) : Fq) := congrFun h i
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h1 := (v i).isLt; have h2 := (v' i).isLt
  simp only [q] at d
  apply Fin.ext; omega

/-- A uniform draw meets a condition that fixes its image under an injective map with chance at most one point's. -/
theorem unif_le {β γ : Type} [Fintype β] [Nonempty β] {f : β → γ} (hf : Injective f) (y : γ) (F : β → ℝ≥0∞)
    (h1 : ∀ b, F b ≤ 1) (h0 : ∀ b, f b ≠ y → F b = 0) : ex (unif β) F ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := by
  by_cases e : ∃ b, f b = y
  · obtain ⟨b, rfl⟩ := e
    rw [ex, tsum_eq_single b fun b' hb => by rw [h0 b' fun e => hb (hf e), mul_zero], PMF.uniformOfFintype_apply]
    exact mul_le_of_le_one_right' (h1 b)
  · have : F = fun _ => 0 := funext fun b => h0 b fun a => e ⟨b, a⟩
    rw [this, ex_const]; exact zero_le

/-- What an attempt returns on the nonce `y`. -/
def outcome (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 Fq) : Option Sig :=
  let w := A.app y
  let ct := take 48 (H (mu ++ w1Encode (highBits w)))
  let c := sampleInBall (H ct)
  let z := y + scale c (modq s.1)
  let r := w - scale c (modq s.2)
  let ct0 := scale c (modq (low (image A s)))
  let h := makeHint (-ct0) (r + ct0)
  if size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧
    weight h ≤ 55 then some ⟨ct, z, h⟩ else none
theorem outcome_fixes {H : Bytes → Out} {A : Mat} {s : Pair} {mu : Bytes} {y : Vec 5 Fq} {σ : Sig}
    (h : outcome H A s mu y = some σ) : y = σ.z - scale (sampleInBall (H σ.ct)) (modq s.1) := by
  unfold outcome at h
  dsimp only at h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  have e := Option.some.inj h
  have ez := congrArg Sig.z e
  have ec := congrArg Sig.ct e
  dsimp only at ez ec
  rw [← ez, ← ec, add_sub_cancel_right]
theorem attempt_eq (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) :
    Stock.attempt (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 A s mu =
      .draw (boxInt 5 (-524287) 1048575) fun y => .ret (outcome H A s mu (modq y)) := by
  simp only [Stock.attempt, challengeOf, pure_bind]; rfl
theorem attempt_le (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (σ : Sig) :
    distr (Stock.attempt (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 A s mu) (some σ) ≤
      ((2 : ℝ≥0∞) ^ (20 * (5 * 256)))⁻¹ := by
  have e := attempt_eq H A s mu
  have b : boxInt 5 (-524287) 1048575 = (unif (Vec 5 (Fin (1048575 + 1)))).map fun v i => (-524287 : ℤ) + (v i).val := rfl
  rw [e, distr_draw, bind_apply_ex, b, ex_map]
  refine (unif_le nonce_injective (σ.z - scale (sampleInBall (H σ.ct)) (modq s.1)) _ (fun _ => PMF.coe_le_one _ _)
    fun v hv => ?_).trans (le_of_eq ?_)
  · rw [distr_ret, PMF.pure_apply, if_neg fun a => hv (outcome_fixes a.symm)]
  · have : (1048575 + 1 : ℕ) = 2 ^ 20 := by norm_num
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, this, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem sign_le (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) (sk) (m : Bytes) (σ : Sig) :
    distr ((mldsa H expandA full L).sign sk m) (some σ) ≤ L * ((2 : ℝ≥0∞) ^ (20 * (5 * 256)))⁻¹ :=
  (firstSome_le (Stock.attempt (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 sk.1.2 sk.2 _) σ L).trans
    (mul_le_mul' le_rfl (attempt_le ..))

theorem mass_eq (N : ℕ) (x : ℝ) : ENNReal.ofReal (2 ^ (-((N : ℝ) - x))) = ENNReal.ofReal (2 ^ x) * ((2 : ℝ≥0∞) ^ N)⁻¹ := by
  rw [neg_sub, Real.rpow_sub two_pos, Real.rpow_natCast, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, div_eq_mul_inv]
theorem spread_of_le (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) (x : ℝ) (h : (L : ℝ) ≤ 2 ^ x) (sk)
    (m : Bytes) : Spread (mldsa H expandA full L) (25600 - x) sk m := fun σ => by
  have : (25600 : ℝ) = ((20 * (5 * 256) : ℕ) : ℝ) := by norm_num
  rw [this, mass_eq]
  refine (sign_le H expandA full L sk m σ).trans (mul_le_mul' ?_ le_rfl)
  rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h
theorem entropy_claim : EntropyClaim := fun H expandA full L sk m => spread_of_le H expandA full L _ (by
  rcases Nat.eq_zero_or_pos L with rfl | h
  · simp
  · rw [Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast h)]) sk m
theorem spread_65 (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) {L : ℕ} (h : L ≤ 1024) (sk) (m : Bytes) :
    Spread (mldsa H expandA full L) 25590 sk m := by
  have := spread_of_le H expandA full L ((10 : ℕ) : ℝ) (by rw [Real.rpow_natCast]; exact_mod_cast h) sk m
  rwa [show (25600 : ℝ) - ((10 : ℕ) : ℝ) = 25590 by norm_num] at this

end LowerBounds.Trapdoor
