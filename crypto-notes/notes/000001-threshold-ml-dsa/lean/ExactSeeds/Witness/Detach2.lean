import ExactSeeds.Witness.Detach
import ExactSeeds.Witness.Guess2
import ExactSeeds.Proof.DetachRun
import ExactSeeds.Proof.Wide
import ExactSeeds.Proof.Delta
/-! # Controls for carried parts: the gate opens only after the kept part is spent

The low part under a gate shows about 13 bits at each of 1,536 places, and the fresh part of the nonce holds 10,240 bits. So
this opening tells the true kept part from a fresh one. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Online Proof Proof.Detach
open Common hiding law
open Finset hiding image
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_sample law_ret)
open scoped BigOperators ENNReal

/-- The order of steps with one rule dropped: if step 2 showed nothing, the low part may open once under a gate before
step 3, and the kept part stays free. -/
def earlyWindow : Rules := fun S core x st => match x with
  | .inr (.window a nm) => match st.attempts[a]? with
    | some ⟨h, .low true, m⟩ => if ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023 then do
        pure (some (← core.window h false nm), st.put a ⟨h, .low false, m⟩)
      else pure (none, st)
    | _ => ownRules S core (.inr (.window a nm)) st
  | x => ownRules S core x st
/-- The driver asks for the low part of one attempt before step 3, carries its kept part into a second attempt and spoils
that. -/
def glance : Driver (Option Tops × Option (Vec 6 ℤ × Option Band) × Option (Vec 5 ℤ)) :=
  .ask (.inr (.attempt none)) fun _ => .ask (.inr (.top 0 [])) fun w1 => .ask (.inr (.low 0 none)) fun _ =>
    .ask (.inr (.window 0 0)) fun v => .ask (.inr (.attempt (some 0))) fun _ => .ask (.inr (.spoil 1)) fun y => .ret (w1, v, y)
/-- The high bits, and the low part under the mask `m`. -/
def masked (w : Vec 6 Fq) (m : Gate) : Tops × Vec 6 ℤ := (tops w, fun k => kappa (w k) + (m k).val)
/-- Some fresh part and some mask give the view `v` on the kept part `k`. -/
def Fits (A : Mat) (v : Tops × Vec 6 ℤ) (k : Vec 3 ℤ) : Prop :=
  ∃ f ∈ (nonce 2).support, ∃ m : Gate, masked (A.app (modq (join k f))) m = v
/-- Slots that never overflow, no corrupt party, and carried parts. -/
def loose : Setting := ⟨roomy, 0, true⟩

theorem mean_glance (H : Bytes → Out) (a : Rho × Mat) (mk) :
    mean (outcome earlyWindow loose (remake H loose a 0 mk) glance)
      (fun r => ind (∃ w1 V y, r.1 = (some w1, some (V, none), some y) ∧ Fits a.2 (w1, V) (keptOf y))) =
    mean (law (mk 0 none)) fun h => ind (∀ k, ¬ Refused (leakW (a.2.app (modq h.y)) 0 k)) * mean (unif Gate) fun m =>
      mean (law (mk 1 (some ⟨h.y, (challenge H a 0 [] (tops (a.2.app (modq h.y)))).1,
        (challenge H a 0 [] (tops (a.2.app (modq h.y)))).2⟩))) fun h' =>
        ind (Fits a.2 (masked (a.2.app (modq h.y)) m) (keptOf h'.y)) := by
  have ok : ∀ k : Fin (6 * 256), 0 ≤ (0 : Vec 6 ℤ) k ∧ (0 : Vec 6 ℤ) k ≤ loose.f * 1023 := fun _ => ⟨le_rfl, by positivity⟩
  have hc : loose.carry = true := rfl
  have win (h : Online.Truth) : (remake H loose a 0 mk).window h false 0 =
      sample (unif Gate) >>= fun m => pure ((masked (a.2.app (modq h.y)) m).2, none) := by
    simp only [remake, real, opening, masked, Prod.snd_zero, scale_zero, Pi.zero_apply, add_zero, Bool.false_eq_true, false_and,
      if_false]
  simp only [outcome, glance, mean_ask, earlyWindow, ownRules, host, law_bind, law_pure, mean_bind, mean_pure,
    List.nil_append, List.getElem?_cons_zero, put_one, remake_top, remake_make, remake_low, List.length_nil, Prod.snd_zero,
    scale_zero]
  refine congrArg _ (funext fun h => ?_)
  have cl : loose.σ.low.Clear (leakW (a.2.app (modq h.y)) 0) ↔ ∀ k, ¬ Refused (leakW (a.2.app (modq h.y)) 0 k) :=
    and_iff_right id
  by_cases c : ∀ k, ¬ Refused (leakW (a.2.app (modq h.y)) 0 k)
  · simp only [if_pos (cl.2 c), ind_pos c, one_mul, Option.isNone_none, if_pos ok, win, law_bind, law_pure, law_sample, mean_bind,
      mean_pure, List.getElem?_cons_zero, hc, Stage.Free, and_self, if_true, List.set_cons_zero, List.cons_append,
      List.nil_append, List.getElem?_cons_succ, List.length_cons, List.length_nil, zero_add, remake_spoil, mean_end]
    refine congrArg _ (funext fun m => congrArg _ (funext fun h' => ind_congr ⟨fun ⟨_, _, _, e, x⟩ => ?_, fun x => ⟨_, _, _, rfl, x⟩⟩))
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
    rwa [← e.1, ← e.2.1, ← e.2.2] at x
  · simp only [if_neg (mt cl.1 c), ind_neg c, zero_mul, Option.isNone_some, law_bind, law_pure,
      mean_pure, List.getElem?_cons_zero, hc, Stage.Free, and_self, if_true, List.set_cons_zero, List.cons_append,
      List.nil_append, remake_spoil, mean_end, Prod.mk.injEq, reduceCtorEq, false_and, and_false,
      exists_false, ind_false, mean_const]

set_option exponentiation.threshold 2000 in
/-- On a true nonce all places of the low part pass with a chance of at least `0.3 - ε_k`. -/
theorem low_passes (A : Mat) : .ofReal 0.3 ≤
    (mean (nonce 5) fun y => ind (∀ k, ¬ Refused (leakW (A.app (modq y)) 0 k))) + .ofReal (kept A) := by
  have h := mean_le_add_excess ((nonce 3).bind fun κ => ((unif (Vec 6 Fq)).map lowView).map (κ, ·))
    ((nonce 5).map fun y => (keptOf y, viewOf A y)) (φ := fun z => ind (∀ k, ¬ Refused (leakOf z.2 0 k))) fun _ => ind_le_one _
  have e := mean_spillsW middleLow (always 6) (e := fun _ => 0) fun _ _ => by simp
  rw [excess_comm, excess_kept] at h
  simp only [mean_bind, mean_map, leakOf_lowView, mean_const] at h
  simp only [Spills, always, and_true] at e
  rw [e, ← always, rate_always] at h
  exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans h

/-- The chance of a view on a true nonce. -/
def mass (A : Mat) (v : Tops × Vec 6 ℤ) : ℝ≥0∞ :=
  mean (nonce 5) fun y => mean (unif Gate) fun m => ind (masked (A.app (modq y)) m = v)
theorem apply_le_mean {β : Type} (p : PMF β) (g : β → ℝ≥0∞) (b : β) : p b * g b ≤ mean p g :=
  ENNReal.le_tsum (f := fun a => p a * g a) b
/-- A fresh kept part fits a view with at most `2^25600` times the chance of the view. -/
theorem fits_le (A : Mat) (v : Tops × Vec 6 ℤ) :
    (mean (nonce 3) fun k => ind (Fits A v k)) ≤ 1048576 ^ 512 * (1024 ^ 1536 * mass A v) := by
  rw [mass, mean_nonce_join, ← mean_mul, ← mean_mul]
  refine mean_mono _ fun k _ => ?_
  by_cases h : Fits A v k
  · obtain ⟨f, hf, m, e⟩ := h
    refine (ind_le_one _).trans (le_trans ?_ (mul_le_mul_right (mul_le_mul_right ((mul_le_mul_right
      (apply_le_mean _ _ m) _).trans (le_of_eq_of_le (by rfl) (apply_le_mean (nonce 2) _ f))) _) _))
    have c : (Fintype.card Gate : ℝ≥0∞) = 1024 ^ 1536 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [ind_pos e, mul_one, unif_apply, c, nonce_apply, if_pos (nonce_range hf), mul_left_comm (1024 ^ 1536),
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  · exact (ind_neg h).le.trans zero_le
theorem card_values (n : ℕ) : (Fintype.card (Fin n → Fq) : ℝ≥0∞) = 8380417 ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]; norm_num [q]
/-- In the middle run no view has a chance above `q^-1536`. -/
theorem middle_mass (v : Tops × Vec 6 ℤ) :
    (mean (unif (Vec 6 Fq)) fun w => mean (unif Gate) fun m => ind (masked w m = v)) ≤ (8380417 ^ 1536 : ℝ≥0∞)⁻¹ := by
  rw [mean_comm]
  refine mean_le _ fun m _ => ?_
  have := mean_unif_set {w | masked w m = v} 1 (Set.encard_le_one_iff.2 fun w w' e e' => ?_)
  · rwa [card_values, Nat.cast_one, one_div] at this
  · have h : masked w m = masked w' m := e.trans e'.symm
    exact funext fun k => ext_top_kappa (congrFun (congrArg Prod.fst h) k) (add_right_cancel (congrFun (congrArg Prod.snd h) k))
theorem numbers_small : (1048576 : ℝ≥0∞) ^ 512 * (1024 ^ 1536 * (8380417 ^ 1536)⁻¹) ≤ .ofReal 0.1 := by
  have h : (1048576 : ℝ≥0∞) ^ 512 * (1024 ^ 1536 * (8380417 ^ 1536)⁻¹) = (1048576 * (1024 ^ 3 * (8380417 ^ 3)⁻¹)) ^ 512 := by
    rw [mul_pow, mul_pow, ← ENNReal.inv_pow, ← pow_mul, ← pow_mul]
  have h2 : (1048576 : ℝ≥0∞) * (1024 ^ 3 * (8380417 ^ 3)⁻¹) ≤ .ofReal 0.1 := by
    rw [← mul_assoc, ← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat 1024,
      ← ENNReal.ofReal_ofNat 8380417, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  rw [h]
  exact (pow_le_of_le_one zero_le (h2.trans (ENNReal.ofReal_le_one.2 (by norm_num))) (by norm_num)).trans h2
/-- A fresh kept part fits the view of an attempt with a chance of at most `0.1 + ε_w`. -/
theorem fresh_fits (A : Mat) (B : ℕ) : (mean (nonce 5) fun y => mean (unif Gate) fun m =>
    mean (nonce 3) fun k => ind (Fits A (masked (A.app (modq y)) m) k)) ≤ .ofReal 0.1 + .ofReal (wide B A) := by
  have h := real_le_middle A (B := B) (D := fun _ _ => ∅) (fun _ _ => Nat.zero_le _)
    (ψ := fun v => mean (nonce 3) fun k => ind (Fits A (v.2.1, v.2.2.1) k)) fun _ => mean_ind_le_one _ _
  rw [mean_finerLaw, mean_finerLaw, mean_realDraw, mean_middle_parts] at h
  refine h.trans (add_le_add_left (mean_le _ fun _ _ => le_trans ?_ numbers_small) _)
  refine (mean_mono _ fun w _ => mean_mono _ fun m _ => fits_le A (masked w m)).trans ?_
  simp only [mean_mul, mass]
  gcongr
  calc _ = mean (nonce 5) fun y => mean (unif Gate) fun m' => mean (unif (Vec 6 Fq)) fun w => mean (unif Gate) fun m =>
        ind (masked (A.app (modq y)) m' = masked w m) := by
        simp only [mean_comm (unif Gate) (nonce 5), mean_comm (unif (Vec 6 Fq)) (nonce 5)]
        refine congrArg _ (funext fun y => ?_)
        rw [mean_comm (unif Gate) (unif (Vec 6 Fq))]
        exact congrArg _ (funext fun w => mean_comm _ _ _)
    _ ≤ _ := mean_le _ fun y _ => mean_le _ fun m' _ => by simpa only [eq_comm] using middle_mass (masked (A.app (modq y)) m')

theorem wide_mean {B : ℕ} (hB : B ≤ 13 * 1023) : 𝔼 A, wide B A ≤ 1 / 2 ^ 200 := (meanWide B hB).trans (by norm_num)
/-- Control: if the low part may open under a gate while the kept part is free, the bound on carried parts fails. The
proof takes a matrix with small `ε_k` and `ε_w`. -/
theorem early_fails : ¬ Detaches earlyWindow := by
  intro h
  obtain ⟨A, -, hA⟩ : ∃ A ∈ (univ : Finset Mat), kept A + wide 1023 A ≤ 1 / 2 ^ 175 + 1 / 2 ^ 200 :=
    exists_le_of_expect_le univ_nonempty ((expect_add_distrib _ _ _).trans_le
      (add_le_add kept_mean (wide_mean (by omega))))
  have b := h (fun _ => 0) loose (0, A) 0 _ glance 2
    (fun x _ => ind (∃ w1 V y, x = (some w1, some (V, none), some y) ∧ Fits A (w1, V) (keptOf y)))
    (by simp [Driver.Starts, glance, Prog.Calls, Ask.isAttempt]) fun _ _ => ind_le_one _
  have r := mean_glance (fun _ => 0) (0, A) (real (fixedHash fun _ => 0) loose (0, A) 0).make
  have d := mean_glance (fun _ => 0) (0, A) fun j _ => (real (fixedHash fun _ => 0) loose (0, A) 0).make j none
  rw [← real_eq] at r
  rw [← detached_eq] at d
  simp only [mean_make, Option.elim, mean_pure, keptOf_join, mean_const] at r d
  have r' := (low_passes A).trans (add_le_add_left (le_trans (b := _) ?_ (r.ge.trans (b.trans (add_le_add_left
    (d.le.trans (le_trans ?_ (fresh_fits A 1023))) _)))) _)
  · have k0 : 0 ≤ kept A := statDist_nonneg _ _
    have w0 := wide_nonneg 1023 A
    rw [if_pos (show loose.carry = true from rfl), ← ENNReal.ofReal_add (by norm_num) w0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) k0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at r'
    have small : (1 : ℝ) / 2 ^ 175 + 1 / 2 ^ 200 ≤ 0.01 := by norm_num
    change _ ≤ _ + ((2 : ℕ) : ℝ) * (2 * kept A) + _ at r'
    push_cast at r'
    linarith
  · rw [mean_nonce_join]
    refine mean_mono _ fun k _ => mean_mono _ fun f hf => le_mul_of_one_le_right' (le_mean _ fun m _ => ?_)
    exact (ind_pos ⟨f, hf, m, rfl⟩).ge
  · rw [mean_nonce_join]
    exact mean_mono _ fun k _ => mean_mono _ fun f _ => mul_le_of_le_one_left' (ind_le_one _)

/-- Under the game's own order of steps the same driver does not see the low part, since step 3 has not run. -/
theorem own_shuts (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) :
    ∀ r ∈ (run S (real (fixedHash H) S a s) glance).support, r.1.2.1 = none := by
  have : mean (outcome ownRules S (remake H S a s (real (fixedHash H) S a s).make) glance)
      (fun r => ind (¬ r.1.2.1 = none)) = 0 := by
    simp only [outcome, glance, mean_ask, mean_end, ownRules, host, law_bind, law_pure, mean_bind, mean_pure,
      List.nil_append, List.getElem?_cons_zero, put_one, remake_top, remake_low, not_true, ind_false, mean_const]
  rw [← real_eq, mean_ind_eq_zero] at this
  exact fun r hr => not_not.1 (this r hr)

set_option exponentiation.threshold 400 in
/-- Witness: at the design's slots there is a matrix at which honest runs of any length under the key 0, with carried parts,
lie within `2^-70` of the stock signer. -/
theorem carried_close (f : ℕ) (hf : f ≤ 12) :
    ∃ A : Mat, ∀ H mu n, statDist (law (signing (fixedHash H) ⟨design, f, true⟩ A 0 mu 0 n none))
      (law (firstSome (Stock.attempt (fixedHash H) 55 A 0 mu) n)) ≤ 1 / 2 ^ 70 := by
  obtain ⟨A, -, hA⟩ : ∃ A ∈ (univ : Finset Mat), Regularity.fine A + wide ((f + 1) * 1023) A + kept A ≤
      1 / 2 ^ 395 + 1 / 2 ^ 200 + 1 / 2 ^ 175 := exists_le_of_expect_le univ_nonempty (by
    rw [expect_add_distrib, expect_add_distrib]
    exact add_le_add (add_le_add Regularity.Main.meanFine.2 (wide_mean (by omega))) kept_mean)
  refine ⟨A, fun H mu n => ?_⟩
  have h := carried H ⟨design, f, true⟩ A 0 mu 0 n OnGuess.short_zero.1 OnGuess.short_zero.2 fun _ => ⟨le_rfl, by positivity⟩
  have p := (pass_often H A mu).2
  have f0 := Regularity.Main.meanFine.1 A
  have w0 := wide_nonneg ((f + 1) * 1023) A
  have k0 : 0 ≤ kept A := statDist_nonneg _ _
  have d := designDelta.2
  change _ * statDist _ _ ≤ 0.195356 * design.delta + wide ((f + 1) * 1023) A + 2 * kept A at h
  have s0 := statDist_nonneg (law (signing (fixedHash H) ⟨design, f, true⟩ A 0 mu 0 n none))
    (law (firstSome (Stock.attempt (fixedHash H) 55 A 0 mu) n))
  have t1 : (1 : ℝ) / 2 ^ 395 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have small : (1 : ℝ) / 2 ^ 200 + 1 / 2 ^ 200 + 1 / 2 ^ 175 ≤ 0.01 / 2 ^ 70 := by norm_num
  have tiny : (0.01 : ℝ) / 2 ^ 70 ≤ 0.01 := by norm_num
  have := mul_le_mul_of_nonneg_right (le_trans (show (0.19 : ℝ) ≤ 0.1953 - Regularity.fine A / 2 by linarith) p) s0
  linarith
end ExactSeeds.Witness
