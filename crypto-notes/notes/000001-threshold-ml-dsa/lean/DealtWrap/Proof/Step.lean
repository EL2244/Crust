import DealtWrap.Proof.Plan
import DealtWrap.Proof.Inside
import DealtWrap.Proof.Call
import DealtWrap.Proof.Loop
/-! # One step of the hybrid, on Sign and on Spoil -/
noncomputable section
namespace DealtWrap
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open Gyre.Online (Closed Short pass cOf ctOf challengeOf_fixed law_ret law_pure law_draw law_bind law_bind' law_map law_sample
  masks maskSample acceptedBy geo normRate embed)
open Graupel.Gyre.Online (asks callOnce)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable (H : Bytes → Out) (L : ℕ) (A : Mat) (s : Pair) (t : Vec 6 Fq) (k : Kind) (mu : Bytes)

attribute [local irreducible] Passes

/-! ## Failing views -/
theorem failing_eq (n) : failing (fixedHash H) A t k mu n =
    firstFail (unif View) (fun v => Passes k A t (cOf H mu v.1) v) id 0 n := rfl

set_option exponentiation.threshold 400 in
theorem failNear (hr : Rare) {φ : View → ℝ≥0∞} (hφ : ∀ v, φ v ≤ 1) : mean (law (failing (fixedHash H) A t k mu 128)) φ ≤
    mean (law (failing (fixedHash H) A t k mu 127)) φ + .ofReal (1 / 2 ^ 300) := by
  rw [failing_eq, failing_eq]
  refine (first_near _ _ _ _ hφ 127).trans (add_le_add le_rfl ((pow_le_pow_left' (hr k A t (cOf H mu)) 127).trans ?_))
  rw [← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ## Sign -/
variable (φ : Shown × Option Sig → ℝ≥0∞)
/-- The mean of `φ` at a failing view. -/
def atFailing (n : ℕ) : ℝ≥0∞ := mean (law (failing (fixedHash H) A (image A s) k mu n)) fun v => φ ((v, none), none)
def onReject : ℝ≥0∞ := mean (law (sign (fixedHash H) A s k mu)) fun r => if r.2.isSome then 0 else φ r

theorem mean_view (b : Vec 6 Fq) (ψ : View × Bytes × (Fin 256 → ℤ) → ℝ≥0∞) : mean (law (view (fixedHash H) A s b k mu)) ψ =
    mean (draw A b) fun d => ψ (d.view k s (cOf H mu d.w1), ctOf H mu d.w1, cOf H mu d.w1) := by
  unfold view
  rw [law_bind, law_sample, mean_bind]
  exact congrArg _ (funext fun d => by simp only [challengeOf_fixed, pure_bind, law_pure, mean_pure])

theorem mean_sign (ψ : Shown × Option Sig → ℝ≥0∞) : mean (law (sign (fixedHash H) A s k mu)) ψ =
    mean masks fun m => mean (law (view (fixedHash H) A s (maskSample A m) k mu)) fun x =>
      if Passes k A (image A s) x.2.2 x.1 then ψ ((x.1, some m.1), some (signature A (image A s) x.2.1 x.2.2 x.1 m.1))
      else ψ ((x.1, none), none) := by
  unfold sign
  rw [law_bind, law_sample, mean_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨v, ct, c⟩ := x
  dsimp only
  rw [law_pure, mean_pure]; split_ifs <;> rfl

theorem mean_probe (b : Vec 6 Fq) (j msg) : mean (law ((probe (fixedHash H) A s b).sign j k msg mu)) φ =
    mean (law (view (fixedHash H) A s b k mu)) fun x =>
      if Passes k A (image A s) x.2.2 x.1 then atFailing H A s k mu φ 127 else φ ((x.1, none), none) := by
  unfold probe
  dsimp only
  rw [law_bind, mean_bind]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨v, ct, c⟩ := x
  dsimp only
  split_ifs
  · rw [law_bind, mean_bind]; simp only [law_pure, mean_pure]; rfl
  · rw [law_bind, law_pure, PMF.pure_bind, law_pure, mean_pure]

theorem true_eq (j msg) : mean (masks.bind fun m => law ((probe (fixedHash H) A s (maskSample A m)).sign j k msg mu)) φ =
    acceptedBy (law (sign (fixedHash H) A s k mu)) (fun _ => 1) * atFailing H A s k mu φ 127 + onReject H A s k mu φ := by
  rw [acceptedBy, onReject, mean_sign, mean_sign, mean_bind, ← mean_mul_const, ← mean_add]
  refine congrArg _ (funext fun m => ?_)
  rw [mean_probe, ← mean_mul_const, ← mean_add]
  exact congrArg _ (funext fun x => by split_ifs <;> simp_all)

theorem mean_shift {α : Type} (e : Vec 6 Fq) (g : Vec 6 Fq → PMF α) : ((unif _).bind fun b => g (b + e)) = (unif _).bind g := by
  conv_rhs => rw [← unif_map_add e, PMF.bind_map]
  exact congrArg _ (funext fun b => by simp [add_comm])

theorem flat_mean (hu : UniformView) (g : View → (Fin 256 → ℤ) → ℝ≥0∞) (r : Vec 6 (ZMod 16) → Fin 256 → ℤ) :
    (mean (unif (Vec 6 Fq)) fun b => mean (draw A b) fun d => g (d.view k s (r d.w1)) (r d.w1)) =
      mean (unif View) fun v => g v (r v.1) := by
  have := congrArg (mean · fun v : View => g v (r v.1)) (hu A s k fun x => r x.1)
  rw [mean_map, mean_bind] at this
  exact this
theorem flat_eq (hu : UniformView) (e : Vec 6 Fq) (j msg) :
    mean ((unif _).bind fun b => law ((probe (fixedHash H) A s (b + e)).sign j k msg mu)) φ = atFailing H A s k mu φ 128 := by
  rw [mean_shift e fun b => law ((probe (fixedHash H) A s b).sign j k msg mu), mean_bind]
  refine (mean_congr _ fun b _ => (mean_probe H A s k mu φ b j msg).trans (mean_view H A s k mu b _)).trans ?_
  refine Eq.trans (by dsimp only) ((flat_mean A s k hu (fun v c => if Passes k A (image A s) c v then
    atFailing H A s k mu φ 127 else φ ((v, none), none)) (cOf H mu)).trans ?_)
  simp only [atFailing, failing_eq]
  exact (first_succ _ _ id 0 (fun v => φ ((v, none), none)) 127).symm

/-- The loss of one step. -/
def stepLoss (A : Mat) : ℝ := min 1 (1.02 * fine A) + 1 / 2 ^ 299

theorem own_eq (a : Rho × Mat) (pk msg j) (hp : pk = PK.of a (image a.2 s)) :
    law ((simulated (fixedHash H) L a.2 (image a.2 s) (Stock.sign (fixedHash H) 55 L a s)).sign j k msg (Gyre.Online.muOf H pk msg)) =
      callOnce nu H L a.2 s (Gyre.Online.muOf H pk msg) (fit (fixedHash H) a.2 (image a.2 s) k)
        ((·, none) <$> failing (fixedHash H) a.2 (image a.2 s) k (Gyre.Online.muOf H pk msg) 128) := by
  subst hp; rfl

theorem signStep (ho : OneMass) (hu : UniformView) (hr : Rare) (hn : 1 ≤ nu ∧ nu ≤ 2.04) (hs : Short s) (hL : 1 ≤ L)
    (hg : nu ≤ geo L normRate) (hf : 0 ≤ fine A) (e : Vec 6 Fq) (j msg) (g : Shown → Sig → ℝ≥0∞) (G : ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1)
    (h2 : ∀ y σ, φ (y, none) ≤ φ (y, some σ) + g y σ) (h3 : ∀ y, ∑' σ, g y σ ≤ G) :
    mean (law (sign (fixedHash H) A s k mu)) φ +
      mean ((unif _).bind fun b => law ((probe (fixedHash H) A s (b + e)).sign j k msg mu)) φ ≤
    mean (callOnce nu H L A s mu (fit (fixedHash H) A (image A s) k)
        ((·, none) <$> failing (fixedHash H) A (image A s) k mu 128)) φ +
      mean (masks.bind fun m => law ((probe (fixedHash H) A s (maskSample A m)).sign j k msg mu)) φ +
      (.ofReal (stepLoss A) + G * (L * 2⁻¹ ^ 25600)) := by
  have main := Call.oneCall H L A s mu (fit (fixedHash H) A (image A s) k)
    ((·, none) <$> failing (fixedHash H) A (image A s) k mu 128) hn.1 hL hg (law (sign (fixedHash H) A s k mu)) φ g G hs
    (fun x σ => ho H A s k mu x σ hs) h1 h2 h3
  rw [law_map, mean_map] at main
  have split : mean (law (sign (fixedHash H) A s k mu)) φ =
      acceptedBy (law (sign (fixedHash H) A s k mu)) φ + onReject H A s k mu φ := by
    rw [acceptedBy, onReject, ← mean_add]
    exact congrArg _ (funext fun r => by split_ifs <;> simp)
  have near : atFailing H A s k mu φ 128 ≤ atFailing H A s k mu φ 127 + .ofReal (1 / 2 ^ 300) :=
    failNear H A _ k mu hr fun v => h1 _
  have hP : acceptedBy (law (sign (fixedHash H) A s k mu)) (fun _ => 1) ≤ 1 := mean_le_one _ fun r => by split_ifs <;> simp
  have loss : ENNReal.ofReal (min 1 (nu / 2 * fine A) + 1 / 2 ^ 300) + .ofReal (1 / 2 ^ 300) ≤ .ofReal (stepLoss A) := by
    have h0 : (0 : ℝ) ≤ 1 / 2 ^ 300 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
    rw [← ENNReal.ofReal_add (add_nonneg (le_min zero_le_one (mul_nonneg (by linarith [hn.1]) hf)) h0) h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 : ℝ) / 2 ^ 299 = 1 / 2 ^ 300 + 1 / 2 ^ 300 := by
      rw [show (2 : ℝ) ^ 300 = 2 ^ 299 * 2 from pow_succ 2 299]; generalize (2 : ℝ) ^ 299 = x; ring
    rw [stepLoss, this, add_assoc]
    exact add_le_add (min_le_min le_rfl (mul_le_mul_of_nonneg_right (by linarith [hn.2]) hf)) le_rfl
  rw [split, true_eq, flat_eq H A s k mu φ hu]
  change _ + (1 - _) * atFailing H A s k mu φ 128 ≤ _ at main
  generalize acceptedBy (law (sign (fixedHash H) A s k mu)) φ = X at *
  generalize acceptedBy (law (sign (fixedHash H) A s k mu)) (fun _ => 1) = P at *
  generalize atFailing H A s k mu φ 128 = Y at *
  generalize atFailing H A s k mu φ 127 = Y' at *
  generalize G * ((L : ℝ≥0∞) * 2⁻¹ ^ 25600) = K at *
  generalize ENNReal.ofReal (1 / 2 ^ 300) = ε at *
  generalize ENNReal.ofReal (min 1 (nu / 2 * fine A) + 1 / 2 ^ 300) = l at *
  generalize onReject H A s k mu φ = Z
  have hY : Y ≤ (1 - P) * Y + (P * Y' + ε) := by
    calc Y = (1 - P) * Y + P * Y := by rw [← add_mul, tsub_add_cancel_of_le hP, one_mul]
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul' le_rfl near).trans (by
          rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' hP)))
  calc X + Z + Y ≤ X + Z + ((1 - P) * Y + (P * Y' + ε)) := add_le_add le_rfl hY
    _ = (X + (1 - P) * Y) + (P * Y' + Z) + ε := by ring
    _ ≤ (_ + l + K) + (P * Y' + Z) + ε := add_le_add (add_le_add main le_rfl) le_rfl
    _ = _ + (P * Y' + Z) + ((l + ε) + K) := by ring
    _ ≤ _ := add_le_add le_rfl (add_le_add loss le_rfl)

/-! ## Spoil -/
theorem spoilStep (hu : UniformView) (e : Vec 6 Fq) (ψ : form.Early × (form.Named → form.Late) → ℝ≥0∞) (h : Form.Once ψ) :
    mean ((unif _).bind fun b => law (spoil A s (b + e) k)) ψ =
      mean (law (do let v ← sample (unif View); pure (early k v, fun _ => late k v) : Closed _)) ψ := by
  refine h _ _ fun c => ?_
  rw [mean_shift e fun b => law (spoil A s b k), law_bind, law_sample, ← hu A s k fun _ => c]
  simp only [spoil, law_bind, law_sample, law_pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_map, Function.comp_def]
  refine congrArg _ (funext fun b => congrArg _ (funext fun d => ?_))
  cases k <;> rfl

/-! ## The simulation -/
section Natural
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (hash : Bytes → Prog Q R Out) (g : (x : Q) → Prog Q' R' (R x))
theorem via_failing (n) : (failing hash A t k mu n).via g = failing (fun x => (hash x).via g) A t k mu n := by
  simp only [failing, via_map, via_firstSome, via_bind, via_sample, via_challengeOf', via_pure]
theorem via_fit (σ) : (fit hash A t k σ).via g = fit (fun x => (hash x).via g) A t k σ := by
  simp only [fit, via_bind, via_sample, via_pure]
end Natural
/-- The simulation's parts. -/
def sim : form.Sim where
  coin mu := asks nu (fixedHash H) L t mu
  after k mu σ := do (← σ.elim (pure none) (fit (fixedHash H) A t k)).elim ((·, none) <$> failing (fixedHash H) A t k mu 128) pure
  spoil k := do let v ← sample (unif View); pure (early k v, fun _ => late k v)

theorem follows {Q : Type} {R : Q → Type} (signer : Bytes → Prog Q R (Option Sig)) :
    (sim H L A t).Follows signer (simulated (fun x => pure (H x)) L A t signer) := by
  refine ⟨fun j k m mu => ?_, fun j k => rfl⟩
  have e1 : (embed (asks nu (fixedHash H) L t mu) : Prog Q R Prop) = asks nu (fun x => pure (H x)) L t mu :=
    Graupel.Gyre.Online.via_asks (fixedHash H) _ L t mu
  have e2 (σ : Option Sig) : (embed ((sim H L A t).after k mu σ) : Prog Q R Shown) =
      σ.elim (pure none) (fit (fun x => pure (H x)) A t k) >>= fun x =>
        x.elim ((·, none) <$> failing (fun x => pure (H x)) A t k mu 128) pure := by
    unfold embed sim
    dsimp only
    rw [via_bind]
    congr 1
    · cases σ
      · rfl
      · exact via_fit ..
    · funext x
      cases x
      · simp only [Option.elim_none, via_map, via_failing]; rfl
      · rfl
  simp only [e2]
  unfold simulated sim
  dsimp only
  rw [e1]
  refine congrArg _ (funext fun a => ?_)
  split_ifs <;> simp only [map_bind, bind_pure_comp, pure_bind]

theorem asksOnce : Asks := by
  intro W L n B hB pk
  refine Form.asks_of W L n B _ pk (hB pk) fun hash signer hh hs => ⟨fun j k m mu => ?_, fun j k => ?_⟩
  · refine Prog.Calls.bind (a := 0) (b := 1) (Graupel.Gyre.Online.calls_asks hh L _ mu) fun b => ?_
    have fail : (failing hash pk.1.2 pk.2 k mu 128).Calls Sum.isRight 0 := by
      refine Prog.Calls.map ?_
      have := Prog.Calls.firstSome (o := Sum.isRight) (a := 0) (p := do
        let v ← sample (unif View)
        let (_, c) ← challengeOf hash mu v.1
        pure (if Passes k pk.1.2 pk.2 c v then none else some v))
        (Prog.Calls.sample_bind fun v => Prog.Calls.bind (b := 0) (Gyre.Online.calls_challenge hh mu v.1) fun _ => trivial) 128
      simpa using this
    have rest (σ : Option Sig) : Prog.Calls Sum.isRight (do
        let shown ← σ.elim (pure none) (fit hash pk.1.2 pk.2 k)
        pure (← shown.elim ((·, none) <$> failing hash pk.1.2 pk.2 k mu 128) pure, σ) : LowerBounds.Exact.Asker W (Shown × Option Sig)) 0 := by
      refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun shown => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
      · cases σ with
        | none => trivial
        | some σ => exact Prog.Calls.bind (b := 0) (hh _) fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => trivial
      · cases shown with
        | none => exact Prog.Calls.map fail
        | some x => trivial
    split_ifs
    · exact Prog.Calls.bind (a := 1) (b := 0) (hs m) rest
    · exact (rest none).mono (Nat.zero_le 1)
  · exact Prog.Calls.sample_bind fun _ => trivial
end DealtWrap
