import LowerBounds.Exact.Proof.View
import LowerBounds.Exact.Proof.Tuned
import LowerBounds.Exact.Proof.Seldom
import Common.Regularity.Main
import Common.Tools.Ring
/-! # One message: the real attempt against the simulation that calls a stock signer at a tuned rate

Under a fixed hash, the real attempt and `tuned` with the stock signer in place of its call give every test the same
chance up to `fine A / 2 + 2^-299`. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

variable {α : Type} (H : Bytes → Out)

/-- The result of an attempt on the nonce `y`. -/
def keyedOut (A : Mat) (s : Pair) (mu : Bytes) (y : Vec 5 Fq) : Shown :=
  let w := A.app y
  let c := cAt H mu (highBits w)
  let z := y + scale c (modq s.1)
  let p := pattern z (w - scale c (modq s.2)) (scale c (modq (low (image A s))))
  ((highBits w, ctAt H mu (highBits w), p), if Passes p then some ⟨ctAt H mu (highBits w), z, hintsOf p⟩ else none)

theorem attempt_bind (A : Mat) (s : Pair) (mu : Bytes) (F : Shown → Plain α) :
    (attempt (fixedHash H) A s mu >>= F) = (sample (boxInt 5 (-524287) 1048575) >>= fun b => F (keyedOut H A s mu (modq b))) := by
  simp only [attempt, challengeOf, fixedHash, prog_bind_assoc, prog_pure_bind]
  rfl

theorem pattern_of_passes {p : Pattern} (h : Passes p) : p = (fun _ => true, fun k => some (hintsOf p k)) := by
  refine Prod.ext (funext h.1) (funext fun k => ?_)
  have := h.2.1 k
  simp only [hintsOf]
  rcases hk : p.2 k with _ | _ | _ <;> simp_all

theorem low_of_passes {z : Vec 5 Fq} {r e : Vec 6 Fq} (h : Passes (pattern z r e)) (k : Fin (6 * 256)) :
    |lowBits r k| < 261888 - 196 := by
  by_contra hn
  exact h.2.1 k (if_neg hn)

theorem highBits_back {A : Mat} {s : Pair} {y : Vec 5 Fq} (o : Out) (k2 : size s.2 ≤ 4)
    (hl : ∀ k, |lowBits (A.app y - scale (sampleInBall o) (modq s.2)) k| < 261888 - 196) :
    highBits (A.app (y + scale (sampleInBall o) (modq s.1)) - scale (sampleInBall o) (image A s)) =
      highBits (A.app y - scale (sampleInBall o) (modq s.2)) ∧
    highBits (A.app y - scale (sampleInBall o) (modq s.2)) = highBits (A.app y) := by
  refine ⟨congrArg highBits ?_, funext fun k => ?_⟩
  · rw [Common.app_add, Common.app_scale, show image A s = A.app (modq s.1) + modq s.2 from rfl, Common.scale_add]; abel
  · have hb := abs_scale_key o k2 k
    have e : A.app y k = (A.app y - scale (sampleInBall o) (modq s.2)) k + ((scale (sampleInBall o) s.2 k : ℤ) : Fq) := by
      rw [scale_modq]; simp [modq]
    rw [highBits_apply, highBits_apply, e, hi_add (lowBits_apply _ k ▸ hl k) (by rw [abs_le] at hb; omega) (by rw [abs_le] at hb; omega)]

theorem shownOf_eq {A : Mat} {s : Pair} {mu : Bytes} {y : Vec 5 Fq} {f : Sig} (k2 : size s.2 ≤ 4)
    (h : (keyedOut H A s mu y).2 = some f) : shownOf (fixedHash H) A (image A s) f = pure (keyedOut H A s mu y) := by
  simp only [keyedOut] at h ⊢
  split_ifs at h ⊢ with hp
  obtain rfl := Option.some.inj h
  have hl := low_of_passes hp
  obtain ⟨b1, b2⟩ := highBits_back (A := A) (s := s) (y := y) (H (ctAt H mu (highBits (A.app y)))) k2 hl
  change (pure _ : Plain Shown) = _
  simp only [cAt] at b1 b2 hp ⊢
  rw [b1, b2, ← pattern_of_passes hp]

/-- The message representative under a fixed hash. -/
def muOf (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) : Bytes := take 64 (H (take 64 (H (PK.of a t).encode) ++ m))

theorem sign_eq (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) : Stock.sign (fixedHash H) 55 L a s m =
    firstSome ((fun b => (keyedOut H a.2 s (muOf H a (image a.2 s) m) (modq b)).2) <$>
      sample (boxInt 5 (-524287) 1048575)) L := by
  show firstSome (Stock.attempt (fixedHash H) 55 a.2 s (muOf H a (image a.2 s) m)) L = _
  rw [← stockAttempt, prog_map_eq, attempt_bind]
  rfl

/-- `tuned` with the stock signer in place of its call. -/
def inline (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) : Plain Shown := do
  let zero ← firstSome (round (fixedHash H) L (image a.2 s) (muOf H a (image a.2 s) m)) 300
  let answer ← if zero = some true then Stock.sign (fixedHash H) 55 (L + 1) a s m else pure none
  answer.elim ((·, none) <$> failing (fixedHash H) (image a.2 s) (muOf H a (image a.2 s) m))
    (shownOf (fixedHash H) a.2 (image a.2 s))

theorem le_add_ofReal {a b : ℝ≥0∞} {c : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a.toReal ≤ b.toReal + c) :
    a ≤ b + ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

theorem toReal_le_add {a b : ℝ≥0∞} {c : ℝ} (hb : b ≠ ⊤) (hc : 0 ≤ c) (h : a ≤ b + ENNReal.ofReal c) :
    a.toReal ≤ b.toReal + c := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at this

theorem plain_hash (e : Rho → Mat) : (World.plain H e).hash = fixedHash H := rfl

/-- One view's test, against the simulation. -/
theorem one_test {A : Mat} {s : Pair} {mu : Bytes} (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) (T : View → Plain Bool) :
    Pr' (attempt (fixedHash H) A s mu >>= fun r => T r.1) ≤ Pr' (simulate (fixedHash H) (image A s) mu >>= T) + fine A / 2 := by
  have h := oneAttempt_E Common.Regularity.Main.pieces Common.Regularity.sameSizes Common.Regularity.Main.envY
    Common.Regularity.Main.envF H A s mu k1 k2 (fun v => Pr' (T v)) (fun v => Pr'_range _)
  rw [E_Pr', E_Pr', prog_bind_map] at h
  linarith [(abs_le.1 h).2]

/-- The programs of the reduction, read as programs with no calls. -/
theorem allFail_plain (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    (allFail (fixedHash H) t mu n : Plain Bool) =
      Option.isNone <$> firstSome ((fun v : View => if Passes v.2.2 then some () else none) <$>
        (simulate (fixedHash H) t mu : Plain View)) n := rfl
theorem failing_plain (t : Vec 6 Fq) (mu : Bytes) :
    (failing (fixedHash H) t mu : Plain View) =
      (·.getD (0, [], fun _ => false, fun _ => none)) <$> firstSome ((fun v : View => if Passes v.2.2 then none else
        some v) <$> (simulate (fixedHash H) t mu : Plain View)) 128 := rfl

theorem allFail_true (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) :
    pr (allFail (fixedHash H) t mu n : Plain Bool) true =
      (1 - chanceOf (simulate (fixedHash H) t mu) fun v => Passes v.2.2) ^ n := by
  rw [allFail_plain, pr_isNone, pr_first_none, ← chanceOf_not,
    pr_none (q := fun v : View => ¬ Passes v.2.2) fun v => ?_]
  by_cases h : Passes v.2.2 <;> simp [h]

/-- The failing view gives at least the share of the simulation's failing views. -/
theorem failing_ge (t : Vec 6 Fq) (mu : Bytes) (D : Shown → Plain Bool) :
    let a := chanceOf (simulate (fixedHash H) t mu) fun v => Passes v.2.2
    (1 - a ^ 128) * Pr' (simulate (fixedHash H) t mu >>= fun v => if Passes v.2.2 then pure false else D (v, none)) ≤
      (1 - a) * Pr' (((·, none) <$> (failing (fixedHash H) t mu : Plain View)) >>= D) := by
  intro a
  let g : View → Option View := fun v => if Passes v.2.2 then none else some v
  have ea : pr (g <$> simulate (fixedHash H) t mu) none = a :=
    pr_none fun v => by by_cases h : Passes v.2.2 <;> simp [g, h]
  have a1 : a ≤ 1 := (Pr'_range _).2
  have e1 : (((·, none) <$> (failing (fixedHash H) t mu : Plain View)) >>= D) =
      firstSome (g <$> simulate (fixedHash H) t mu) 128 >>= fun o =>
        o.elim (D ((0, [], fun _ => false, fun _ => none), none)) fun v => D (v, none) := by
    rw [failing_plain, prog_bind_map, prog_bind_map]
    exact congrArg _ (funext fun (o : Option View) => by cases o <;> rfl)
  have e2 : (g <$> simulate (fixedHash H) t mu >>= fun o => o.elim (pure false) fun v => D (v, none)) =
      simulate (fixedHash H) t mu >>= fun v => if Passes v.2.2 then pure false else D (v, none) := by
    rw [prog_bind_map]
    exact congrArg _ (funext fun v => by simp only [g]; split <;> rfl)
  rw [e1, first_elim, e2, ea, mul_add, ← mul_assoc, ← mul_assoc, mul_neg_geom_sum]
  exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sub_nonneg.2 a1)
    (pow_nonneg (Pr'_range _).1 _)) (Pr'_range _).1)

set_option exponentiation.threshold 400 in
theorem caps_le : (1 / 2 ^ 300 + 0.1954 ^ 128 : ℝ) ≤ 1 / 2 ^ 299 := by norm_num

/-- The inline simulation, with the draw and the answer split out. -/
theorem inline_bind (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) (D : Shown → Plain Bool) :
    (inline H L a s m >>= D) = firstSome (round (fixedHash H) L (image a.2 s) (muOf H a (image a.2 s) m)) 300 >>= fun z =>
      if z = some true then Stock.sign (fixedHash H) 55 (L + 1) a s m >>= fun x =>
        x.elim (((·, none) <$> failing (fixedHash H) (image a.2 s) (muOf H a (image a.2 s) m)) >>= D)
          fun f => shownOf (fixedHash H) a.2 (image a.2 s) f >>= D
      else ((·, none) <$> failing (fixedHash H) (image a.2 s) (muOf H a (image a.2 s) m)) >>= D := by
  rw [inline, prog_bind_assoc]
  refine congrArg _ (funext fun z => ?_)
  split
  · simp only [prog_bind_assoc]
    exact congrArg _ (funext fun x => by cases x <;> rfl)
  · rfl

theorem step_le (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4)
    (D : Shown → Plain Bool) :
    prob (attempt (fixedHash H) a.2 s (muOf H a (image a.2 s) m) >>= D) ≤
      prob (inline H L a s m >>= D) + ENNReal.ofReal (fine a.2 / 2 + 1 / 2 ^ 299) := by
  refine le_add_ofReal (prob_ne_top _) (prob_ne_top _) ?_
  change Pr' _ ≤ Pr' _ + _
  set A := a.2
  set t := image A s
  set mu := muOf H a t m
  let box : Plain (Vec 5 ℤ) := sample (boxInt 5 (-524287) 1048575)
  let o : Vec 5 ℤ → Option Sig := fun b => (keyedOut H A s mu (modq b)).2
  let G : Sig → Plain Bool := fun f => shownOf (fixedHash H) A t f >>= D
  let T0 : View → Plain Bool := fun v => if Passes v.2.2 then pure false else D (v, none)
  let sim : Plain View := simulate (fixedHash H) t mu
  let p := chanceOf (attempt (fixedHash H) A s mu) fun r => Passes r.1.2.2
  let av := chanceOf sim fun v => Passes v.2.2
  have hchance : p = chanceOf box fun b => Passes (keyedOut H A s mu (modq b)).1.2.2 := by
    simp only [p, chanceOf, attempt_bind]
    rfl
  have ep : pr (o <$> box) none = 1 - p := by
    rw [hchance, ← chanceOf_not]
    refine pr_none fun b => ?_
    simp only [o, keyedOut]
    split_ifs with h <;> simp [h]
  have left : Pr' (attempt (fixedHash H) A s mu >>= D) =
      Pr' (o <$> box >>= fun x => x.elim (pure false) G) + Pr' (attempt (fixedHash H) A s mu >>= fun r => T0 r.1) := by
    rw [attempt_bind, attempt_bind, prog_bind_map]
    refine Pr'_bind_add fun b => ?_
    cases h : (keyedOut H A s mu (modq b)).2 with
    | none =>
      have hp : ¬ Passes (keyedOut H A s mu (modq b)).1.2.2 := by
        intro hp; simp only [keyedOut] at h hp; rw [if_pos hp] at h; cases h
      have ek : keyedOut H A s mu (modq b) = ((keyedOut H A s mu (modq b)).1, none) := Prod.ext rfl h
      simp only [o, h, Option.elim_none, prob_false, zero_add, T0, if_neg hp]
      rw [← ek]
    | some f =>
      have hp : Passes (keyedOut H A s mu (modq b)).1.2.2 := by
        by_contra hp; simp only [keyedOut] at h hp; rw [if_neg hp] at h; cases h
      simp only [o, h, Option.elim_some, T0, if_pos hp, prob_false, add_zero, G]
      rw [shownOf_eq H k2 h, prog_pure_bind]
  have h0 := one_test H (A := A) (mu := mu) k1 k2 T0
  have h1 := one_test H (A := A) (mu := mu) k1 k2 fun v => if Passes v.2.2 then pure true else D (v, none)
  have hY := (Pr'_range (sim >>= fun v => if Passes v.2.2 then pure true else D (v, none))).2
  rw [Pr'_ite_true] at hY
  rw [Pr'_ite_true (d := attempt (fixedHash H) A s mu) (q := fun r => Passes r.1.2.2) (U := fun r => D (r.1, none)),
    Pr'_ite_true] at h1
  have hS := elim_le (o <$> box) G
  obtain ⟨τ, τ0, τ1, hc⟩ := draw_law (L := L) (run := allFail (fixedHash H) t mu) (allFail_true H t mu) 300
  have ha : av ≤ 0.1954 := seldom H t mu
  have hF := failing_ge H t mu D
  have a0 : 0 ≤ av := (Pr'_range _).1
  have small : τ + av ^ 128 ≤ 1 / 2 ^ 299 := (add_le_add τ1 (pow_le_pow_left₀ a0 ha 128)).trans caps_le
  rw [left, inline_bind, Pr'_choose, sign_eq, first_elim]
  have e_round : (round (fixedHash H) L t mu : Plain (Option Bool)) = roundOf (allFail (fixedHash H) t mu) L := rfl
  rw [e_round]
  rw [ep] at hS ⊢
  rw [sub_sub_cancel] at hS
  exact (parts_le (Pr'_range _).1 (Pr'_range _).2 a0 (by linarith) (Pr'_range _).1 hS (Pr'_range _).1 hY
    h0 h1 τ0 (pow_nonneg a0 128) hc (Pr'_range _).1 hF).trans
    (add_le_add le_rfl (add_le_add le_rfl small))

end LowerBounds.Exact
