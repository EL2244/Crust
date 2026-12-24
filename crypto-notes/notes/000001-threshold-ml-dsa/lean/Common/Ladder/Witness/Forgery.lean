import Common.Ladder.Proof.Forgery
/-! # Witnesses and controls for the claims on forgery

The games can be won, the bound `724481` cannot be lowered by one, and the premise that the hash is a function cannot be
dropped. -/
noncomputable section
namespace Common.Ladder.Witness
open Classical Finset Function
open scoped ENNReal

/-! ## Statements -/
/-- The forger against the zero key: `z = 0`, no hints, and the hash of `μ` and `w₁ = 0`. -/
def zeroForger (W : World) : KeyOnly W := fun k => do
  let mu ← digest W.hash (.of k.1 k.2) []
  pure ([], ⟨take 48 (← W.hash (mu ++ w1Encode 0)), 0, fun _ => false⟩)
/-- Under the zero key it always wins, in every world with a consistent hash. So a key distribution for which MLWE is
easy gives no security. -/
def ZeroKeyFalls : Prop := ∀ (W : World) full, W.Consistent → W.nma full (pure 0) 55 (zeroForger W) = 1
/-- With the bound lowered by one, the first clause of `KeyOnlyForgery` fails in a world with a fixed hash. -/
def BoundIsTight : Prop := ∃ (W : World) (B : KeyOnly W), W.Consistent ∧
  ¬ W.nma true Stock.key 55 B ≤ W.mlwe65 (toMlwe W true 55 B) + W.stmsis 724481 724480 (toStmsis W true B)
/-- In a world whose hash changes its answers, the clause fails at the true bound. -/
def ConsistencyIsNeeded : Prop := ∃ (W : World) (B : KeyOnly W),
  ¬ W.nma true Stock.key 55 B ≤ W.mlwe65 (toMlwe W true 55 B) + W.stmsis65 (toStmsis W true B)
/-- The game of two signatures can be won through MSIS alone: under the zero matrix, with one `w₁` and no collision. -/
def TwiceFalls : Prop := ∃ (W : World) (B : Twice W), W.Consistent ∧ twice B = 1 ∧ W.msis65 (toMsis B) = 1 ∧
  collision W.env (fun x => take 48 <$> W.hash x) (toCollision B) = 0

/-! ## Proofs -/
variable {Q : Type} {R : Q → Type}
theorem pr_eq_one (E : Env Q R) {p : Prog Q R Prop} (e : ∀ s, ∀ r ∈ (lawWith E.answer p s).support, r.1) : E.Pr p = 1 := by
  simp only [pr_eq, fun s => win_eq_one E.answer (e s), mul_one, PMF.tsum_coe, ENNReal.toReal_one]
theorem pr_eq_zero (E : Env Q R) {p : Prog Q R Prop} (e : ∀ s, ∀ r ∈ (lawWith E.answer p s).support, ¬ r.1) : E.Pr p = 0 := by
  simp only [pr_eq, fun s => win_eq_zero E.answer (e s), mul_zero, tsum_zero, ENNReal.toReal_zero]
theorem pr_lt_one (E : Env Q R) {p : Prog Q R Prop} {s r} (hs : s ∈ E.start.support)
    (hr : r ∈ (lawWith E.answer p s).support) (c : ¬ r.1) : E.Pr p < 1 := by
  refine (pr_le_one E p).lt_of_ne fun e => c ?_
  have h := (PMF.apply_eq_one_iff _ _).1 ((ENNReal.toReal_eq_one_iff _).1 e)
  have : r.1 ∈ (E.law p).support :=
    (PMF.mem_support_bind_iff _ _ _).2 ⟨s, hs, (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩⟩
  rw [h] at this; exact of_eq_true this
theorem mem_sample {α σ : Type} {h : (x : Q) → σ → PMF (R x × σ)} {p : PMF α} {s r} :
    r ∈ (lawWith h (sample p) s).support ↔ r.1 ∈ p.support ∧ r.2 = s := by
  rw [lawWith_sample, PMF.mem_support_map_iff]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨ha, rfl⟩, fun ⟨ha, e⟩ => ⟨r.1, ha, e ▸ rfl⟩⟩
theorem size_zero : size (centred (0 : Vec 5 Fq)) = 0 := by simp [size, centred]
theorem useHint_zero : useHint false 0 = 0 ∧ useHint true 0 = 15 := by decide
theorem high_zero : high 0 = 0 := by funext i; simp [high_form, modpm]
/-- With `z = 0` and `c t₁ = 0`, Verify rounds the zero vector. -/
theorem w1At_zero {k : PK} {ct h o} (e : scale (sampleInBall o) (scaleUp k.t1) = 0) (i) :
    w1At k ⟨ct, 0, h⟩ o i = useHint (h i) 0 := by
  rw [w1At, app_zero]; erw [e]; simp
theorem scaleUp_zero : scaleUp 0 = 0 := by funext i; simp [scaleUp]

theorem zeroKeyFalls : ZeroKeyFalls := fun W full hW => by
  rw [nma_eq]
  refine pr_eq_one _ fun s r hr => ?_
  simp only [toMlwe, zeroForger, accepts_eq, bind_assoc, pure_bind, mem_bind, mem_pure, mem_sample, of_shown] at hr
  obtain ⟨a, -, x, ⟨hx, -⟩, mu, hmu, o, ho, mu', hmu', c, hc, o', ho', rfl⟩ := hr
  have ex : x.1 = 0 := (PMF.mem_support_pure_iff _ _).1 hx
  have ew : w1At (PK.of a.1 (image a.1.2 x.1)) ⟨take 48 o.1, 0, fun _ => false⟩ c.1 = 0 := funext fun i => by
    rw [w1At_zero (by rw [ex, image_zero, PK.of, high_zero, scaleUp_zero, scale_zero])]; exact useHint_zero.1
  rw [ew, ← digest_again hW hmu (Reach.of ho) hmu'] at ho'
  exact ⟨⟨by rw [size_zero]; omega, by rw [again hW ho ((Reach.of hmu').trans (Reach.of hc)) ho']⟩, by simp [weight]⟩

/-- An answer on which SampleInBall gives 49 coefficients `-1`. -/
def heavy : Out := fun i => if 8 ≤ i.val ∧ i.val < 57 then .ofNat _ (i.val + 199) else 255
/-- An answer on which SampleInBall runs out of bytes at once. -/
def light : Out := fun _ => 255
set_option maxRecDepth 100000 in
theorem sum_heavy : ∑ k, sampleInBall heavy k = -49 := by decide +kernel
set_option maxRecDepth 100000 in
theorem light_zero : sampleInBall light = 0 := funext (by decide +kernel)
/-- The last coefficient of the first ring element. -/
def last : Fin (6 * 256) := finProdFinEquiv ((0 : Fin 6), (255 : Fin 256))
theorem scale_heavy (x : Fq) : scale (sampleInBall heavy) (fun _ : Fin (6 * 256) => x) last = -49 * x := by
  have : last.modNat = 255 := by decide
  simp only [scale, ringMul, this, show ∀ e : Fin 256, e ≤ 255 from fun e => Fin.le_last e, if_true, ← sum_mul]
  rw [show (∑ e : Fin 256, ((sampleInBall heavy (255 - e) : ℤ) : Fq)) = ∑ e, ((sampleInBall heavy e : ℤ) : Fq) from
    (Equiv.subLeft 255).sum_comp fun e => ((sampleInBall heavy e : ℤ) : Fq), ← Int.cast_sum, sum_heavy]
  norm_num
/-- A forger whose fixed signature always passes has no advantage against MLWE. -/
theorem sure {W : World} {B : KeyOnly W}
    (e : ∀ a t s, ∀ r ∈ (lawWith W.env.answer (toMlwe W true 55 B a t) s).support,
      s ∈ ⋃ s₀ ∈ W.env.start.support, Prod.snd '' (lawWith W.env.answer W.matrix s₀).support → r.1) :
    W.nma true Stock.key 55 B = 1 ∧ W.mlwe65 (toMlwe W true 55 B) = 0 := by
  have one {T : Type} (p : Rho × Mat → PMF T) (f : Rho × Mat → T → Vec 6 Fq) :
      W.env.Pr (do let a ← W.matrix; toMlwe W true 55 B a (f a (← sample (p a)))) = 1 := by
    rw [pr_eq, ← ENNReal.toReal_one, ← W.env.start.tsum_coe]
    refine congrArg _ (tsum_congr fun s => ?_)
    by_cases hs : s ∈ W.env.start.support
    · rw [win_eq_one _ fun r hr => ?_, mul_one]
      simp only [mem_bind, mem_sample] at hr
      obtain ⟨a, ha, x, ⟨-, hx⟩, hr⟩ := hr
      exact e _ _ _ r hr (Set.mem_biUnion hs ⟨a, ha, hx.symm⟩)
    · rw [(PMF.apply_eq_zero_iff _ _).2 hs, zero_mul]
  have h1 := one (fun _ => Stock.key) fun a s => image a.2 s
  have h2 := one (fun _ => unif (Vec 6 Fq)) fun _ t => t
  exact ⟨by rw [nma_eq, h1], by simp only [World.mlwe65, World.mlwe, lwe]; rw [h1, h2, sub_self]⟩

/-- One run whose gap passes the bound keeps the success below 1. -/
theorem stmsis_lt {W : World} {b₁ b₂ : ℕ} {B : Rho × Mat → Vec 6 Fq → W.Prog World.Target} {s₀ a}
    (h₀ : s₀ ∈ W.env.start.support) (ha : a ∈ (lawWith W.env.answer W.matrix s₀).support) (t : Vec 6 Fq) {y c}
    (hy : y ∈ (lawWith W.env.answer (B a.1 t) a.2).support)
    (hc : c ∈ (lawWith W.env.answer (challengeOf W.hash y.1.1 y.1.2.1) y.2).support)
    (big : b₂ < ((523776 * (y.1.2.1 last).val : Fq) - (a.1.2.app y.1.2.2 last - scale c.1.2 t last)).valMinAbs.natAbs) :
    W.stmsis b₁ b₂ B < 1 :=
  pr_lt_one _ h₀ (mem_bind.2 ⟨a, ha, mem_bind.2 ⟨(t, a.2), mem_sample.2 ⟨by simp, rfl⟩,
    mem_bind.2 ⟨y, hy, mem_bind.2 ⟨c, hc, mem_pure.2 rfl⟩⟩⟩⟩) fun w => absurd (size_le_iff.1 w.2.2 last) (not_le.2 big)

theorem boundIsTight : BoundIsTight := by
  let W := World.plain (fun _ => heavy) fun _ => 0
  let B : KeyOnly W := fun _ => pure ([], ⟨take 48 heavy, 0, fun i => i = last⟩)
  have hash x : W.hash x = pure heavy := rfl
  refine ⟨W, B, (worlds.2.2 _ _).1, ?_⟩
  obtain ⟨h1, h2⟩ := sure (W := W) (B := B) fun a t s r hr _ => by
    simp only [toMlwe, B, accepts_eq, digest_eq, hash, pure_bind, mem_pure] at hr
    rw [hr]
    exact ⟨⟨by rw [size_zero]; omega, trivial⟩, by simp [weight, filter_eq']⟩
  rw [h1, h2, zero_add, not_le]
  obtain ⟨a, ha⟩ := (lawWith W.env.answer W.matrix ()).support_nonempty
  refine stmsis_lt ((PMF.mem_support_pure_iff _ _).2 rfl) ha (fun _ => 4096)
    (y := ((take 64 heavy, w1At (.of a.1 fun _ => 4096) ⟨take 48 heavy, 0, fun i => i = last⟩ heavy, 0), a.2))
    (c := ((take 48 heavy, sampleInBall heavy), a.2)) (mem_pure.2 rfl) (mem_pure.2 rfl) ?_
  have t1 : high (fun _ => 4096) = 0 := by
    funext i
    have : (4096 : Fq).val = 4096 := by decide
    simp [high_form, modpm, this]
  dsimp only
  rw [w1At_zero (by rw [PK.of, t1, scaleUp_zero, scale_zero]), app_zero, scale_heavy, decide_eq_true rfl, useHint_zero.2]
  decide +kernel

/-- The answer to call number `n`: `light` four times, and `heavy` from then on. -/
def drift (n : ℕ) : Out := if n < 4 then light else heavy
/-- A world whose hash counts its calls. -/
abbrev drifting : World :=
  ⟨Unit, fun _ => Out, ⟨ℕ, .pure 0, fun _ n => .pure (drift n, n + 1)⟩, fun _ => call (), pure (0, 0)⟩
theorem drift_bind {α : Type} (f : Out → Prog Unit (fun _ => Out) α) (n : ℕ) :
    lawWith (R := fun _ => Out) (fun _ n => .pure (drift n, n + 1)) (call () >>= f) n =
      lawWith (R := fun _ => Out) (fun _ n => .pure (drift n, n + 1)) (f (drift n)) (n + 1) := PMF.pure_bind _ _
theorem consistencyIsNeeded : ConsistencyIsNeeded := by
  let B : KeyOnly drifting := fun _ => pure ([], ⟨take 48 light, 0, fun _ => false⟩)
  refine ⟨drifting, B, ?_⟩
  obtain ⟨h1, h2⟩ := sure (W := drifting) (B := B) fun a t s r hr hs => by
    obtain rfl : s = 0 := by
      simp only [Set.mem_iUnion] at hs
      obtain ⟨s₀, h₀, x, hx, rfl⟩ := hs
      rw [mem_pure.1 hx]; exact (PMF.mem_support_pure_iff _ _).1 h₀
    simp only [toMlwe, B, accepts_eq, digest_eq, bind_assoc, pure_bind, drift_bind, mem_pure] at hr
    rw [hr]
    exact ⟨⟨by rw [size_zero]; omega, rfl⟩, by simp [weight]⟩
  rw [h1, h2, zero_add, not_le]
  refine stmsis_lt (a := ((0, 0), 0)) ((PMF.mem_support_pure_iff _ _).2 rfl) (mem_pure.2 rfl) (fun _ => 20000)
    (y := ((take 64 light, w1At (.of (0, 0) fun _ => 20000) ⟨take 48 light, 0, fun _ => false⟩ light, 0), 3))
    (c := ((take 48 light, sampleInBall heavy), 5)) ?_ ?_ ?_
  · simp only [toStmsis, B, recompute_eq, digest_eq, bind_assoc, pure_bind, drift_bind, mem_pure]; rfl
  · simp only [challengeOf_eq, drift_bind, mem_pure]; rfl
  · dsimp only
    rw [w1At_zero (by rw [light_zero]; funext i; simp [scale, ringMul]), app_zero, scale_heavy, useHint_zero.1]
    decide +kernel

theorem twiceFalls : TwiceFalls := by
  let W := World.plain (fun _ => light) fun _ => 0
  let B : Twice W := fun _ => pure (0, [], ⟨take 48 light, 0, fun _ => false⟩, ⟨take 48 light, 1, fun _ => false⟩)
  have hash x : W.hash x = pure light := rfl
  have one : size (centred (1 : Vec 5 Fq)) ≤ 1 := size_le_iff.2 fun _ => size_le_of_int (e := 1) (by simp) le_rfl
  have ne : (0 : Vec 5 Fq) ≠ 1 := fun c => absurd (congrFun c 0) (by decide)
  have zero {s a} (ha : a ∈ (lawWith W.env.answer W.matrix s).support) (v) : a.1.2.app v = 0 := by
    obtain ⟨x, -, rfl⟩ := mem_map.1 ha
    funext i; simp [Mat.app, ringMul]
  refine ⟨W, B, (worlds.2.2 _ _).1, pr_eq_one _ fun s r hr => ?_, pr_eq_one _ fun s r hr => ?_, pr_eq_zero _ fun s r hr => ?_⟩
  · simp only [B, verify_eq, digest_eq, hash, pure_bind, mem_bind, mem_pure] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact ⟨⟨by rw [size_zero]; omega, trivial⟩, ⟨by omega, trivial⟩, fun c => ne (congrArg Sig.z c), trivial⟩
  · simp only [toMsis, B, pure_bind, mem_bind, mem_pure] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    refine ⟨fun c => ne (sub_eq_zero.1 (congrArg Prod.fst c)), add_neg_cancel _, ?_, ?_⟩
    · rw [zero_sub, size_neg]; omega
    · rw [zero ha, neg_zero]; simp [size, centred]
  · simp only [toCollision, B, lastInput_eq, digest_eq, hash, bind_assoc, pure_bind, map_pure, mem_bind, mem_pure] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    refine fun c => c.1 ?_
    exact congrArg (fun w => take 64 light ++ w1Encode w) (funext fun i => by simp only [w1At, zero ha])
end Common.Ladder.Witness
