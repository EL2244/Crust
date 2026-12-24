import Common.LowBits.Proof.Chance
/-! # From one attempt to one signature, and to one probe -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators
variable {α β : Type}

theorem run_bind (p : Closed α) (f : α → Closed β) : run (p >>= f) = (run p).bind fun a => run (f a) := by
  show run (p.bind f) = _
  induction p with
  | ret a => simp [run, fixed, Prog.bind]
  | draw d k ih => simp only [run, fixed, Prog.bind, PMF.bind_bind] at ih ⊢; exact congrArg _ (funext ih)
  | ask x k ih => exact x.elim
theorem run_pure (a : α) : run (pure a : Closed α) = PMF.pure a := rfl

/-- The first answer among at most `n` draws from `P`. -/
def loop (P : PMF (Option α)) : ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | n + 1 => P.bind fun x => x.elim (loop P n) fun a => PMF.pure (some a)
theorem run_firstSome (p : Closed (Option α)) (n : ℕ) : run (firstSome p n) = loop (run p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstSome, run_bind, loop]
    refine congrArg _ (funext fun x => ?_)
    cases x
    · exact ih
    · rfl
theorem loop_support {P : PMF (Option α)} {a : α} : ∀ {n}, some a ∈ (loop P n).support → some a ∈ P.support
  | 0, h => by simp [loop] at h
  | n + 1, h => by
    rw [loop, PMF.mem_support_bind_iff] at h
    obtain ⟨x, hx, h⟩ := h
    cases x with
    | none => exact loop_support h
    | some b => obtain rfl : a = b := by simpa using h
                exact hx
theorem chance_loop (P : PMF (Option α)) (n : ℕ) (G : α → Prop) : chance (loop P (n + 1)) (fun x => ∃ a ∈ x, G a) =
    chance P (fun x => ∃ a ∈ x, G a) + chance P (· = none) * chance (loop P n) fun x => ∃ a ∈ x, G a := by
  set r := chance (loop P n) fun x => ∃ a ∈ x, G a
  have sm (E : Option α → Prop) : Summable fun a => (P a).toReal * chance (PMF.pure a) E :=
    (ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (chance_nonneg _ _)) fun a =>
      mul_le_of_le_one_right ENNReal.toReal_nonneg (chance_le_one _ _)
  conv_rhs => rw [← PMF.bind_pure P]
  rw [loop, chance_bind, chance_bind, chance_bind, ← tsum_mul_right, ← (sm _).tsum_add ((sm _).mul_right r)]
  refine tsum_congr fun x => ?_
  cases x with
  | none => simp [chance_pure, r]
  | some a => simp [chance_pure]
/-- A bound between two kinds of answers passes from one draw to the loop, with the error taken once for each draw. -/
theorem loop_le {P : PMF (Option α)} {G G' : α → Prop} {K e : ℝ} (he : 0 ≤ e)
    (h : chance P (fun x => ∃ a ∈ x, G a) / K - e ≤ chance P fun x => ∃ a ∈ x, G' a) (n : ℕ) :
    chance (loop P n) (fun x => ∃ a ∈ x, G a) / K - n * e ≤ chance (loop P n) fun x => ∃ a ∈ x, G' a := by
  induction n with
  | zero => simp [loop, chance_pure]
  | succ n ih =>
    rw [chance_loop, chance_loop, add_div, mul_div_assoc]
    have r0 := chance_nonneg P (· = none)
    have r1 := chance_le_one P (· = none)
    have := mul_le_mul_of_nonneg_left ih r0
    have ne : 0 ≤ n * e := by positivity
    push_cast
    nlinarith

/-- The value `μ` of the message `m`. -/
def muOf (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (m : Bytes) : Bytes :=
  take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ m))
theorem signLaw_eq (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) :
    signLaw H L a s m = loop (attemptLaw H a.2 s (muOf H a s m)) L := run_firstSome _ L

theorem alwaysFits (sound : Sound) : AlwaysFits := by
  intro H pre L a s N hs rows hr r hmem k
  obtain ⟨n, hn⟩ : ∃ n, rows n = some r := by simpa [List.reduceOption, List.mem_ofFn] using hmem
  have := mem_support_each.1 hr n
  rw [hn, probeLaw, PMF.mem_support_bind_iff] at this
  obtain ⟨m, -, hm⟩ := this
  obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
  obtain ⟨σ, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [signLaw_eq] at hx
  have h := sound H a.2 s _ σ hs (loop_support hx) k
  have cast : scale (rowOf H a.2 s σ).c (fun k => (low (image a.2 s) k : ℝ)) k =
      (scale (rowOf H a.2 s σ).c (low (image a.2 s)) k : ℤ) := by
    simp only [scale, ringMul, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℝ), Int.cast_neg, Int.cast_id]
  rw [cast]
  exact_mod_cast h

/-- One probe cuts a given direction. -/
theorem probe_cut (cut : AttemptCut) (pos : ∀ A, 0 ≤ fine A) (H : Bytes → Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat)
    {s : Pair} (hs : ShortKey s) (i : Fin 6) {δ : Fin 256 → ℝ} (hδ : δ ≠ 0) :
    (1 - failAt H pre L a s) / (19 * 523383) - L * fine a.2 ≤
      chance (probeLaw H pre L a s) fun x => ∃ r ∈ x, Cuts (low (image a.2 s)) i δ r := by
  have good : 1 - failAt H pre L a s = chance (probeLaw H pre L a s) fun x => ∃ r ∈ x, r.c ≠ 0 := by
    rw [failAt, ← chance_not]
    exact chance_congr fun x _ => by simp
  have := chance_bind_affine (p := message pre) (f := fun m => (signLaw H L a s m).map (Option.map (rowOf H a.2 s)))
    (g := fun m => (signLaw H L a s m).map (Option.map (rowOf H a.2 s))) (G := fun x => ∃ r ∈ x, r.c ≠ 0)
    (G' := fun x => ∃ r ∈ x, Cuts (low (image a.2 s)) i δ r) (c := 19 * 523383) (d := 19 * 523383 * (L * fine a.2))
    fun m _ => by
      have := loop_le (pos a.2) (cut H a.2 s (muOf H a s m) i δ hs hδ) L
      rw [← signLaw_eq] at this
      rw [chance_map, chance_map]
      have e1 : chance (signLaw H L a s m) (fun x => ∃ r ∈ x.map (rowOf H a.2 s), r.c ≠ 0) =
          chance (signLaw H L a s m) fun x => ∃ σ ∈ x, sampleInBall (H σ.ct) ≠ 0 :=
        chance_congr fun x _ => by
          cases x with
          | none => simp
          | some σ => simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']; rw [rowOf, Row.of]
      have e2 : chance (signLaw H L a s m) (fun x => ∃ r ∈ x.map (rowOf H a.2 s), Cuts (low (image a.2 s)) i δ r) =
          chance (signLaw H L a s m) fun x => ∃ σ ∈ x, Cuts (low (image a.2 s)) i δ (rowOf H a.2 s σ) :=
        chance_congr fun x _ => by cases x <;> simp
      rw [e1, e2]
      linarith
  rw [good, probeLaw]
  linarith
end Common.LowBits
