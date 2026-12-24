import Stateless.Proof.Listed.Pr
/-! # The late phase

Hybrid `τ` answers each late attempt before `τ` on a uniform vector in place of `A m_J - m'_J` (`lateAns`). A late attempt
shows neither its masks nor its signature, so on the true masks its answer is the distinguisher's (`late_true`), and one
hop at attempt `τ` costs the one term of decision MLWE with `lateTest τ`. -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

/-- A uniform attempt piece is its masks beside an independent uniform dither. -/
theorem mean_attemptPiece (f : AttemptPiece → ℝ≥0∞) :
    mean (unif AttemptPiece) f = mean (unif AttemptPiece) fun p => mean (unif (Vec 6 (Fin 16))) fun u => f (p.1, p.2.1, u) := by
  simp only [AttemptPiece, mean_unif_prod, mean_const]

/-- The view that `settle` shows is the view on the attempt's own `A m_J - m'_J` and dither. -/
theorem settle_view (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (X : Party → NoncePiece) (P : Party → AttemptPiece)
    (p : AttemptPiece) (mu : Bytes) : (settle H A s J X (update P J p) mu).1.1 = viewOn H A s J X P mu (maskImage A p) p.2.2 := by
  have e1 : (fun j => maskImage A (update P J p j)) = update (fun j => maskImage A (P j)) J (maskImage A p) := by
    funext j; by_cases hj : j = J
    · subst hj; simp
    · simp [hj]
  have e2 : (fun j => (update P J p j).2.2) = update (fun j => (P j).2.2) J p.2.2 := by
    funext j; by_cases hj : j = J
    · subst hj; simp
    · simp [hj]
  unfold settle viewOn
  dsimp only
  split_ifs <;> simp only [e1, e2]

section Late
variable (H : Bytes → Out) (J : Party) (a : Rho × Mat) (s : Pair)

/-- The answer of `lateTest τ` on the sample `b`. -/
def lateTestAns (τ : ℕ) (b : Vec 6 Fq) : Answer Empty fun _ => Unit := fun j late X _ P _ mu =>
  if j = τ then do pure (X, ((← onSample H J a.2 s X P mu b, none), none), decide (¬ late))
  else if j < τ ∧ late then do pure (X, ((← onSample H J a.2 s X P mu (← sample (unif (Vec 6 Fq))), none), none), false)
  else trueAttempt H J a.2 s X P mu

theorem lateTest_eq (expandA : Rho → Mat) (N : ℕ) (B : Forger) (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    lateTest H expandA J N B τ a b = (do let s ← sample Stock.key; play H expandA J N B a s (lateTestAns H J a s τ b)) :=
  rfl

theorem law_onSample (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) (b : Vec 6 Fq) :
    law (onSample H J a.2 s X P mu b : Gyre.Online.Closed View) =
      (unif (Vec 6 (Fin 16))).map fun u => viewOn H a.2 s J X P mu b u := by
  unfold onSample
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun u => Gyre.Online.law_pure _)

theorem law_trueAttempt (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) :
    law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res) =
      (unif AttemptPiece).map fun p => (X, settle H a.2 s J X (update P J p) mu, false) := by
  unfold trueAttempt
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun p => Gyre.Online.law_pure _)

/-- What an attempt shows on the sample `b`, as a result of an answer. -/
theorem law_onRes (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) (b : Vec 6 Fq) (stop : Bool) :
    law ((do pure (X, ((← onSample H J a.2 s X P mu b, none), none), stop)) : Gyre.Online.Closed Res) =
      (unif (Vec 6 (Fin 16))).map fun u => (X, ((viewOn H a.2 s J X P mu b u, none), none), stop) := by
  rw [Gyre.Online.law_bind, law_onSample, PMF.bind_map, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun u => Gyre.Online.law_pure _)

/-- **A late attempt on the true masks.** For a test that does not read what a late attempt releases, the true attempt
has the law of the distinguisher's attempt on a sample of the masks. -/
theorem late_true (late : Prop) (hl : late) (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes)
    (ψ : Res → ℝ≥0∞) (hψ : ∀ z z', Alike late z z' → ψ z = ψ z') :
    mean (law (trueAttempt H J a.2 s X P mu : Gyre.Online.Closed Res)) ψ =
      mean (maskKey.map (Common.image a.2)) fun b => mean (unif (Vec 6 (Fin 16))) fun u =>
        ψ (X, ((viewOn H a.2 s J X P mu b u, none), none), false) := by
  rw [law_trueAttempt, mean_map, mean_map, show maskKey = (unif AttemptPiece).map fun p => (maskOf p, -mask'Of p) from rfl,
    mean_map, mean_attemptPiece]
  refine congrArg _ (funext fun p => congrArg _ (funext fun u => ?_))
  refine hψ _ _ ⟨rfl, ?_, rfl, fun h => absurd hl h⟩
  rw [settle_view]
  rfl
end Late

section Hop
variable (H : Bytes → Out) (J : Party) (N : ℕ) (B : Forger)

/-- The answers that draw the sample from `ν` at attempt `τ` and use it there as `lateTest τ` does, and are hybrid `τ`
elsewhere. -/
def lateMid (a : Rho × Mat) (s : Pair) (τ : ℕ) (ν : PMF (Vec 6 Fq)) : Kern := fun j =>
  if j = τ then fun late r P msg mu => ν.bind fun b => Kern.of (lateTestAns H J a s τ b) j late r P msg mu
  else Kern.of (lateAns H J a s τ) j

theorem late_mix (a : Rho × Mat) (s : Pair) (τ : ℕ) (ν : PMF (Vec 6 Fq)) (pk : PK) (t : Vec 6 Fq)
    (last : Bytes × Sig → St → ℝ≥0∞) (p : Run) (st : St) :
    mean ν (fun b => val H J N pk t (Kern.of (lateTestAns H J a s τ b)) last p st) =
      val H J N pk t (lateMid H J a s τ ν) last p st := by
  refine mix H J N pk t ν _ _ τ (fun b j hj => ?_) (fun late r P msg mu => ?_) last p st
  · funext late r P msg mu
    simp only [lateMid, Kern.of, lateTestAns, lateAns, if_neg hj]
  · simp only [lateMid, if_true]

/-- One attempt of the late phase. -/
theorem late_step (a : Rho × Mat) (s : Pair) (τ : ℕ) (late : Prop) (r : NonceRec) (P : Party → AttemptPiece)
    (msg mu : Bytes) (ψ : Res → ℝ≥0∞) (hA : ∀ z z', Alike late z z' → ψ z = ψ z') (h0 : ∀ z, z.2.2 = true → ψ z = 0) :
    mean (Kern.of (lateAns H J a s τ) τ late r P msg mu) ψ + mean (lateMid H J a s τ (unif _) τ late r P msg mu) ψ ≤
      mean (Kern.of (lateAns H J a s (τ + 1)) τ late r P msg mu) ψ +
        mean (lateMid H J a s τ (maskKey.map (Common.image a.2)) τ late r P msg mu) ψ + 0 := by
  rw [add_zero]
  have eT (b : Vec 6 Fq) : Kern.of (lateTestAns H J a s τ b) τ late r P msg mu =
      (unif (Vec 6 (Fin 16))).map fun u => (r.X, ((viewOn H a.2 s J r.X P mu b u, none), none), decide (¬ late)) := by
    simp only [Kern.of, lateTestAns, if_true]
    exact law_onRes H J a s r.X P mu b _
  simp only [lateMid, if_true, mean_bind, eT, mean_map]
  by_cases hl : late
  · have e1 : Kern.of (lateAns H J a s τ) τ late r P msg mu =
        LowerBounds.Exact.law (trueAttempt H J a.2 s r.X P mu : Gyre.Online.Closed Res) := by
      simp only [Kern.of, lateAns, lt_irrefl, false_and, if_false]
    have e3 : Kern.of (lateAns H J a s (τ + 1)) τ late r P msg mu =
        (unif (Vec 6 Fq)).bind fun b => (unif (Vec 6 (Fin 16))).map fun u =>
          (r.X, ((viewOn H a.2 s J r.X P mu b u, none), none), false) := by
      simp only [Kern.of, lateAns, Nat.lt_succ_self, true_and, hl, if_true]
      rw [Gyre.Online.law_bind, Gyre.Online.law_sample]
      exact congrArg _ (funext fun b => law_onRes H J a s r.X P mu b false)
    have hd : decide (¬ late) = false := by simp [hl]
    rw [e1, e3, late_true H J a s late hl r.X P mu ψ hA, mean_bind]
    simp only [mean_map, hd, mean_map]
    rw [add_comm]
  · have e1 : Kern.of (lateAns H J a s τ) τ late r P msg mu =
        LowerBounds.Exact.law (trueAttempt H J a.2 s r.X P mu : Gyre.Online.Closed Res) := by
      simp only [Kern.of, lateAns, lt_irrefl, false_and, if_false]
    have e3 : Kern.of (lateAns H J a s (τ + 1)) τ late r P msg mu =
        LowerBounds.Exact.law (trueAttempt H J a.2 s r.X P mu : Gyre.Online.Closed Res) := by
      simp only [Kern.of, lateAns, hl, and_false, if_false]
    have hd : decide (¬ late) = true := by simp [hl]
    have hz (x : View) : ψ (r.X, ((x, none), none), true) = 0 := h0 _ rfl
    rw [e1, e3]
    simp only [hd, hz, mean_const]
    exact le_rfl

/-- One hop of the late phase, under one seed and key. -/
theorem late_hop (a : Rho × Mat) (s : Pair) (τ : ℕ) :
    chance H J N B (fun a s => lateAns H J a s τ) a s +
        mean (unif (Vec 6 Fq)) (fun b => chance H J N B (fun a s => lateTestAns H J a s τ b) a s) ≤
      chance H J N B (fun a s => lateAns H J a s (τ + 1)) a s +
        mean maskKey (fun e => chance H J N B (fun a s => lateTestAns H J a s τ (Common.image a.2 e)) a s) := by
  have em : mean maskKey (fun e => chance H J N B (fun a s => lateTestAns H J a s τ (Common.image a.2 e)) a s) =
      mean (maskKey.map (Common.image a.2)) (fun b => chance H J N B (fun a s => lateTestAns H J a s τ b) a s) :=
    by simp only [chance, mean_map]
  rw [em]
  simp only [chance]
  rw [late_mix, late_mix]
  have h := hop H J N (PK.of a (Common.image a.2 s)) (Common.image a.2 s) (τ := τ) (δ := 0)
    (F1 := Kern.of (lateAns H J a s τ)) (F2 := lateMid H J a s τ (unif _))
    (F3 := Kern.of (lateAns H J a s (τ + 1))) (F4 := lateMid H J a s τ (maskKey.map (Common.image a.2)))
    (last := wins H (PK.of a (Common.image a.2 s)))
    (wins_le_one H (PK.of a (Common.image a.2 s))) (fun o st hs => wins_stopped H (PK.of a (Common.image a.2 s)) o st hs)
    (fun j hj => ⟨?_, ?_, ?_⟩)
    (fun late r P msg ψ _ hA h0 => late_step H J a s τ late r P msg _ ψ hA h0) (B (a, Common.image a.2 s)) (State.empty, [])
  · rwa [add_zero] at h
  · simp only [lateMid, if_neg hj]
  · funext late r P msg mu
    have : j < τ + 1 ↔ j < τ := by omega
    simp only [Kern.of, lateAns, this]
  · simp only [lateMid, if_neg hj]
end Hop

section Chain
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger)

theorem lateTest_mlwe (τ : ℕ) : (World.plain H expandA).mlwe maskKey (lateTest H expandA J N B τ) =
    (Gyre.Online.overKeys expandA fun a s =>
      mean maskKey fun e => chance H J N B (fun a s => lateTestAns H J a s τ (Common.image a.2 e)) a s).toReal -
    (Gyre.Online.overKeys expandA fun a s =>
      mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => lateTestAns H J a s τ b) a s).toReal :=
  mlwe_sampled H expandA J N B maskKey (fun a s b => lateTestAns H J a s τ b) _
    (fun a b => lateTest_eq H J expandA N B τ a b)

theorem late_chain (n : ℕ) :
    (Gyre.Online.overKeys expandA (chance H J N B fun a s => lateAns H J a s 0)).toReal ≤
      (Gyre.Online.overKeys expandA (chance H J N B fun a s => lateAns H J a s n)).toReal +
        ∑ τ ∈ range n, (World.plain H expandA).mlwe maskKey (lateTest H expandA J N B τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hop : Gyre.Online.overKeys expandA (chance H J N B fun a s => lateAns H J a s n) +
        (Gyre.Online.overKeys expandA fun a s =>
          mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => lateTestAns H J a s n b) a s) ≤
        Gyre.Online.overKeys expandA (chance H J N B fun a s => lateAns H J a s (n + 1)) +
        (Gyre.Online.overKeys expandA fun a s =>
          mean maskKey fun e => chance H J N B (fun a s => lateTestAns H J a s n (Common.image a.2 e)) a s) := by
      simp only [Gyre.Online.overKeys, ← mean_add]
      exact mean_mono _ fun rho _ => mean_mono _ fun s _ => late_hop H J N B (rho, expandA rho) s n
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ : ℕ) : Gyre.Online.overKeys expandA (chance H J N B fun a s => lateAns H J a s τ) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => chance_le_one H J N B _ _ _)
    have a2 : (Gyre.Online.overKeys expandA fun a s =>
        mean maskKey fun e => chance H J N B (fun a s => lateTestAns H J a s n (Common.image a.2 e)) a s) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => chance_le_one H J N B _ _ _)
    have a3 : (Gyre.Online.overKeys expandA fun a s =>
        mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => lateTestAns H J a s n b) a s) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => chance_le_one H J N B _ _ _)
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a1 _, a2⟩) hop
    rw [ENNReal.toReal_add (a1 _) a3, ENNReal.toReal_add (a1 _) a2] at h
    rw [sum_range_succ, lateTest_mlwe]
    linarith
end Chain

/-- **The late phase.** -/
theorem latePhase : LatePhase := by
  intro H expandA J N B
  dsimp only
  rw [pr_game, lateGame, pr_gameWith]
  exact late_chain H expandA J N B N
end Stateless.Listed
