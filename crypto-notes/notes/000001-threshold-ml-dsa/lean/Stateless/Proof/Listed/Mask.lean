import Stateless.Proof.Listed.Late
import Stateless.Proof.Listed.StrongStep
/-! # The mask phase

Hybrid `τ` simulates each attempt before `τ` that is not late, with the key's own stock signer, and answers the later ones by
the generic core's true attempt (`maskAns`). Late attempts are ideal throughout. One hop at attempt `τ` is the strong step of
the generic core (`Wrapped.Prep.strongStep`): the rest of the run reads an attempt's signature only where it releases its
masks, which is where the signature is given. It costs one term of decision MLWE with `maskTest` and the statistical term
of the simulation. -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf)
open scoped BigOperators ENNReal

section Mask
variable (H : Bytes → Out) (J : Party) (L : ℕ) (a : Rho × Mat) (s : Pair)

/-- The answer of `maskTest τ` on the sample `b`. -/
def maskTestAns (τ : ℕ) (b : Vec 6 Fq) : Answer Empty fun _ => Unit := fun j late X _ P msg mu =>
  if late then idealLate X
  else if j < τ then do
    pure (X, ← prep.simulated H L a.2 (Common.image a.2 s) (J, X) (gOf X) P (Stock.sign (fixedHash H) 55 L a s msg) mu, false)
  else if j = τ then do
    let r ← prep.probe H a.2 s (J, X) (gOf X) P mu b
    pure (X, (r.1, none), false)
  else do pure (X, ← sample (prep.real H a.2 s (J, X) (gOf X) P mu), false)

theorem maskTest_eq (expandA : Rho → Mat) (N : ℕ) (B : Forger) (τ : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    maskTest H expandA J N B L τ a b = (do let s ← sample Stock.key; play H expandA J N B a s (maskTestAns H J L a s τ b)) :=
  rfl

/-- The answers that draw the sample from `ν` at attempt `τ` and use it there as `maskTest τ` does, and are hybrid `τ`
elsewhere. -/
def maskMid (τ : ℕ) (ν : PMF (Vec 6 Fq)) : Kern := fun j =>
  if j = τ then fun late r P msg mu => ν.bind fun b => Kern.of (maskTestAns H J L a s τ b) j late r P msg mu
  else Kern.of (maskAns H J L a s τ) j

theorem mask_mix (N : ℕ) (τ : ℕ) (ν : PMF (Vec 6 Fq)) (pk : PK) (t : Vec 6 Fq) (last : Bytes × Sig → St → ℝ≥0∞)
    (p : Run) (st : St) :
    mean ν (fun b => val H J N pk t (Kern.of (maskTestAns H J L a s τ b)) last p st) =
      val H J N pk t (maskMid H J L a s τ ν) last p st := by
  refine mix H J N pk t ν _ _ τ (fun b j hj => ?_) (fun late r P msg mu => ?_) last p st
  · funext late r P msg mu
    simp only [maskMid, Kern.of, maskTestAns, maskAns, if_neg hj]
  · simp only [maskMid, if_true]

/-- One attempt of the mask phase. -/
theorem mask_step (hc : MeetsCore) (hs : Gyre.Online.Short s) (hL : 6 ≤ L) (τ : ℕ) (late : Prop) (r : NonceRec)
    (P : Party → AttemptPiece) (msg : Bytes) (ψ : Res → ℝ≥0∞) (h1 : ∀ z, ψ z ≤ 1) (hA : ∀ z z', Alike late z z' → ψ z = ψ z') :
    mean (Kern.of (maskAns H J L a s τ) τ late r P msg (muOf H (PK.of a (Common.image a.2 s)) msg)) ψ +
        mean (maskMid H J L a s τ (unif _) τ late r P msg (muOf H (PK.of a (Common.image a.2 s)) msg)) ψ ≤
      mean (Kern.of (maskAns H J L a s (τ + 1)) τ late r P msg (muOf H (PK.of a (Common.image a.2 s)) msg)) ψ +
        mean (maskMid H J L a s τ (maskKey.map (Common.image a.2)) τ late r P msg
          (muOf H (PK.of a (Common.image a.2 s)) msg)) ψ + .ofReal (Gyre.Online.stepLoss a.2) := by
  set mu := muOf H (PK.of a (Common.image a.2 s)) msg
  simp only [maskMid, if_true]
  by_cases hl : late
  · have e (τ' : ℕ) : Kern.of (maskAns H J L a s τ') τ late r P msg mu = law (idealLate r.X : Gyre.Online.Closed Res) := by
      simp only [Kern.of, maskAns, hl, if_true]
    have eT (b : Vec 6 Fq) : Kern.of (maskTestAns H J L a s τ b) τ late r P msg mu =
        law (idealLate r.X : Gyre.Online.Closed Res) := by
      simp only [Kern.of, maskTestAns, hl, if_true]
    simp only [e, eT, PMF.bind_const]
    exact le_self_add
  · have e1 : Kern.of (maskAns H J L a s τ) τ late r P msg mu =
        (prep.real H a.2 s (J, r.X) (gOf r.X) P mu).map fun o => (r.X, o, false) := by
      simp only [Kern.of, maskAns, hl, if_false, lt_irrefl]
      rw [Gyre.Online.law_bind, Gyre.Online.law_sample, ← PMF.bind_pure_comp]
      exact congrArg _ (funext fun o => Gyre.Online.law_pure _)
    have e3 : Kern.of (maskAns H J L a s (τ + 1)) τ late r P msg mu =
        (law (prep.simulated H L a.2 (Common.image a.2 s) (J, r.X) (gOf r.X) P (Stock.sign (fixedHash H) 55 L a s msg) mu :
          Gyre.Online.Closed _)).map fun o => (r.X, o, false) := by
      simp only [Kern.of, maskAns, hl, if_false, Nat.lt_succ_self, if_true]
      rw [Gyre.Online.law_bind, ← PMF.bind_pure_comp]
      exact congrArg _ (funext fun o => Gyre.Online.law_pure _)
    have eT (b : Vec 6 Fq) : Kern.of (maskTestAns H J L a s τ b) τ late r P msg mu =
        (law (prep.probe H a.2 s (J, r.X) (gOf r.X) P mu b : Gyre.Online.Closed _)).map
          fun rr => (r.X, (rr.1, none), false) := by
      simp only [Kern.of, maskTestAns, hl, if_false, lt_irrefl, if_true]
      rw [Gyre.Online.law_bind, ← PMF.bind_pure_comp]
      exact congrArg _ (funext fun o => Gyre.Online.law_pure _)
    rw [e1, e3, mean_bind (unif (Vec 6 Fq)), mean_bind (maskKey.map (Common.image a.2)), mean_map, mean_map, mean_map]
    simp only [eT, mean_map]
    have := Wrapped.Prep.strongStep prep hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 H L a s (J, r.X) (gOf r.X) P msg
      (fun o => ψ (r.X, o, false)) hs hL (fun z => h1 _)
      (fun v σ => hA _ _ ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun h => absurd rfl h⟩⟩)
    exact this
end Mask

section MaskHop
variable (H : Bytes → Out) (J : Party) (N L : ℕ) (B : Forger)

/-- One hop of the mask phase, under one seed and a key of the stock distribution's size. -/
theorem mask_hop (hc : MeetsCore) (hL : 6 ≤ L) (a : Rho × Mat) (s : Pair) (hs : Gyre.Online.Short s) (τ : ℕ) :
    chance H J N B (fun a s => maskAns H J L a s τ) a s +
        mean (unif (Vec 6 Fq)) (fun b => chance H J N B (fun a s => maskTestAns H J L a s τ b) a s) ≤
      chance H J N B (fun a s => maskAns H J L a s (τ + 1)) a s +
        mean maskKey (fun e => chance H J N B (fun a s => maskTestAns H J L a s τ (Common.image a.2 e)) a s) +
        .ofReal (Gyre.Online.stepLoss a.2) := by
  have em : mean maskKey (fun e => chance H J N B (fun a s => maskTestAns H J L a s τ (Common.image a.2 e)) a s) =
      mean (maskKey.map (Common.image a.2)) (fun b => chance H J N B (fun a s => maskTestAns H J L a s τ b) a s) := by
    simp only [chance, mean_map]
  rw [em]
  simp only [chance]
  rw [mask_mix, mask_mix]
  refine hop H J N (PK.of a (Common.image a.2 s)) (Common.image a.2 s) (τ := τ)
    (F1 := Kern.of (maskAns H J L a s τ)) (F2 := maskMid H J L a s τ (unif _))
    (F3 := Kern.of (maskAns H J L a s (τ + 1))) (F4 := maskMid H J L a s τ (maskKey.map (Common.image a.2)))
    (last := wins H (PK.of a (Common.image a.2 s)))
    (wins_le_one H (PK.of a (Common.image a.2 s))) (fun o st hs => wins_stopped H (PK.of a (Common.image a.2 s)) o st hs)
    (fun j hj => ⟨?_, ?_, ?_⟩) (fun late r P msg ψ h1 hA _ => mask_step H J L a s hc hs hL τ late r P msg ψ h1 hA)
    (B (a, Common.image a.2 s)) (State.empty, [])
  · simp only [maskMid, if_neg hj]
  · funext late r P msg mu
    have : j < τ + 1 ↔ j < τ := by omega
    simp only [Kern.of, maskAns, this]
  · simp only [maskMid, if_neg hj]
end MaskHop

section MaskChain
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger)

theorem maskTest_mlwe (τ : ℕ) : (World.plain H expandA).mlwe maskKey (maskTest H expandA J N B L τ) =
    (Gyre.Online.overKeys expandA fun a s =>
      mean maskKey fun e => chance H J N B (fun a s => maskTestAns H J L a s τ (Common.image a.2 e)) a s).toReal -
    (Gyre.Online.overKeys expandA fun a s =>
      mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => maskTestAns H J L a s τ b) a s).toReal :=
  mlwe_sampled H expandA J N B maskKey (fun a s b => maskTestAns H J L a s τ b) _
    (fun a b => maskTest_eq H J L expandA N B τ a b)

theorem mask_chain (hc : MeetsCore) (hL : 6 ≤ L) (n : ℕ) :
    (Gyre.Online.overKeys expandA (chance H J N B fun a s => maskAns H J L a s 0)).toReal ≤
      (Gyre.Online.overKeys expandA (chance H J N B fun a s => maskAns H J L a s n)).toReal +
        ∑ τ ∈ range n, (World.plain H expandA).mlwe maskKey (maskTest H expandA J N B L τ) +
        n * (Gyre.Online.meanLoss expandA false L).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hop : Gyre.Online.overKeys expandA (chance H J N B fun a s => maskAns H J L a s n) +
        (Gyre.Online.overKeys expandA fun a s =>
          mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => maskTestAns H J L a s n b) a s) ≤
        Gyre.Online.overKeys expandA (chance H J N B fun a s => maskAns H J L a s (n + 1)) +
        (Gyre.Online.overKeys expandA fun a s =>
          mean maskKey fun e => chance H J N B (fun a s => maskTestAns H J L a s n (Common.image a.2 e)) a s) +
        Gyre.Online.meanLoss expandA false L := by
      unfold Gyre.Online.overKeys Gyre.Online.meanLoss
      simp only [← mean_add]
      refine mean_mono _ fun rho _ => ?_
      simp only [Bool.false_eq_true, if_false, zero_mul, add_zero]
      rw [← mean_add_const]
      exact mean_mono _ fun s hk => mask_hop H J N L B hc hL (rho, expandA rho) s (Stock.key_short hk) n
    have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have a1 (τ : ℕ) : Gyre.Online.overKeys expandA (chance H J N B fun a s => maskAns H J L a s τ) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => chance_le_one H J N B _ _ _)
    have a2 : (Gyre.Online.overKeys expandA fun a s =>
        mean maskKey fun e => chance H J N B (fun a s => maskTestAns H J L a s n (Common.image a.2 e)) a s) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => chance_le_one H J N B _ _ _)
    have a3 : (Gyre.Online.overKeys expandA fun a s =>
        mean (unif (Vec 6 Fq)) fun b => chance H J N B (fun a s => maskTestAns H J L a s n b) a s) ≠ ⊤ :=
      fin (Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => chance_le_one H J N B _ _ _)
    have a4 := (Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).1
    have h := ENNReal.toReal_mono (by simp [a1, a2, a4]) hop
    rw [ENNReal.toReal_add (a1 _) a3, ENNReal.toReal_add (by simp [a1, a2]) a4, ENNReal.toReal_add (a1 _) a2] at h
    rw [sum_range_succ, maskTest_mlwe]
    push_cast
    linarith
end MaskChain

/-- **The mask phase.** -/
theorem maskPhase_of (hc : MeetsCore) : MaskPhase := by
  intro H expandA J N L B hL
  dsimp only
  have main := mask_chain H expandA J N L B hc hL N
  rw [maskGame, maskGame, pr_gameWith, pr_gameWith]
  rw [(Gyre.Online.meanLoss_eq expandA false L Common.Regularity.Main.meanFine.1).2] at main
  simp only [Bool.false_eq_true, if_false, add_zero] at main
  rw [div_eq_mul_one_div (N : ℝ) (2 ^ 299)]
  generalize (1 : ℝ) / 2 ^ 299 = w at *
  rw [mul_add] at main
  linarith
end Stateless.Listed
