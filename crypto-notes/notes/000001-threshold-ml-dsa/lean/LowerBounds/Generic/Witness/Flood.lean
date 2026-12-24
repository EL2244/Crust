import Common.Tools.Law
import LowerBounds.Generic.Witness.Full
/-! # Control: answers with no flooding show the noise

One honest party, one output bit that is always 0, and an evaluation whose noise is 1. With no flooding the true answer is 1 and
the simulated answer is 0. A forger that reads the answer wins surely, and all terms but the one for flooding are zero. -/
noncomputable section
namespace LowerBounds.Generic.Flood
open Classical Finset Common LowerBounds.Exact Full

/-- One party, threshold 1, one output bit and no flooding. -/
def p2 : Params mark Unit := ⟨1, 1, 1, 0, fun _ _ => false, fun _ _ => (), ((), ())⟩
def e2 : FHE (mark.Γ.SK × Unit) mark.Γ.PK p2.m where
  n := 1
  P := 2
  Pub := Unit
  Ct := Unit
  keygen := PMF.pure ((), fun _ => 1)
  enc := fun _ _ => PMF.pure ()
  eval := fun _ _ _ _ _ _ => 1
def j0 : Fin p2.N := (0 : Fin 1)
def b0 : Fin p2.m := (0 : Fin 1)
/-- The forger holds no party. It asks for one message, and its signature on another is the bit that the answer is 1. -/
def reader : Forger p2 e2 :=
  ⟨∅, fun _ => call (R := fun _ => Fin p2.m → ZMod e2.P) (j0, ([0] : Bytes)) >>= fun p => pure ([], decide (p b0 = 1))⟩

theorem dot_one : e2.dot (fun _ => 1) (fun _ => 1) = 1 := (Fin.sum_univ_one _).trans (mul_one _)
theorem real (mu) : law (partialSig p2 e2 () () () (fun _ => 1) mu) = PMF.pure fun _ => 1 := by
  simp only [partialSig, law_bind, law_sample, law_pure]
  refine (congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure (funext fun ν => ?_))).trans (PMF.bind_const _ _)
  have : e ν = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [this]
  exact (congrArg₂ (· + ·) dot_one (by simp [p2])).trans (add_zero _)
theorem fake (sh mu) : simPartial p2 e2 ∅ sh () () () mu (fun _ => false) j0 =
    sample (unif (Fin p2.m → Fin (2 * p2.Bsm + 1))) >>= fun _ => pure fun _ => 0 := by
  refine congrArg (_ >>= ·) (funext fun e => congrArg pure (funext fun ν => ?_))
  have : e ν = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [this, sum_empty]; simp [p2]

theorem wins : law (game p2 e2 reader) = PMF.pure True := by
  have hd : ∀ k, deal p2 e2.n e2.P k = PMF.pure fun _ => k := fun k => by
    show (unif (Fin 0 → Fin e2.n → ZMod e2.P)).bind (fun c => PMF.pure fun (i : Fin 1) (l : Fin e2.n) =>
      k l + ∑ j : Fin 0, c j l * ((i.val + 1 : ℕ) : ZMod e2.P) ^ (j.val + 1)) = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, PMF.bind_const]
    rfl
  have : game p2 e2 reader = (sample (unif Unit) >>= fun key => sample e2.keygen >>= fun kp =>
      sample (e2.enc kp.1 ((), key)) >>= fun ct => sample (deal p2 e2.n e2.P kp.2) >>= fun sh =>
        partialSig p2 e2 () kp.1 ct (sh j0) [0] >>= fun p => pure (decide (p b0 = 1) = true ∧ ([] : Bytes) ∉ [([0] : Bytes)])) := by
    simp only [game, reader, Common.serve_seq, Common.serve_call, answer, if_neg (notMem_empty _), serve_pure, prog_pure_bind,
      prog_bind_map, prog_bind_assoc]
    rfl
  have hk : e2.keygen = PMF.pure ((), fun _ => 1) := rfl
  rw [this]
  simp only [law_bind, law_sample, law_pure, PMF.pure_bind, hd]
  refine (congrArg (PMF.bind _) (funext fun key => ?_)).trans (PMF.bind_const _ _)
  erw [hk, PMF.pure_bind, PMF.pure_bind, real, PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨decide_eq_true rfl, by simp⟩)

/-- The simulated run, which ends on the bit 0. -/
theorem simulated (ct sh) : simulationWith p2 e2 reader () () ct sh = (call ([0] : Bytes) >>= fun _ =>
    sample (unif (Fin p2.m → Fin (2 * p2.Bsm + 1))) >>= fun _ => pure (([], false), [[0]]) : Signing mark _) := by
  simp only [simulationWith, reader, Common.serve_seq, Common.serve_call, simAnswer, if_neg (notMem_empty _), serve_pure,
    prog_pure_bind, prog_bind_assoc]
  refine congrArg (_ >>= ·) (funext fun sg => ?_)
  erw [fake]
  rfl

theorem run_eq (pk) : simulation p2 e2 reader pk = (sample e2.keygen >>= fun kp => sample (e2.enc kp.1 p2.blank) >>= fun _ =>
    sample (unif (Fin p2.N → Fin e2.n → ZMod e2.P)) >>= fun _ => call ([0] : Bytes) >>= fun _ =>
      sample (unif (Fin p2.m → Fin (2 * p2.Bsm + 1))) >>= fun _ => pure (([], false), [[0]]) : Signing mark _) :=
  congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun ct => congrArg (_ >>= ·) (funext fun sh => simulated ct sh)))
theorem never {p : Game Prop} (h : Leaves (¬ ·) p) : Env.closed.Pr p = 0 := by
  have : Env.closed.law p True = 0 := (PMF.apply_eq_zero_iff _ _).2 fun hs => by
    obtain ⟨s, -, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
    exact lawWith_leaves h s r hr (e ▸ trivial)
  rw [Env.Pr, this]; rfl

/-- **Control.** The premises hold at `B' = 1`, and the bound without its term for flooding is false. -/
theorem flooding_needed : mark.Hedged ∧ Premises p2 e2 1 1 reader ∧ law (game p2 e2 reader) = PMF.pure True ∧
    mark.Γ.euf .closed (toSigner p2 e2 reader) + (e2.cpa (toCpaA p2 e2) (toCpaD p2 e2 reader) +
      prf Env.closed (fun k x => pure (p2.prf k x)) (toPrf p2 e2 reader)) ≤ 0 := by
  refine ⟨fun _ _ _ => (law_pure _).trans (PMF.map_const _ _).symm, ⟨fun _ dk h _ _ _ _ _ _ _ => ⟨1, by decide, ?_⟩,
    Nat.prime_two, by decide, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, wins, ?_⟩
  · cases (PMF.mem_support_pure_iff _ _).1 h
    exact dot_one.trans (by simp [p2, circuit])
  have h1 : e2.cpa (toCpaA p2 e2) (toCpaD p2 e2 reader) = 0 := by
    have : e2.cpaGame (toCpaA p2 e2) (toCpaD p2 e2 reader) true = e2.cpaGame (toCpaA p2 e2) (toCpaD p2 e2 reader) false := rfl
    simp [FHE.cpa, this]
  have h2 : prf Env.closed (fun k x => pure (p2.prf k x)) (toPrf p2 e2 reader) ≤ 0 := by
    refine sub_nonpos.2 ((never ?_).trans_le ENNReal.toReal_nonneg)
    simp only [toPrf, run_eq]
    exact fun _ _ _ _ _ h => nomatch h.1
  have h3 : mark.Γ.euf .closed (toSigner p2 e2 reader) = 0 := by
    refine never ?_
    simp only [toSigner, run_eq]
    exact fun _ _ _ _ h => nomatch h.1
  linarith

end LowerBounds.Generic.Flood
