import Common.Ladder.Proof.Embed
import Common.Ladder.Proof.ManyKeys
import Common.Tools.Ring
/-! # Witnesses and controls for key recovery, the embedded matrix, hints and many keys -/
noncomputable section
namespace Common.Ladder.Witness
open Classical Finset Function Seeded
open scoped ENNReal

/-- Under the zero key a finder recovers the key for sure, so the game can be won. -/
def ZeroKeyFound : Prop := ∀ W : World, onReal W (pure 0) (finds 0 fun _ _ => pure 0) = 1
theorem zeroKeyFound : ZeroKeyFound := fun W => by
  have h : ∀ s, win W.env.answer (W.matrix >>= fun a => sample (pure 0) >>= fun x =>
      finds 0 (fun _ _ => pure 0) a (image a.2 x)) s = 1 := fun s => by
    rw [win_bind]
    refine (mean_congr (lawWith W.env.answer W.matrix s) fun r _ => ?_).trans (mean_const _ 1)
    refine (win_sample_bind _ _ _ _).trans ((mean_pure' (0 : Pair) _).trans ((win_pure _ _ _).trans (if_pos ?_)))
    exact ⟨size_zero.le, size_zero.le, rfl⟩
  refine (pr_eq _ _).trans ?_
  simp only [h]
  exact (congrArg ENNReal.toReal (mean_const W.env.start 1)).trans ENNReal.toReal_one

/-- The test that ExpandA gives `A` at `ρ`. -/
def expands (a : Rho × Mat) : (World.romWith (withExpand (Z := Empty) (V := fun _ => Unit) fun _ => pure ())).Prog Prop :=
  (fun A : Mat => A = a.2) <$> call (R := Two (fun _ => Out) (Two (fun _ => Mat) fun _ => Unit)) (.inr (.inl a.1))
/-- The test always passes when `A` is read from the oracle, and can fail when `A` is drawn apart and not written. -/
def EmbedIsNeeded : Prop := let ν : Empty → PMF Unit := fun _ => pure ()
  False ∉ ((oracles ν).world.env.law ((oracles ν).world.matrix >>= expands)).support ∧
  False ∈ ((World.romWith (withExpand ν)).env.law ((World.romWith (withExpand ν)).matrix >>= expands)).support
theorem embedIsNeeded : EmbedIsNeeded := by
  unfold EmbedIsNeeded
  intro ν
  constructor
  · rw [embedMatrix]
    refine fun h => ?_
    replace h := (congrArg PMF.support ((law_random _ _).trans
      (lazy_draw _ (unif (Rho × Mat)) (fun a => embed ν a (expands a)) _))) ▸ h
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    have e : embed ν a (expands a) = .ret (a.2 = a.2) := by
      exact congrArg (Prog.bind · _) (if_pos rfl)
    rw [e] at ha
    exact ((PMF.mem_support_pure_iff _ _).1 ha).symm ▸ rfl
  · refine (congrArg PMF.support ((law_random _ _).trans (lazy_draw _ (unif (Rho × Mat)) expands _))).symm ▸ ?_
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(fun _ => 0, fun _ _ _ => 0), PMF.mem_support_uniformOfFintype _, ?_⟩
    show False ∈ (PMF.bind (unif Mat) fun A : Mat => PMF.pure (A = fun _ _ _ => 0)).support
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨fun _ _ _ => (1 : Fq), PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_pure_iff _ _).2 (eq_false fun h => ?_).symm
    have : (1 : Fq) = 0 := congrFun (congrFun (congrFun h 0) 0) 0
    exact absurd this (by decide)


/-- A scheme whose key is a bit, and under which everything verifies if the bit is set. -/
def weak : SigScheme Empty fun _ => Unit :=
  ⟨Bool, Unit, Unit, (·, ()) <$> sample (unif Bool), fun _ _ => pure none, fun pk _ _ => pure (pk = true)⟩
/-- With two keys a forger wins with probability 3/4, while no forger passes 1/2 with one key. So one term does not bound
the game with many keys. -/
def ManyKeysLose : Prop := (∀ B, weak.nma .closed B ≤ 1 / 2) ∧
  nmaMany weak .closed (G := 2) (fun pk => pure (bif pk 0 then 0 else 1, [], ())) = 3 / 4
theorem manyKeysLose : ManyKeysLose := by
  have half : ∀ b : Bool, unif Bool b = 2⁻¹ := fun b => by simp
  constructor
  · intro B
    rw [SigScheme.nma, pr_eq]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (mean_le Env.closed.start fun s _ => ?_)
    refine (win_sample_bind _ (unif Bool) (fun b => B b >>= fun _ => pure (b = true)) s).trans_le ?_
    rw [tsum_fintype, Fintype.sum_bool, half, half, win_bind _ (B false)]
    simp only [win_pure, Bool.false_eq_true, if_false, mul_zero, tsum_zero, add_zero]
    refine (mul_le_mul_right (win_le_one _ _ _) _).trans_eq ?_
    rw [mul_one, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · rw [nmaMany, pr_eq]
    have e : ∀ s, win Env.closed.answer (sample (unif Bool) >>= fun a => sample (unif Bool) >>= fun b =>
        pure ((bif a then a else b) = true)) s = 2⁻¹ * (2⁻¹ + 2⁻¹) + 2⁻¹ * 2⁻¹ := fun s => by
      simp only [win_sample_bind, tsum_fintype, Fintype.sum_bool, win_pure, half]
      simp
    refine (congrArg ENNReal.toReal ((mean_congr Env.closed.start fun s _ => Eq.trans ?_ (e s)).trans (mean_const _ _))).trans ?_
    · refine congrArg (win _ · s) (congrArg (Prog.draw (unif Bool)) (funext fun a => congrArg (Prog.draw (unif Bool))
        (funext fun b => ?_)))
      cases a <;> rfl
    · rw [ENNReal.inv_two_add_inv_two, ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (by simp))]
      simp; norm_num
end Common.Ladder.Witness
