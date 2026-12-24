import GyreHelped.Engine.Proof.OneKey
import GyreHelped.Engine.Proof.KeyTrue
import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Proof.Carry.Carry
import Common.Tools.Law
/-! # Correctness of the batch

In a reached state with no luck, every passed batch is true (`allTrue_of`): a signing batch by `SignFacts.batchTrue`, whose facts
come from `Basic` and from one key per run (`OneKey`), and batch 1 of key generation by `Basic.keyTrue`. Every final state of the
game is reached, so a false batch at the end of the game means luck, and `Correct` follows from the bound on luck. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common

variable {p : Setup} {L : Layer.LockField}

/-- **Every passed batch is true, in a reached state with no luck.** -/
theorem allTrue_of (hp : p.Ok) (hK : Check.Natural) (hC : Circuit.Natural) (hN : Key.Natural) (hS : Check.Sound)
    {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (hr : Reached H expandA sl ω s) (hl : ¬ Lucky expandA sl ω s) : AllTrue expandA ω s := by
  have hb := hr.basic
  refine ⟨fun x hx j ns hpa hj hn hpass => ?_, Basic.keyTrue hp hK hN hS hb hl⟩
  have hf := hb.signFacts hx hpa hn fun b o _ ho => by
    have e1 := OneKey.helperKey_eq_keyOf hp hb ho
    rw [OneKey.member_pk hp hb (hb.member_self hx hpa hn), ← e1]
  exact hf.batchTrue hp hK hC hS hj hpass hl

/-- Every final state of the game is reached. -/
theorem play_reached (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (𝒜 : Adversary p L) :
    ∀ z ∈ (Env.closed.law (play (Q := Empty) (R := fun _ => Unit) H expandA sl 𝒜)).support,
      Reached H expandA sl z.2.2 z.2.1 := by
  have e : Env.closed.law (play (Q := Empty) (R := fun _ => Unit) H expandA sl 𝒜) =
      (unif (Table p L)).bind fun ω => (Env.closed.law (real H expandA sl 𝒜 ω)).map fun ys => (ys.1, ys.2, ω) := by
    unfold play
    rw [Env.law_sample_seq]
    refine congrArg _ (funext fun ω => ?_)
    exact Env.law_map (E := Env.closed) (fun ys => (ys.1, ys.2, ω)) (real H expandA sl 𝒜 ω)
  intro z hz
  rw [e, PMF.mem_support_bind_iff] at hz
  obtain ⟨ω, -, hz⟩ := hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨ys, hys, rfl⟩ := hz
  exact real_reached H expandA sl 𝒜 ω ys hys

/-- **Correctness of the batch**, from the claims of the check, the circuit and key generation, and the bound on luck. -/
theorem correct_of (hK : Check.Natural) (hC : Circuit.Natural) (hN : Key.Natural) (hS : Check.Sound) (hL : LuckBound) :
    Correct := by
  intro p L sl H expandA 𝒜 Qc QG Qb Rk hp hℓ hB
  have e1 : (do let (_, s, ω) ← play H expandA sl 𝒜; pure (¬ AllTrue expandA ω s) : (Layer.W H expandA).Prog Prop) =
      (fun z => ¬ AllTrue expandA z.2.2 z.2.1) <$> play H expandA sl 𝒜 := by
    simp only [map_eq_bind_pure_comp]; rfl
  have e2 : (do let (_, s, ω) ← play H expandA sl 𝒜; pure (Lucky expandA sl ω s) : (Layer.W H expandA).Prog Prop) =
      (fun z => Lucky expandA sl z.2.2 z.2.1) <$> play H expandA sl 𝒜 := by
    simp only [map_eq_bind_pure_comp]; rfl
  refine le_trans ?_ (hL p L sl H expandA 𝒜 Qc QG Qb Rk hp hℓ hB)
  rw [e1, e2]
  refine Env.pr_mono_map (Layer.W H expandA).env _ fun z hz hf => ?_
  by_contra hl
  exact hf (allTrue_of hp hK hC hN hS (play_reached H expandA sl 𝒜 z hz) hl)
end GyreHelped.Engine
