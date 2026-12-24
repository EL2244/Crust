import Block.Proof.Core.Top
import Block.Sets.Statement
import Block.Sets.Proof.Core.Join
import Common.Tools.Norm
/-! # From the steps to the claim -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable (O : Table) (Q : Caps)

def Joint.init (s : Pair) : Joint :=
  ⟨.init, ⟨fun _ => ⟨0, 0, 0, 0, 0, default, 0⟩, 0, fun _ _ => ⟨0, 0, 0, 0, True⟩, []⟩, s, .empty⟩
theorem facts_init {s : Pair} (h : s ∈ Stock.key.support) (room : Q.blocks = (signer Q).blocks U.D) :
    (Joint.init s).Facts O Q where
  short := Stock.key_short h
  caps := ⟨Nat.zero_le _, Nat.zero_le _⟩
  blank _ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  published := nofun
  runs := ⟨rfl, nofun⟩
  gen := nofun
  single := nofun
  seeded := nofun
  kept := nofun
  key := nofun
  blocks := ⟨rfl, nofun⟩
  coins := rfl
  files := nofun
  room := room
  idle _ _ _ := rfl
  batch := nofun
  log := ⟨rfl, by simp [Joint.init, Public.unopened, Public.init, BlockSigner.State.empty]⟩
/-- The signer's host, which carries the key in its state. -/
abbrev keyed (x : BlockSigner.Call) (σ : Pair × BlockSigner.State) : Prog Oracle Oracle.Answer (x.Reply × Pair × BlockSigner.State) :=
  (fun y => (y.1, σ.1, y.2)) <$> BlockSigner.answer U.D U.R (signer Q) σ.1 x σ.2
theorem serve_keyed {α : Type} (p : Boxed α) (s : Pair) (σ : BlockSigner.State) :
    p.serve (keyed Q) (s, σ) = (fun r => (r.1, s, r.2)) <$> p.serve (BlockSigner.answer U.D U.R (signer Q) s) σ :=
  (serve_abs (fun σ => (s, σ)) (fun _ _ => rfl) p σ).symm
/-- The run of the simulator on the signer is the joint run. -/
theorem ideal_run (k : Rest) (J : Joint) :
    fixed O ((((fun r => (⟨some r.1, r.2.2.guesses⟩ : IdealSigner.Output)) <$> k.serve (simulate Q) (J.p, J.n)).serve (keyed Q)
      (J.s, J.box)) >>= fun r => BlockSigner.wins (call <| Oracle.hash ·) .message r.1 r.2.2) true = idealValue O Q k J := by
  induction k generalizing J with
  | ret a => rw [idealValue, Hop.val_ret]; rfl
  | draw d k ih => rw [idealValue_draw]; exact (Hop.bind_true _ _).trans (congrArg _ (funext fun b => ih b J))
  | ask x k ih =>
    rw [idealValue_ask, both, mean_map, show (Prog.ask x k).serve (simulate Q) (J.p, J.n) =
      simulate Q x (J.p, J.n) >>= fun r => (k r.1).serve (simulate Q) r.2 from rfl, _root_.map_bind, serve_seq, serve_keyed, LawfulMonad.bind_assoc,
      bind_map_left, fix_bind, Hop.bind_true]
    exact congrArg _ (funext fun r => ih r.1.1 ⟨r.1.2.1, r.1.2.2, J.s, r.2⟩)
theorem simulated_of (all : ∀ x, Step x) (Q : Caps) (A : Adversary) (room : Q.blocks = (signer Q).blocks U.D) :
    (game Q).chance A ≤ (BlockSigner.game U.D U.R (signer Q) .message).chance (simulator Q A) + Q.checks := by
  rw [game, BlockSigner.game, Hop.chance_on, Hop.chance_on, ← budget_init]
  refine toReal_le_add (PMF.apply_ne_top _ _) (budget_ne_top Q) ?_
  have := Hop.lazy_le Oracle.law (Hop.play ((fun s => ((), Public.init, (⟨s, default, default, 0⟩ : Secrets))) <$> sample Stock.key)
      (answer Q) (fun o σ => wins o σ.1) A)
    (Hop.play ((fun s => ((), s, BlockSigner.State.empty)) <$> sample Stock.key) (keyed Q)
      (fun o σ => BlockSigner.wins (call <| Oracle.hash ·) .message o σ.2) (simulator Q A)) (pure false) 1 (budget Q .init * unit) fun O => by
    rw [Hop.play, Hop.play, fix_bind, fix_bind, Hop.bind_true, Hop.bind_true, fix_map, fix_map, fix_sample, one_mul,
      fix_pure, PMF.pure_apply, if_neg (by simp), add_zero]
    change mean _ _ ≤ mean _ _ + _
    rw [mean_map, mean_map, ← mean_add_const]
    refine mean_mono _ fun s hs => ?_
    refine le_trans (le_of_eq ((Hop.fixed_run O (answer Q) (fun o σ => wins o σ.1) _ _).trans ?_)) ((run_le all (A ()) (.init s) [] (facts_init O Q hs room) fun _ _ => ⟨rfl, rfl⟩).trans
      (add_le_add (ideal_run O Q (A ()) (.init s)).ge le_rfl))
    have e (χ : F) : realValue O Q (A ()) ((Joint.init s).p, (Joint.init s).plus O χ 0) =
        realValue O Q (A ()) ((Joint.init s).p, ⟨s, default, default, 0⟩) :=
      realValue_agree (fun y => (all y O Q).2.2) (A ()) _ _ _ ⟨rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h),
        fun _ _ h => (nomatch h)⟩
    simp only [Block.Core.noise, mean_pure, e, mean_const]
    rfl
  rwa [show lazy Oracle.law (pure false : Prog Oracle Oracle.Answer Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply,
    if_neg (by simp), add_zero, one_mul] at this
end Block.Sets.Core
