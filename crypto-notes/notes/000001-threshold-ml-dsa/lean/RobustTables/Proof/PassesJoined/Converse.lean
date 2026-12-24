import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Blame.Converse
import RobustTables.Proof.Joined.Game.Truth
import RobustTables.Proof.Joined.Game.Wires
import RobustTables.Proof.Joined.RowsShape
import RobustTables.Proof.Sworn.Shapes

/-! # A corrupt prover that is cleared on a claim has said the truth -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
open RobustTools (Claim)
namespace Backward

/-- A statement with no input that holds on the larger hand holds on its old part. -/
theorem sound_old {S : J.Y.Statement} (hS : ∀ r, (S r).inner = []) {h : (J.accounting C).Hand} {e}
    (z : Checks.Sound (G := (J.accounting C).toChecks) (wider S) h e) :
    Checks.Sound (G := (J.Y.accounting C).toChecks) S (fun c => ((h c).1 ∘ J.old c, 0)) 0 := fun c => by
  have := (Knitting.Bridge.holds_iff _ _).1 (z c)
  refine (Knitting.Bridge.holds_iff _ _).2 fun q hq => ?_
  simp only [wider, hS, List.map_nil, List.mapIdx_nil, List.nil_append, List.mem_map] at this hq
  have := this _ ⟨q, hq, rfl⟩
  simp only [Claim.wires, wider, hS, List.map_nil, List.length_nil, Nat.not_lt_zero, if_false, RobustTools.Quad.eval, List.map_map] at this ⊢
  exact this
/-- The functions of the game with accounts alone. -/
def narrow (g : Fns J C) : Sworn.Fns J.Y C
  | .inl z => low g z
  | .inr (.inr _) => keysIn g
  | .inr (.inl z) => (Ledger.Extra.law (.inl z)).support_nonempty.some
end Backward
open Backward

theorem converse : Converse := fun p X J _ _ _ C U w Q ε key g fine ok u j c up => by
  refine ⟨?_, fun l hj placed laid ⟨h, e, hh, sound⟩ => ?_⟩
  · obtain ⟨a, b, d, f⟩ := Sworn.shapes p X J.Y C U.1 ε (low g) u.front j c fine ok.ledger
    exact RobustTables.Knots.allowed_lone ((runAdmitted p X J.toJoint C ok.toOk).2 _ a b d fun r => by rw [(f r).1]; exact Nat.zero_le _)
  rw [claimOf_congr (low g) (F' := u.state.1) up.tracks.1.1] at sound
  refine Blame.converse p X J.Y C U.1 Q ε key (narrow g) fine ok.ledger u.state l j c (streams u.oath).1 _ _ up.kept placed laid (fun r => ?_)
    (sound_old (Sworn.Bridge.inner_nil _ c) (RobustTables.Knots.flat_lone (J := J.toJoint) (C := C) _ ▸ sound))
  show (h r).1 ∘ J.old r = _
  rw [hh r, worldAt, ← (Knitting.wires p X J C U ε fine ok).2 w key (low g) (keysIn g) u.inside u.up.1.1 _ _ _ up.tracks j hj, Knitting.Bridge.hand_old]
  rfl

end RobustTables.Passes.Onward
