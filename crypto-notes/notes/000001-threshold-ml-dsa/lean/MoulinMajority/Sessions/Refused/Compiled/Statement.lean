import MoulinMajority.Sessions.Claims
import Resets.Refused.Statement
/-! # Majority Moulin in sessions, in the compiled forms: the bounds on the log with voided commands

The classical bounds of Claims for the guarded, sealed and padded forms, where the goal is read on the log in which each
command to reshare names a void committee (Resets/Refused/Statement). The swap goes below the reductions and keeps each count of moves
(Refused.swap_counts). A command that
a copied process runs still counts against the budget (in the sealed form once a seal of its session opens). The quantum forms are not restated. -/
noncomputable section
namespace MoulinMajority.Sessions.Refused.Compiled
open Common Common.Threshold Resets Finset
/-- The steps do not read the threshold or the parties of the old committee. -/
def Meets : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y), Resets.Refused.Unread (sessions D)
/-- Sessions.UnforgeableGuarded on that log. -/
def UnforgeableGuarded : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (U : Headers (types G V)) n₀ M₀ S₀ n M (level : Fin 5) A,
  Fits D n₀ M₀ S₀ n M → Within A n M → let S : Model ((sessions D).guarded U) := .static faults
  S.adv (.random (Oracle.law G)) G.corrupt (within (S.unapproved level).voided) A ≤ bound D ((plain D).swap.run (unguard G.corrupt A)) n₀ M₀ n M
/-- Sessions.UnforgeableSealed on that log. -/
def UnforgeableSealed : Prop := ∀ (G : Setup) (V Y : Type) (D : Form G V Y) (U : Headers (types G V)) lead n₀ M₀ S₀ n M (level : Fin 5) A,
  Fits D n₀ M₀ S₀ n M → Within A n M → Blind G.corrupt A → let S : Model ((sessions D).sealed U lead) := .static faults
  S.adv (.random fun | .inl x => Oracle.law G x | .inr _ => (sessions D).coins) G.corrupt (withinSeals (S.unapproved level).voided) A ≤
    bound D ((plain D).swap.run (unwrap G.corrupt A)) n₀ M₀ n M
/-- Sessions.UnforgeablePadded on that log. -/
def UnforgeablePadded : Prop := ∀ (G : Setup) (V Y K T : Type) [AddCommGroup Y] [AddCommGroup T] [Fintype K] [Inhabited K] [Fintype T]
  [Fintype Y] (D : Form G V Y) (U : Headers (types G V)) lead tell n₀ M₀ S₀ n M q q' (level : Fin 5) A, Fits D n₀ M₀ S₀ n M →
  (∀ H, U.quorum H ≤ #(U.signers H)) → Within A n M → Bounded A q q' → let S : Model ((sessions D).padded U K T lead tell) := .static faults
  paddedAdv G.corrupt S (Oracle.law G) (withinPads (S.unapproved level).voided) A ≤
    bound D ((plain D).swap.run (unwrap G.corrupt (unpad G.corrupt A))) n₀ M₀ n M + (q / Fintype.card K + q' / Fintype.card T)
end MoulinMajority.Sessions.Refused.Compiled
