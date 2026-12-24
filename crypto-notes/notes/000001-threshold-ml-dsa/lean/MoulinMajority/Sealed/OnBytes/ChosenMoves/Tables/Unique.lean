import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Labels
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Walk
/-! # Bytes list one committee, and parts name one pair of committees -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
theorem unique : Unique := fun G T w hG hT g => by
  refine ⟨fun y ρ h => ?_, fun parts ρ ρ' h => ?_⟩
  · have c : ∃ x : Bytes × ℕ, (Lists w.1 x.1 x.2 ∧ x.1.length < 2 ^ 64) ∧ hashIn "cohort" [x.1] = hashIn "cohort" [y] := ⟨(y, ρ), ⟨h, lists_short hG h⟩, rfl⟩
    obtain ⟨⟨l, s⟩, e⟩ := c.choose_spec
    have e := (List.cons.inj (List.cons.inj (cohort_inj s (Fun.hash.inj e))).2).1
    have r : c.choose.2 = ρ := oneCommittee G w.1 y c.choose.2 ρ hG g.2.injOn ((congrArg (Lists w.1 · _) e).mp l) h
    rw [cohortAt, dif_pos c, r]
  · obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨rfl, S, key, rfl, n⟩ := context_form e
    have c : ∃ x : List Bytes × ℕ × ℕ, further (G := G) w.1 (w.top T) (.context x.1 x.2.1 x.2.2) = some (hashIn "task" parts) := ⟨(parts, _, ρ'), e⟩
    rw [taskAt, dif_pos c]
    have s := c.choose_spec
    generalize c.choose = x at s
    obtain ⟨l, ρ₁, ρ₂⟩ := x
    obtain ⟨u, S', key', rfl, n'⟩ := context_form s
    obtain rfl : parts = l := (List.cons.inj (task_inj n.1 (Fun.hash.inj u))).2
    cases n.eq hT ⟨fun cx => w.2 (block 62 cx 0), fun _ _ => rfl⟩ n'
    rfl
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
