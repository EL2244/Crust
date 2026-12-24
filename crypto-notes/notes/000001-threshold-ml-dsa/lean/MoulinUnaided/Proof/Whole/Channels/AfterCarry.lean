import MoulinUnaided.Proof.Whole.Channels.AfterKeeps
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Tossed Top M draws After)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {K : ComKeys (eng G)}

theorem only_layer (β : Reading G) (x) (log : Log G) : Only (fun | .pass x => ∃ y, x = .up y | _ => True) (layer β K (.up x) log) := by
  obtain ⟨x, h⟩ := x
  cases x with
  | net r j y =>
    show Only _ (if _ then _ else _)
    split_ifs
    · trivial
    refine ⟨⟨_, rfl⟩, fun v => ⟨trivial, fun P => ?_⟩⟩
    cases y with
    | sums | opened =>
      refine ⟨⟨_, rfl⟩, fun m => ?_⟩
      show Only _ (if _ then _ else _)
      split_ifs
      exacts [⟨trivial, fun _ => trivial⟩, trivial]
    | coms l =>
      show Only _ (if _ then _ else _)
      split_ifs
      · refine ⟨⟨_, rfl⟩, fun ⟨m, p⟩ => ?_⟩
        rcases m with _ | m
        · trivial
        cases m
        case opening => exact ⟨trivial, fun _ => trivial⟩
        all_goals trivial
      · trivial
    | opens l yq =>
      show Only _ (if _ then _ else _)
      split_ifs
      exacts [⟨trivial, fun _ => ⟨⟨_, rfl⟩, fun _ => trivial⟩⟩, trivial]
    | _ => exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
  | toss | keygen | batch | reshare => exact h.elim
  | _ => exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
end MoulinUnaided.Whole.CheckLayer
