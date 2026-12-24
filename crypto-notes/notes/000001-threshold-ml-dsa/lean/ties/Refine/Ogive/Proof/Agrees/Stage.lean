import Refine.Ogive.Proof.Agrees.Adds
import Refine.Ogive.Proof.Agrees.Opens
/-! # Three honest signers, and a stage that meets the premises -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number)
open Fips204 (part)
open Refine.Mldsa (read)

/-- A pool at place p, and a list whose kit at place 1 of the stage has the piece b for the led group and c for the held one. -/
def poolAt (p : ℕ) : Pool := { (default : Pool) with p := p }
def listWith (b c : ℕ) : Listing :=
  ⟨[], [], [], [], 0, [], .tested, [], [], 2, ⟨[], [], [0, 1], [], [⟨(0, 0), (0, 0)⟩, ⟨(0, 0), (b, c)⟩], [(0, 0), (0, 0)], [], 0⟩, .new⟩
theorem scoringMet : ScoringMet := by
  refine ⟨.ofThree 1 3 0 0 1296 20000 0 3 6 2 781 1303, .head _, poolAt, fun p => listWith (if p = 0 then 2 ^ 16 else 0) (if p = 1 then 2 ^ 16 else 0),
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, ?_⟩, ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩, rfl,
    by decide, by decide⟩
  decide
end Refine.Ogive
