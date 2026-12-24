import Gyre.Async.Statement.Game.Values
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

namespace CoverRun
def joins (σ : State ℕ (V L)) : List (Sid ℕ (V L) × ℕ) :=
  σ.procs.flatMap fun x => x.mem.filterMap fun | .joined s i _ => some (s, i) | _ => none
theorem mem_joins {σ : State ℕ (V L)} {s : Sid ℕ (V L)} {i : ℕ} {x} (hx : x ∈ σ.procs) {sh} (h : .joined s i sh ∈ x.mem) :
    (s, i) ∈ joins σ := List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, h, rfl⟩⟩
def allV : List (V L) := (Set.toFinite (Set.univ : Set (V L))).toFinset.toList
theorem mem_allV (κ : V L) : κ ∈ (allV : List (V L)) :=
  Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 (Set.mem_univ κ))
end CoverRun

end Gyre.Async.Base
