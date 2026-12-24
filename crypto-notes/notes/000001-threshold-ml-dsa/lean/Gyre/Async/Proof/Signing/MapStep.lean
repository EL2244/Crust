import Gyre.Async.Proof.Model.HidingKing
import Gyre.Async.Proof.Signing.MapDef
open Common
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Hiding Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem part_congr {A : Type} [AddCommGroup A] {G : List ℕ} {y : ℕ → A} {p p' : ℕ → ℕ → A} {h : ℕ} (hh : h ∈ G)
    (hp : ∀ i ∈ G, ∀ l ∈ G, i ≠ l → p i l = p' i l) : part G y p h = part G y p' h := by
  unfold part
  congr 2
  · exact congrArg _ (List.map_congr_left fun l hl =>
      hp h hh l (List.mem_of_mem_filter hl) (Nat.ne_of_lt (by simpa using (List.mem_filter.1 hl).2)))
  · exact List.map_congr_left fun l hl =>
      hp l (List.mem_of_mem_filter hl) h hh (Nat.ne_of_lt (by simpa using (List.mem_filter.1 hl).2))
theorem group_mem {f k l : ℕ} {ds : List ℕ} (hpos : 0 < ds.length) (hl : l ∈ groupOf f ds k) : l ∈ ds := by
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hl
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _
theorem pubOf_had {σ : State ℕ (V L)} {s k pub} (h : pubOf σ s k = some pub) : σ.Had (.used s (.pre k) 1 pub) := by
  unfold pubOf at h
  split at h
  · next hx => exact Option.some.inj h ▸ hx.choose_spec
  · cases h
end Gyre.Async.Base
