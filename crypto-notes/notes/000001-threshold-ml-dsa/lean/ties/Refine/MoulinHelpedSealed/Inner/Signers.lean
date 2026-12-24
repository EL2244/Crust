import Refine.MoulinHelpedSealed.Inner.Stands
open Common MoulinMajority MoulinHelped
/-! # The parts of a sealed task name the signers -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} {X : Tables}

/-- Part 6 lists the signers of t. -/
def Lists (parts : List Bytes) (t : MoulinHelped.Task G) : Prop := parts[6]? = some (counted ((t.signers.sort (· ≤ ·)).map G.point))
theorem Lists.after {parts} {t : MoulinHelped.Task G} (h : Lists parts t) : Lists parts t.afterCommit := by rw [Lists, Task.after_keepers]; exact h
theorem lists_parts (hG : G.Ok) {S key K y view more} (ok' : (Task.batch S key K : MoulinHelped.Task G).Ok) :
    Lists (taskParts X y [] view (.batch S key K : MoulinHelped.Task G) ++ more) (.batch S key K : MoulinHelped.Task G) := by
  have : (K.signers.sort (· ≤ ·)) = ((Task.batch S key K : MoulinHelped.Task G).signers.sort (· ≤ ·)).map G.point := by
    have mono := (hG.2 key.committee).1.mono (coe_subset.2 ((Task.keepers_old (.batch S key K : MoulinHelped.Task G)).trans ok'.1))
    refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun x => ?_
    · exact List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 ((sortedLT_sort _).pairwise.imp_of_mem fun a b c =>
        mono ((mem_sort _).1 a) ((mem_sort _).1 b) c))
    · simp only [mem_sort, List.mem_map, Task.signers, mem_filter]
      exact ⟨fun m => let ⟨j, a, b⟩ := mem_image.1 (ok'.2.2.1.2.2 m); ⟨j, ⟨a, b ▸ m⟩, b⟩, fun ⟨_, a, b⟩ => b ▸ a.2⟩
  rw [Lists, ← this, taskParts]; split <;> rfl
theorem signers_spec (hG : G.Ok) (H : Here G) {c : committee.Task} (h : Lists (owned c.parts.val) H.l.task) :
    moulin_helped.committee.signers c ⦃ r => nats r.val = (H.l.task.signers.sort (· ≤ ·)).map G.point ⦄ :=
  signers_of (H := { H with l := { H.l with parts := owned c.parts.val } }) hG rfl h
end Refine.Helped.Shut
