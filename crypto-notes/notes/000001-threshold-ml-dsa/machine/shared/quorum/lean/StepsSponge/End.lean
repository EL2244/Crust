import StepsSponge.Stmt
import Steps.KeptFacts
import SpongeEnd.Bin
/-! Calls over the permutation end, and the games follow the relation. -/
namespace Threshold.Moulin.Perm.Free
open Skel Processor

section
open Lang Processor.Free
theorem fault_fill (G) (t : Events) (h : Ev.fault ∈ t) : Ev.fault ∈ Processor.fill G t := by
  fun_induction Processor.fill G t with
  | case1 l t ih => exact List.mem_append_right _ (ih (by simpa using h))
  | case2 e t _ ih => exact (List.mem_cons.1 h).elim (fun z => z ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (ih m)
  | case3 => cases h
variable {ε : Type} {B : Binary ε} {code : ε → Lang.Proc} {bare : ε → Prop} {k : Nat} {F : ε → Processor.Place → List Nat → Tr}
theorem endsOn (h : InPlaceOn k B code bare F) : EndsOn k B code bare F := fun π a e P ins junk s r z n f =>
  have y := h π a e P ins junk s r z n f
  ⟨_, Call.ends_result fun m => n (fault_marks.1 (y.1 ▸ fault_marks.2 (fault_settle _ _ m))), y⟩
theorem endsPermuted (h : PermutesIn k B code bare) (g : InPlace B code bare F) : EndsPermuted k B code bare := by
  obtain ⟨G, h⟩ := h
  refine ⟨G, fun e P ins junk s O r z n => ?_⟩
  obtain ⟨G', g⟩ := g
  have a : Ev.fault ∉ (B.call code e P ins junk false).events O s := fun m => by
    have m : Ev.fault ∈ B.kept code e P ins junk false O s := fault_settle _ _ m
    rw [← fault_marks, ((g e P ins junk s O { r with } z).2 n).1, marks_replace, ((g e P ins junk s _ { r with } z).1 n).1] at m
    exact n (fault_marks.1 m)
  have y := h e P ins junk s O r z n
  exact ⟨_, _, Call.ends_result a, Call.ends_result fun m => a (y ▸ fault_fill G _ m), y⟩
end
/-- **On the premises of carried and permutes, the calls end.** -/
theorem ends (i : Bool) : EndsOn (moulinK i) (moulin JCode.entry i) JCode.entry (· = .make) (showsOn i) := endsOn (Perm.carried i)
theorem permuted (i : Bool) : EndsPermuted (moulinK i) (moulin JCode.entry i) JCode.entry (· = .make) :=
  endsPermuted (Perm.permutes i) (On.carried i).1
/-- **The games over the permutation follow the relation, for all binaries.** -/
theorem follows {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (at_ : ι → Nat) : Follows B code at_ := fun _ _ _ s _ =>
  ⟨fun _ h => congrArg (fun l => Prog.ret (settle s l)) h.result, fun h => congrArg (fun l => Prog.ret (settle s l)) (Call.result_never h)⟩
end Threshold.Moulin.Perm.Free
