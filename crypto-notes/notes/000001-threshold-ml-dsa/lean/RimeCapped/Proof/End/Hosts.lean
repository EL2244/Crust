import RimeCapped.Proof.End.HostsFront
import RimeCapped.Proof.End.HostsSolver
/-! # The calls of H that the reductions make -/
noncomputable section
namespace RimeCapped
open Classical Function Common Count

theorem hostsInside : HostsInside := fun ρ hp w B n h S a t => run_calls hp _ h fun r => by
  obtain ⟨o, s⟩ := r
  dsimp only
  cases s.key with
  | none => trivial
  | some key =>
    refine Prog.Calls.map (a := 3 * 1 + (4 * 1 + 0)) ?_
    exact (Prog.Calls.recompute (read_calls s) _ _ _).bind fun _ =>
      (Prog.Calls.verify (read_calls s) _ _ _).bind fun _ => .pure _ _
theorem hosts : Hosts := fun ρ D hp => ⟨fun i 𝒜 _ _ h x => front_calls i 𝒜 h x, fun w B n h a t =>
  ⟨fun _ _ _ _ => run_calls hp _ (h _) fun r => (Prog.Calls.recompute (read_calls r.2) _ _ _).bind (b := 0) fun _ => trivial,
    fun _ _ => hostsInside ρ hp w _ n (h _) _ a t⟩⟩
end RimeCapped
