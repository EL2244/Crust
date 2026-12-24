import RimeCapped.Levers.Proof.Any.End.HostsFront
import RimeCapped.Levers.Proof.Any.End.HostsSolver
/-! # Any T of N: the calls of H that the reductions make -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Function Common

theorem hostsInside : HostsInside := fun G κ ℓ hG w B n h S a k t => Count.run_calls k _ hG.sizes.1 hG.sizes.2.1 h fun r => by
  obtain ⟨o, s⟩ := r
  dsimp only
  cases s.key with
  | none => trivial
  | some key =>
    refine Prog.Calls.map (a := 3 * 1 + (4 * 1 + 0)) ?_
    exact (Prog.Calls.recompute (Count.read_calls s) _ _ _).bind fun _ =>
      (Prog.Calls.verify (Count.read_calls s) _ _ _).bind fun _ => .pure _ _
theorem hosts : Hosts := fun G κ ℓ hG _ => ⟨fun 𝒜 _ _ h x => Count.front_calls 𝒜 h x, fun w _ n h a t =>
  ⟨fun _ _ _ _ => Count.run_calls _ _ hG.sizes.1 hG.sizes.2.1 (h _) fun r =>
      (Prog.Calls.recompute (Count.read_calls r.2) _ _ _).bind (b := 0) fun _ => trivial,
    fun _ _ _ _ => hostsInside G κ ℓ hG w _ n (h _) _ a _ t⟩⟩
end RimeCapped.Levers.Any
