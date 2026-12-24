import RimeCapped.Levers.Proof.End.HostsFront
import RimeCapped.Levers.Proof.End.HostsSolver
/-! # The calls of H that the reductions make -/
noncomputable section
namespace RimeCapped.Levers
open Classical Function Common Levers.Count

theorem hosts_inside {ρ : Row} (hp : ∀ c, ρ.Fits c → Peak ρ.P (c - ρ.fixed)) (w) (B : Core.Player ρ) (n) (h : Law.Calls Core.Call.isHash B n)
    (S : Source ρ) (a t) : Law.Calls (fun _ => true) (Box.run true S a.2 (Sim.wins w a t B)) (n + (2 * ρ.G + 2 ^ 19) * ρ.Qa + 7) :=
  run_calls hp _ h fun r => by
    obtain ⟨o, s⟩ := r
    dsimp only
    cases s.key with
    | none => trivial
    | some key =>
      refine Prog.Calls.map (a := 3 * 1 + (4 * 1 + 0)) ?_
      exact (Prog.Calls.recompute (read_calls s) _ _ _).bind fun _ =>
        (Prog.Calls.verify (read_calls s) _ _ _).bind fun _ => .pure _ _
theorem hosts : Hosts := fun _ _ hp => ⟨fun i 𝒜 _ _ h x => front_calls i 𝒜 h x, fun w _ n h a t =>
  ⟨fun _ _ _ _ => run_calls hp _ (h _) fun r => (Prog.Calls.recompute (read_calls r.2) _ _ _).bind (b := 0) fun _ => trivial,
    fun _ _ => hosts_inside hp w _ n (h _) _ a t⟩, hosts_inside hp⟩
end RimeCapped.Levers
