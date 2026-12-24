import Graupel.Keygen.Links.Proof.Cut.Plan
import MoulinUnaided.Proof.Active.EngineThree
import Graupel.Keygen.Program.Proof.Wire.Parts
/-! # The third game is the game by parts for the guarded adversary

This follows MoulinUnaided.Proof.Active.EngineThree, with a side named by its session and the fixed matrices at the start. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.BySession
open Common Common.Channels Classical Function
open Moulin.Engine hiding serve_map
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

theorem flat_guard (p : Prog (Padded F Γ) Padded.Ans β) (T : Pads Γ) (w : Guard G) (u : Floor K Γ × Named Γ) :
    ((p.serve (keeps fun _ => unif _) T).serve guard w).serve (plainMove ρ L s K) u =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (hostThree ρ L s K) (T, w, u) := by
  induction p using Prog.induction_do generalizing T w u with
  | hp a => rfl
  | hs γ l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih =>
    rcases x with x | y
    · simp only [serve_seq, serve_call, keeps, hostThree, bind_map_left, _root_.map_bind, ih]
    · simp only [serve_seq, serve_call, keeps, hostThree, Suite.lookup]
      cases T y <;> simp only [serve_map, serve_sample, serve_pure, bind_map_left, pure_bind, map_pure, _root_.map_bind, ih]
attribute [local irreducible] constants in
theorem fromThree (A : Cutter F Γ α) : (gameThree Φ ρ L K A).Below (openParts ρ L K (guarded Φ A)) := by
  rw [Graupel.Keygen.Program.Fixed.openParts_eq, gameThree, play]
  refine .right _ fun s => .right _ fun y => ?_
  rw [show ((Graupel.Keygen.Program.Fixed.start L s).2, y.2) = regroup K (floor L s K y.2, fun _ _ _ => (default : Γ.K)) from rfl,
    ← serve_abs (regroup K) (plain_moved ρ L s K), guarded, aside]
  generalize Prod.fst <$> (A (y.1, s)).serve (padded Φ) (.init, ⊥) = p
  rw [serve_map, serve_map, serve_map, flat_guard]
  simp only [Functor.map_map, bind_map_left]
  exact .right _ fun r => .map _ fun _ => And.left
end MoulinUnaided.EngineWire.Apart.BySession
