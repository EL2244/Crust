import Glaze.Game.Quantum.At228.Witness.EngineSigns
import Glaze.Game.Quantum.At228.Statement.All
import Glaze.Game.Proof.Engine.WirePath
import Glaze.Game.Quantum.At228.Proof.Engine.AllPath
import Glaze.Game.Witness.WireSigns
/-! # An honest run on real messages signs -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above coinAt fits layout rules setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnEngine.Witness
export Glaze.Game.OnEngine.Witness (task)
end Glaze.Game.At228.OnEngine.Witness
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (chance)
end Glaze.Game.At228.OnWire
namespace Glaze.Game.At228.OnWire.Witness
export Glaze.Game.OnWire.Witness (Played signing wire_pos)
end Glaze.Game.At228.OnWire.Witness
noncomputable section
namespace Glaze.Game.At228.OnWire.Witness
open Common hiding Vec
open Common.Threshold Function Classical OnEngine
open Finset hiding image
open OnEngine.Witness (task blank)
open MoulinUnaided.EngineWire (Suite)
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) (C : Finset (Party Γ.ρ)) (R : ℕ) (J : Job Γ)

variable {M C R} (Φ : Suite (setup Γ C R))
/-- The network relays the session of the pool on real messages. Then it plays the honest network over ideal coins, whose moves `up` carries
to the joined game. -/
def network (last : Party Γ.ρ)
    (up : (y : Move (scheme₃ Γ)) → Prog (MoulinUnaided.EngineWire.Move (signing M C R J).face Φ) MoulinUnaided.EngineWire.Move.Reply y.Reply) :
    MoulinUnaided.EngineWire.Attacker (signing M C R J).face Φ (Option Sig) := fun x => do
  let t := task J.S J.B
  let _ ← MoulinUnaided.EngineWire.Witness.relay (F := (signing M C R J).face) (Γ := Φ) t (layout t) (max (Γ.ρ.chain - 1) 6 + 7) J.id x
  (Job.network₃ J last (x.1.1, fun _ => none)).via up
/-- **An honest run signs with a positive chance**, with a dealer that reads one key, in the game of `Statement/All` at exact draws. The claim names no key,
so its event also holds the branch in which no deal passes and the key is zero. `Witness/WireSignsEach` names the key. -/
def SignsAll : Prop := Played fun Γ R Φ n Qr r J => ∀ last d, 0 < d → let M := All.model (.exact Γ.ρ Γ.R) true d n Qr
  let move (y) := call (MoulinUnaided.EngineWire.Move.base (F := (signing M ∅ R J).face) (Γ := Φ) (.inl y))
  0 < chance (rules r) ((signing M ∅ R J).after layout) (network (M := M) J Φ last fun
    | .oracle z => (·.getD (blank (.oracle z))) <$> move (.oracle (.inl z))
    | .step i run x => (·.getD none) <$> move (.step i run x)
    | .corrupt _ => pure none
    | .ideal .. => pure none)

theorem signsAll : SignsAll := by
  intro Γ R Φ n Qr r J row spec sound fits cap ok hr last d hd M move
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later (R := R) (d := d) row spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) last
  have := wire_pos (signing M ∅ R J) Φ g sup row hr fits.1 ok hx J.id hy trivial
    (fun i => (Job.network₃ J last (i.1, fun _ => none)).via AllPath.lift) AllPath.spare fun o he sums =>
      let ⟨r, hr, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) sums
      ⟨(), _, (PMF.mem_support_pure_iff ..).2 (by rw [← he]; rfl), r, hr, (congrArg (· ∈ _) (by simp)).mp (OnEngine.Witness.mem_map win)⟩
  refine Nat.cast_zero.trans_lt (this.trans_eq (congrArg _ (funext fun x => bind_congr fun _ =>
    (via_via ..).trans (congrArg (Prog.via · _) (funext fun y => ?_)))))
  cases y <;> rfl

end Glaze.Game.At228.OnWire.Witness
