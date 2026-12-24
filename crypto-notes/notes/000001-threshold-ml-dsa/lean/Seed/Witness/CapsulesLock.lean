import Seed.Proof.LockBound
import Seed.Witness.Controls
/-! # A full run of the lock's game on the specification's setup -/
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup
variable {U V Lb C : Type} {row : U → V} {keyed : V → Prop} (k : Timelock.Kem C)

/-- After the dealing the adversary names the row v, asks for a challenge and says whether it got one. -/
def askLock (v : V) (l : Lb) : (text row keyed).LockAdversary Key Key Lb C :=
  .ask (.game (.deal () deal)) fun _ => .ask (.name () v) fun _ => .ask (.seal (.challenge l 0 1)) fun r => .ret r.isSome

variable [Fintype U] [Fintype V] [Fintype C] [Fintype Lb]
/-- The challenge on a keyed row is answered on exactly the draws on which the row has a key. -/
theorem lock_reached {v : V} (hv : keyed v) (l : Lb) :
    chance (fun d x σ => (lockReply k keyed d { lockStep keyed x σ with held := σ.held } x, lockStep keyed x σ)) {}
      (askLock (row := row) (keyed := keyed) v l) (fun b _ _ => b = true) =
    share fun d : (text row keyed).LockDraws Key Key Lb C => (Keys.secret (d.2.1 () v).1).isSome := by
  refine chance_of_runs fun d => ⟨_, Runs.ask (Runs.ask (Runs.ask (Runs.ret _ _ _))), ?_⟩
  set σ := lockStep keyed (.game (.deal () deal) : (text row keyed).LockCall Key Lb C) {}
  have m : move ({} : (text row keyed).State Key) (.deal () deal) =
      { deal := Function.update (fun _ => none) () (some deal) } := by
    simp only [move, deal_ok, and_self, if_true]
    congr!
  have g : σ.game = { deal := Function.update (fun _ => none) () (some deal) } := by
    show step _ Safe _ = _
    rw [step_free (by rw [m]) (by rw [m]), m]
  have named := name_taken (C := C) keyed σ () v rfl hv (by simp [g]) (by simp [g]) (by rw [g]) (by rw [g])
    (by simp [g, Safe, text])
  have held : (lockStep keyed (.name () v : (text row keyed).LockCall Key Lb C) σ).held = none := by
    simp only [lockStep]; split_ifs <;> rfl
  dsimp only
  generalize lockStep keyed (.name () v : (text row keyed).LockCall Key Lb C) σ = τ at named held
  simp [lockReply, lockStep, named, held, Timelock.answer]
end Seed.Witness
