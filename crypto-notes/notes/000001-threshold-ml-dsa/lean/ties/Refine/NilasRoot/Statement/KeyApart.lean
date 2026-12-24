import Refine.NilasRoot.Statement.Game
import Refine.Nilas.Statement.Apart
/-!
# The game under a root, with the identity keys in processes of their own

The host below is that of `Statement/Game.lean`, but the parties of Nilas are those of `Refine.Nilas.Apart.host`, which read each statement from
its bytes before they vouch. The claim says that each adversary meets the same program, so the bounds of the game hold for it. The link
and the limits are those of `Refine/Nilas/Statement/Apart.lean`.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Aeneas Aeneas.Std Result Common Rust nilas nilas_root Classical
open Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root sharedH)

variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} (F : Face Y root) (C : Outside Y)
def hostApart (O : Oracles) (i : Input root) : (x : Move Y root) → State root → Both Y Z₀ (x.Reply × State root)
  | .leaf x, s => (fun r => (r.1, { s with leaf := r.2 })) <$> (Nilas.Apart.host C.X O x s.leaf).via fun z => look (.inl z)
  | x, s => host F C O i x s
/-- **The same game.** From its first state, an adversary with any output is served by the same program. -/
def KeyApart : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) (root : Root (sharedH.sum Z₀)) (F : Face Y root) (C : Outside Y)
  g a i ps held (α : Type) (A : Prog (Move Y root) Move.Reply α),
  let s : State root := ⟨⟨ps, [], fun _ => none, 0, [], false, []⟩, held, []⟩
  A.serve (hostApart F C (C.O g a) i) s = A.serve (host F C (C.O g a) i) s
end Refine.NilasRoot.Code
