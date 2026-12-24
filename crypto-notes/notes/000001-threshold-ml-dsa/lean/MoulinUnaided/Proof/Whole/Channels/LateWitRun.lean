import MoulinUnaided.Proof.Whole.Channels.LateSpec
import MoulinUnaided.Witness.EngineRun
open _root_.Common Moulin.Engine MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset Shared.Games MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Layout Body Common Piece)
open MoulinUnaided.Engine.Witness (common held)
open MoulinUnaided.Whole.Pairwise (Given Shown Drawn)
open MoulinUnaided.Whole.DigestLayer (Book Turn)
variable {G : MoulinUnaided.Box.Setup} (k : Kit G)

abbrev idle : Bool → State G → Box.X Bool := fun _ _ => pure false
abbrev Said := Option ((Option (stack k idle).Out × Book (eng G) (Item G)) × Shown (eng G))
abbrev Hub := Prog (Up (net k idle)) (Up.Reply (net k idle))
variable {k}
def body : Said k → Body (eng G) | some ((some (.inl y), _), _) => y.1.1 | _ => {}
def aux : Said k → List ℕ | some ((some (.inl y), _), _) => y.2 | _ => []
def nonce (y : Said k) : Piece := y.elim 0 fun y => y.1.2.runs.getLast?.elim 0 (·.nonce)
def passed (y : MoulinUnaided.Box.Party G → Said k) (j : MoulinUnaided.Box.Party G) : Given (eng G) :=
  ⟨fun _ => [], fun i => (y i).elim [] (·.2.ct j), 0, fun i => (y i).elim 0 (·.2.tags j), fun i => (y i).elim 0 (·.2.seals j)⟩
def go (x : Turn (eng G) (Item G) Empty) (e : Given (eng G)) : Hub k (Said k) :=
  call (Up.go (B := net k idle) x e)
def roll (t : Engine.Task (eng G)) (f : ℕ → MoulinUnaided.Box.Party G → Hub k (Said k)) : Hub k (MoulinUnaided.Box.Party G → Said k) :=
  (fun r j => r.getD ((parties t).idxOf j) none) <$> (parties t).zipIdx.mapM fun x => f x.2 x.1
def flight (t : Engine.Task (eng G)) (L : Layout (eng G)) (ns : MoulinUnaided.Box.Party G → Piece) (y : MoulinUnaided.Box.Party G → Said k) (_ : ℕ) : Hub k (MoulinUnaided.Box.Party G → Said k) :=
  roll t fun c j => go (.reply c ⟨common t L (body <| y ·), fun _ => .inr 0, (aux <| y ·), 0⟩ ns (held t L (body <| y ·) j)) (passed y j)
end Moulin.Proof.Late.Wit
