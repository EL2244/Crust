import Model.Skel.FSMain
import Model.Skel.Multi
namespace Vecs
open Skel Skel.Dist Skel.Prog Classical

def askAll {X Y : Type} : List X → Prog X Y (List Y)
  | [] => .ret []
  | x :: l => .ask x fun y => (askAll l).map (y :: ·)
end Vecs
