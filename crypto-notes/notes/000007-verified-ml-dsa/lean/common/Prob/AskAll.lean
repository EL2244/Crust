import Prob.Pick
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Skel Skel.Dist Skel.Prog Classical

def askAll {X Y : Type} : List X → Prog X Y (List Y)
  | [] => .ret []
  | x :: l => .ask x fun y => (askAll l).map (y :: ·)
end Problems
