import MoulinHelped.Model.Task
import MoulinHelped.Proof.Game.Run.CopyDecode
open Common Moulin MoulinMajority
namespace MoulinHelped
open Finset Moulin.Proof Shared.Games
variable {G : Setup} (ρ : ℕ)

def valueC (f : ℕ) (c : Array Twin) (e : ℕ) : Twin := (List.range (f + 1)).foldl (fun s k => s + (e : Twin) ^ k * rd c k) 0
def offC (v : Party G → Twin) (c : Array Twin) (s : List (Party G)) : List (Party G) :=
  s.filter fun i => valueC (G.f ρ) c (G.point i) ≠ v i
def decodeC (v : Party G → Twin) (s : List (Party G)) : Option (Array Twin) := let f := G.f ρ
  if f < s.length then
    match candidateC (ZMod.inv Moulin.P) (s.map fun j => ((G.point j : Fp), (v j).1)) f,
      candidateC (ZMod.inv q) (s.map fun j => ((G.point j : Fq), (v j).2)) f with
    | some a, some b => let c := tab (f + 1) fun k => (rd a k, rd b k)
      if (offC ρ v c s).length ≤ (s.length - f - 1) / 2 then some c else none
    | _, _ => none
  else none

end MoulinHelped
