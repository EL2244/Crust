import Moulin.Proof.Gauss.Game
noncomputable section
namespace Shared.Gauss
open Classical Finset Function Common
variable {G : Setting} {T : Signer G}
def tryLaw (G : Setting) : PMF (Option Pair) := (unif Strings).map (samp (G.vp1, 256) (G.vp2, 256))
def pieceLaw (G : Setting) : List (Fin 64) → PMF (Option (Fin 64 × Pair))
  | [] => pure none
  | r :: l => (tryLaw G).bind fun
    | none => pure none
    | some E => if G.t < G.n ∨ G.redraw (scaled E) then pure (some (r, E)) else pieceLaw G l
namespace Dealt
inductive Call (T : Signer G)
  | s (x : T.P) | f (y : Bytes) | tries | deal (img : Part G → Vec 6 Fq) | load (i : Seat G) (E : Part G → Pair) (k : Seat G → Key)
  | name (gid : Dig) (vs : Seat G → Option G.W.L.VK) | request (i : Seat G) (link : ℕ × ℕ) (free : Bool) (x : T.Req)
abbrev Call.Reply : Call T → Type
  | s x => T.A x | f _ => Out | tries => Option (Fin 64) | deal _ => Option (Vec 6 Fq) | load .. => Bool | name .. => Unit
  | request _ _ _ x => Option (T.Rep x) × List (Note G)
def Call.isOra : Call T → Bool | s _ | f _ => true | _ => false
abbrev Input (G : Setting) := Key × Mat × (Seat G → G.W.L.VK)
abbrev Output := Bytes × Bytes × Bytes × Bytes
end Dealt
end Shared.Gauss
