import MoulinHelped.Sealed.OnBytes.Game
import MoulinHelped.Sealed.OnBytes.Reduction
/-! # From the game on bytes to the process

The relay turns an adversary of the game on bytes into one of the process with its own kinds of points. It answers a call of Hash, XOF or PRF at
the input of a point by the value at that point, set into a string of its private oracle, and each other call of these three by its private oracle alone. Calls
of H, ExpandA and the tie weights pass on. The spare table gives the value at the point where no input names it, and a private value elsewhere.
It keeps the public list of shares and nothing else. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α : Type}

variable (N : Setting G V)
/-- What a call names: a point that one call answers, one stream under a run key, one stream of a dither, or one stream of a pad. -/
inductive Atom (G : Setup)
  | whole (x : Point G) | stream (rk : Dig) (a b : Party G) (u : Use) (h : Bool) | dither (seed rid salt : Dig) (i : Party G) (c : Fin 64) (j : Fin 8)
  | pad (k v : Dig) (p : Party G × Party G) (h : Bool)
def Atom.input : Atom G → Option Fun
  | whole x => N.input x
  | stream rk a b u h => if N.Names [a, b] then streamIn rk a b u h else none
  | dither seed rid salt i c j => if N.Names [i] then some (ditherIn seed rid salt i c j) else none
  | pad k v p h => if N.Names [p.1, p.2] then some (padIn k v p h) else none
/-- The bytes that a value fixes. -/
def Point.fixes : (x : Point G) → x.Ans → ℕ → Option (Fin 256)
  | .keyed _ (.run ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .markHash .., y => ((List.ofFn y)[·]?)
  | .keyed _ (.echo ..), y => ((List.ofFn y)[·]?)
  | .keyed _ (.mark ..), y => ((List.ofFn y)[·]?)
  | .seeds .., y => fun k => if k < 4096 then some (nth (nth y (k / 64)) (k % 64)) else none
  | .bindKey .., y | .bindSeed .., y => ((List.ofFn y)[·]?)
  | .cover .., y | .audit .., y => fun k => some (nth y k)
  | .keyed _ (.pad ..), _ | .streams .., _ | .dither .., _ => fun _ => none
/-- The oracles of the process, and the private ones of the relay: a string for each input, and a value for each point. -/
abbrev Broad (G : Setup) := Oracle G ⊕ Fun ⊕ Point G
abbrev Broad.Ans (G : Setup) : Broad G → Type := Two (Oracle.Ans G) (Two Fun.Ans Point.Ans)
abbrev Broads (G : Setup) := Prog (Broad G) (Broad.Ans G)
def below (x : Point G) : Broads G x.Ans := .ask (.inl (.inr x)) .ret
/-- The answer at an input that names the atom a. -/
def Atom.answer (f : Fun) : Atom G → Broads G f.Ans
  | whole x => do
    let y ← below x
    .ask (.inr (.inl f)) fun w => .ret (ofBytes f fun k => (x.fixes y k).getD (bytesOf f w k))
  | stream rk a b u h => do
    let y ← below (.streams rk a b)
    .ask (.inr (.inl f)) fun w => .ret (ofBytes f (nth (Stream.fill (fun k => bytesOf f w k) (modulus h)
      fun n => if h then (y u n).2.val else (y u n).1.val)))
  | dither seed rid salt i c j => (fun y => ofBytes f (nth (y j))) <$> below (.dither seed rid salt i c)
  | pad k v p h => do
    let y ← below (.keyed k (.pad v p))
    .ask (.inr (.inl f)) fun w => .ret (ofBytes f (nth (Stream.fill (fun k => bytesOf f w k) (modulus h) fun n => if h then (y n).2.val else (y n).1.val)))
/-- The answer of the spare table. -/
def spared : (x : Point G) → Broads G x.Ans
  | .streams rk a b => if N.Names [a, b] then do
      let y ← below (.streams rk a b)
      .ask (.inr (.inr (.streams rk a b))) fun w => .ret fun u n =>
        (if (streamIn rk a b u false).isSome then (w u n).1 else (y u n).1, if (streamIn rk a b u true).isSome then (w u n).2 else (y u n).2)
    else below _
  | .keyed k (.pad v p) => if N.Names [p.1, p.2] then .ask (.inr (.inr (.keyed k (.pad v p)))) .ret else below _
  | .dither seed rid salt i c => if N.Names [i] then .ask (.inr (.inr (.dither seed rid salt i c))) .ret else below _
  | x => if (N.input x).isSome then .ask (.inr (.inr x)) .ret else below x
def back : (z : Octet G) → Broads G (Octet.Ans G z)
  | .inl z => .ask (.inl (.inl z)) .ret
  | .inr (.inl f) => if h : ∃ a : Atom G, a.input N = some f then h.choose.answer f else .ask (.inr (.inl f)) .ret
  | .inr (.inr x) => spared N x
/-- These calls as moves in the game of the process, and as private calls. -/
def asMove : (z : Broad G) → Prog (Threshold.Move (layered N.form) ⊕ Fun ⊕ Point G) (Two Threshold.Move.Reply (Two Fun.Ans Point.Ans)) (Broad.Ans G z)
  | .inl z => .ask (.inl (.oracle z)) .ret
  | .inr c => .ask (.inr c) .ret
/-- The relay. -/
def relay (α : Type) : Common.Layer (Start N.form) (Threshold.Move.Reply (S := onBytes N)) α (Start N.form) (Threshold.Move.Reply (S := layered N.form)) α where
  σ := List KeyInfo
  Z := Fun ⊕ Point G
  V := Two Fun.Ans Point.Ans
  ν := laws Fun.law Point.law
  first x := pure (x, x.1.1)
  host
    | .oracle z, s => (·, s) <$> (back N z).via (asMove N)
    | .step i run x, s => do
      let o ← x.elim (pure ∘ .inl) fun b => .inr <$> ((N.order s b).via (back N)).via (asMove N)
      .ask (.inl (.step i run o)) fun y => .ret (y, s)
    | .corrupt i, s => .ask (.inl (.corrupt i)) fun y => .ret (y, s)
    | .ideal _ x, _ => x.elim
  last a _ := pure a
end MoulinHelped.Sealed.OnBytes
