import MoulinMajority.Sealed.Adaptive.Moves.Game
import MoulinMajority.Sealed.Adaptive.Moves.Reduction
/-! # From the game on bytes with key runs and falls to the process

The relay turns an adversary of the game on bytes into one of the process, as in `Sealed/OnBytes/Moves/Relay`. It first reads the directory and the hashes of the committees, and then keeps the names and the public parts of the shares that
parties store. It passes a fall on, with the answer as it comes. It answers a call of Hash, XOF or PRF at the input of a point from the value at this point and at most one private string, and at any other input from a private string alone.
A call of the PRF at the label of pair keys passes on with its bytes, so no mask is needed.

`Relays` in `Moves/Statement` counts its calls below and its calls for each call of the adversary. Its private calls in steps and its work are not counted. It finds the point that an input names by a choice, and cuts tasks and requests into
parts by another. No claim gives code for these. A call of XOF or PRF gets a whole string of 2^25 bytes, and a call for one stream of a pair reads all streams of this pair, which are 670 MB. By hand, at 2^18 steps for a permutation and with
indexed tables, the answer to a classical call of XOF or PRF costs 2^35.9 to 2^40.3 steps, and on the spare table up to 2^41.2. As written a call for a stream of a pair or for a late pad costs over 2^47 steps. The forger, the signer and the
solvers against the KEM all carry this work. `Moves/Statement` and `Moves/Algorithm/Statement` read it against the estimates. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

variable (T : Site) (pk : Party G → Bytes) (cx : ℕ → Bytes)
/-- What a call names: a point or a further point that one call answers, or one stream of a run key, a dither, the wide integers or a late pad. -/
inductive Atom (G : Setup)
  | whole (x : Spot G) | stream (rk : Dig) (n : Labels G) (u : Use) (h : Bool) | dither (seed rid salt : Dig) (n : ℕ) (c : Fin 64) (j : Fin 8)
  | more (x : More G) | wide (key : Dig) (j : Fin 4) | pad (k rid : Dig) (n : Labels G) (h : Bool)
def Atom.input : Atom G → Option Fun
  | whole x => T.input pk x
  | stream rk n u h => streamIn rk n u h
  | dither seed rid salt n c j => if n < 2 ^ 16 then some (ditherIn seed rid salt n c j) else none
  | more x => further pk cx x
  | wide key j => some (wideIn key j)
  | pad k rid n h => padIn k rid n h
/-- The bytes that a value fixes. -/
def fixesSpot : (x : Spot G) → x.Ans → ℕ → Option (Fin 256)
  | .keyed _ (.run ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .markHash .., y => ((List.ofFn y)[·]?)
  | .keyed _ (.echo ..), y => ((List.ofFn y)[·]?)
  | .keyed _ (.mark ..), y => ((List.ofFn y)[·]?)
  | .seeds .., y => fun k => if k < 4096 then some (nth (nth y (k / 64)) (k % 64)) else none
  | .bindKey .., y | .bindSeed .., y => ((List.ofFn y)[·]?)
  | .cover .., y | .audit .., y => fun k => some (nth y k)
  | .streams .., _ | .dither .., _ => fun _ => none
def fixesMore : (x : More G) → x.Ans → ℕ → Option (Fin 256)
  | .source _, y | .context .., y => ((List.ofFn y)[·]?) | .half .., y => fun k => some (nth y k) | .coins .., y => ((List.ofFn y)[·]?) | .wide _, _ | .pad .., _ => fun _ => none
/-- The private oracles of the relay: a string for each input, and a value for each point. -/
abbrev Own (G : Setup) := Fun ⊕ Spot G ⊕ More G
abbrev Own.Ans (G : Setup) : Own G → Type := Two Fun.Ans (Two Spot.Ans More.Ans)
abbrev Broad (G : Setup) := Oracle G ⊕ Own G
abbrev Broad.Ans (G : Setup) : Broad G → Type := Two (Oracle.Ans G) (Own.Ans G)
abbrev Broads (G : Setup) := Prog (Broad G) (Broad.Ans G)
def below (z : Oracle G) : Broads G (Oracle.Ans G z) := .ask (.inl z) .ret
def string (f : Fun) : Broads G f.Ans := .ask (.inr (.inl f)) .ret
def filled (f : Fun) (h : Bool) (y : ℕ → Twin) : Broads G f.Ans := (fun w => ofBytes f (nth (Stream.fill (fun k => bytesOf f w k) (modulus h)
  fun n => if h then (y n).2.val else (y n).1.val))) <$> string f
/-- The answer at an input that names an atom. -/
def Atom.answer (f : Fun) : Atom G → Broads G f.Ans
  | whole x => do let y ← below (.inl (.inr x)); (fun w => ofBytes f fun k => (fixesSpot x y k).getD (bytesOf f w k)) <$> string f
  | stream rk n u h => do filled f h (nth ((← below (.inl (.inr (.streams rk n)))) u))
  | dither seed rid salt n c j => (fun y => ofBytes f (nth (y j))) <$> below (.inl (.inr (.dither seed rid salt n c)))
  | more (.half k y) => (fun u => ofBytes f (nth u)) <$> below (.inr (.half k y))
  | more x => do let y ← below (.inr x); (fun w => ofBytes f fun k => (fixesMore x y k).getD (bytesOf f w k)) <$> string f
  | wide key j => (fun y => ofBytes f (nth (y j))) <$> below (.inr (.wide key))
  | pad k rid n h => do filled f h (nth (← below (.inr (.pad k rid n))))
def back : (z : Octet G) → Broads G (Octet.Ans G z)
  | .inl z => below (.inl (.inl z))
  | .inr (.inl f) => if h : ∃ a : Atom G, a.input T pk cx = some f then h.choose.answer f else string f
  | .inr (.inr (.inl (.streams rk n))) => do
    let y ← below (.inl (.inr (.streams rk n)))
    .ask (.inr (.inr (.inl (.streams rk n)))) fun w => .ret fun u k =>
      (if (streamIn rk n u false).isSome then (w u k).1 else (y u k).1, if (streamIn rk n u true).isSome then (w u k).2 else (y u k).2)
  | .inr (.inr (.inl x)) => if (T.input pk x).isSome ∨ ∃ seed rid salt n c, n < 2 ^ 16 ∧ x = .dither seed rid salt n c then .ask (.inr (.inr (.inl x))) .ret
    else below (.inl (.inr x))
  | .inr (.inr (.inr x)) => if (further pk cx x).isSome ∨ (x matches .wide _) ∨ ∃ k rid n, x = .pad k rid n ∧ (inParts n).isSome then
      .ask (.inr (.inr (.inr x))) .ret else below (.inr x)
variable (K : MoulinMajority.Kem)
abbrev Relayed (G : Setup) := Prog (Threshold.Move (layered (gear K G)) ⊕ Own G) (Two Threshold.Move.Reply (Own.Ans G))
def asMove : (z : Broad G) → Relayed K G (Broad.Ans G z) | .inl z => .ask (.inl (.oracle z)) .ret | .inr c => .ask (.inr c) .ret
/-- The relay. -/
def relay (G : Setup) (α : Type) :
    Common.Layer (Start (gear K G)) (Threshold.Move.Reply (S := onBytes T K G)) α (Start (gear K G)) (Threshold.Move.Reply (S := layered (gear K G))) α where
  σ := (Party G → Bytes) × (ℕ → Bytes) × (Party G → List (Bytes × KeyInfo))
  Z := Own G
  V := Own.Ans G
  ν := laws Fun.law (laws Spot.law More.law)
  first x := do
    let pk ← each G.n fun j => (.ask (.inl (.ideal none j)) fun y => .ret (y.getD []) : Relayed K G Bytes)
    let v ← each G.n fun j => asMove K (.inl (.inl (.inr (.hash (cohort (G := G) (G.committee j)).raw))))
    pure (x, pk, fun ρ => (G.members ρ).min.elim [] fun j => List.ofFn (v j), fun _ => [])
  host
    | .oracle z, s => (·, s) <$> (back T s.1 s.2.1 z).via (asMove K)
    | .step i run x, s => do
      let o ← x.elim (pure ∘ .inl) fun b => .inr <$> ((order s.1 s.2.1 i (s.2.2 i) b).via (back T s.1 s.2.1)).via (asMove K)
      .ask (.inl (.step i run o)) fun y => .ret (y, s.1, s.2.1, update s.2.2 i (s.2.2 i ++ (y.bind fun z => z.1.stored.map (z.1.name, ·)).toList))
    | .corrupt i, s => .ask (.inl (.corrupt i)) fun y => .ret (y, s)
    | .ideal c j, s => .ask (.inl (.ideal c j)) fun y => .ret (y, s)
  last a _ := pure a
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
