import MoulinMajority.Sealed.OnBytes.Moves.Game
/-! # From the game on bytes with key runs to the process

The relay works as in `OnBytes/Relay`. It first reads the directory and the hashes of the committees, and then keeps the names and the public parts of the shares that parties store. It sets
the first two bytes of the hash of a task to the bytes of its two committees, under a private mask that the other 62 bytes fix. So it finds the committees of a pair key from that hash. It
finds the point that an input names by a choice, so its calls are counted and its work is not. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

variable (T : Site) (pk : Party G → Bytes) (cx : ℕ → Bytes)
/-- What a call names: a point or a further point that one call answers, or one stream of a run key, a dither, the wide integers or a late pad. -/
inductive Atom (G : Setup)
  | whole (x : Spot G) | stream (rk : Dig) (n : Labels G) (u : Use) (h : Bool) | dither (seed rid salt : Dig) (n : ℕ) (c : Fin 64) (j : Fin 8)
  | more (x : More G) | wide (key : Dig) (j : Fin 4) | pad (k rid : Dig) (n : Labels G) (h : Bool)
def Atom.input (top : Made → Bytes) : Atom G → Option Fun
  | whole x => T.input pk x
  | stream rk n u h => streamIn rk n u h
  | dither seed rid salt n c j => if n < 2 ^ 16 then some (ditherIn seed rid salt n c j) else none
  | more x => further pk cx top x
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
  | .half .., y | .source _, y => ((List.ofFn y)[·]?) | .context .., y => fun k => if k < 2 then none else (List.ofFn y)[k - 2]? | .coins .., y => ((List.ofFn y)[·]?) | .wide _, _ | .pad .., _ => fun _ => none
/-- The private oracles of the relay: a string for each input, a value for each point, and a mask for each string of 62 bytes. -/
abbrev Own (G : Setup) := (Fun ⊕ Spot G ⊕ More G) ⊕ (Fin 62 → Fin 256)
abbrev Own.Ans (G : Setup) : Own G → Type := Two (Two Fun.Ans (Two Spot.Ans More.Ans)) fun _ => Fin 2 → Fin 256
abbrev Broad (G : Setup) := Oracle G ⊕ Own G
abbrev Broad.Ans (G : Setup) : Broad G → Type := Two (Oracle.Ans G) (Own.Ans G)
abbrev Broads (G : Setup) := Prog (Broad G) (Broad.Ans G)
def below (z : Oracle G) : Broads G (Oracle.Ans G z) := .ask (.inl z) .ret
def string (f : Fun) : Broads G f.Ans := .ask (.inr (.inl (.inl f))) .ret
/-- The first two bytes for the name m under the mask g. -/
def Site.top (g : Fin 2 → Fin 256) (m : Made) : Bytes := [T.index m.old ^^^ g 0, T.index m.new ^^^ g 1]
def filled (f : Fun) (h : Bool) (y : ℕ → Twin) : Broads G f.Ans := (fun w => ofBytes f (nth (Stream.fill (fun k => bytesOf f w k) (modulus h)
  fun n => if h then (y n).2.val else (y n).1.val))) <$> string f
/-- The answer at an input that names an atom. -/
def Atom.answer (f : Fun) : Atom G → Broads G f.Ans
  | whole x => do let y ← below (.inl (.inr x)); (fun w => ofBytes f fun k => (fixesSpot x y k).getD (bytesOf f w k)) <$> string f
  | stream rk n u h => do filled f h (nth ((← below (.inl (.inr (.streams rk n)))) u))
  | dither seed rid salt n c j => (fun y => ofBytes f (nth (y j))) <$> below (.inl (.inr (.dither seed rid salt n c)))
  | more (.context parts ρ ρ') => do
    let low ← below (.inr (.context parts ρ ρ'))
    .ask (.inr (.inr low)) fun g => .ret (ofBytes f fun k => (T.top g ⟨List.ofFn low, ρ, ρ'⟩ ++ List.ofFn low).getD k 0)
  | more x => do let y ← below (.inr x); (fun w => ofBytes f fun k => (fixesMore x y k).getD (bytesOf f w k)) <$> string f
  | wide key j => (fun y => ofBytes f (nth (y j))) <$> below (.inr (.wide key))
  | pad k rid n h => do filled f h (nth (← below (.inr (.pad k rid n))))
/-- The last 62 bytes of the hash of a task in the input of a half. -/
def lowIn : Fun → Option (Fin 62 → Fin 256)
  | .prf _ s y => if s = label "pair" then some (block 62 ((((decodeParts y).getD []).getD 2 []).drop 2) 0) else none
  | _ => none
def back : (z : Octet G) → Broads G (Octet.Ans G z)
  | .inl z => below (.inl (.inl z))
  | .inr (.inl f) => do
    let g ← (lowIn f).elim (pure 0) fun low => .ask (.inr (.inr low)) .ret
    if h : ∃ a : Atom G, a.input T pk cx (T.top g) = some f then h.choose.answer T f else string f
  | .inr (.inr (.inl (.streams rk n))) => do
    let y ← below (.inl (.inr (.streams rk n)))
    .ask (.inr (.inl (.inr (.inl (.streams rk n))))) fun w => .ret fun u k =>
      (if (streamIn rk n u false).isSome then (w u k).1 else (y u k).1, if (streamIn rk n u true).isSome then (w u k).2 else (y u k).2)
  | .inr (.inr (.inl x)) => if (T.input pk x).isSome ∨ ∃ seed rid salt n c, n < 2 ^ 16 ∧ x = .dither seed rid salt n c then .ask (.inr (.inl (.inr (.inl x)))) .ret
    else below (.inl (.inr x))
  | .inr (.inr (.inr x)) => if (further pk cx (T.top 0) x).isSome ∨ (x matches .wide _) ∨ ∃ k rid n, x = .pad k rid n ∧ (inParts n).isSome then
      .ask (.inr (.inl (.inr (.inr x)))) .ret else below (.inr x)
variable (K : MoulinMajority.Kem)
abbrev Relayed (G : Setup) := Prog (Threshold.Move (RealKem.real K (wire G)) ⊕ Own G) (Two Threshold.Move.Reply (Own.Ans G))
def asMove : (z : Broad G) → Relayed K G (Broad.Ans G z) | .inl z => .ask (.inl (.oracle z)) .ret | .inr c => .ask (.inr c) .ret
abbrev Start (G : Setup) := (types G Unit).Pub × (Party G → Option (onBytes T K G).State)
/-- The relay. -/
def relay (G : Setup) (α : Type) : Common.Layer (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α
    ((types G Unit).Pub × (Party G → Option (RealKem.real K (wire G)).State)) (Threshold.Move.Reply (S := RealKem.real K (wire G))) α where
  σ := (Party G → Bytes) × (ℕ → Bytes) × (Party G → List (Bytes × KeyInfo))
  Z := Own G
  V := Own.Ans G
  ν := laws (laws Fun.law (laws Spot.law More.law)) fun _ => unif _
  first x := do
    let pk ← each G.n fun j => (.ask (.inl (.ideal none j)) fun y => .ret (y.getD []) : Relayed K G Bytes)
    let v ← each G.n fun j => asMove K (.inl (.inl (.inr (.hash (cohort (G := G) (G.committee j)).raw))))
    pure ((x.1, fun i => (x.2 i).map (·, [])), pk, fun ρ => (G.members ρ).min.elim [] fun j => List.ofFn (v j), fun _ => [])
  host
    | .oracle z, s => (·, s) <$> (back T s.1 s.2.1 z).via (asMove K)
    | .step i run x, s => do
      let o ← x.elim (pure ∘ .inl) fun b => .inr <$> ((order s.1 s.2.1 i (s.2.2 i) b).via (back T s.1 s.2.1)).via (asMove K)
      .ask (.inl (.step i run o)) fun y => .ret (y, s.1, s.2.1, update s.2.2 i (s.2.2 i ++ (y.bind fun z => z.1.stored.map (z.1.name, ·)).toList))
    | .corrupt i, s => .ask (.inl (.corrupt i)) fun y => .ret (y.map (·, []), s)
    | .ideal c j, s => .ask (.inl (.ideal c j)) fun y => .ret (y, s)
  last a _ := pure a
end MoulinMajority.Sealed.OnBytes.Moves.Making
