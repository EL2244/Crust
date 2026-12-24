import MoulinMajority.Sealed.OnBytes.ChosenMoves.Game
/-! # From the game on bytes with chosen keys and resharing to the process

The relay works as in `OnBytes/Moves/Relay`. It first reads the directory, and then keeps the names, the public parts and the bytes of committees of the shares that parties store. It sets the first two bytes of
the hash of a committee to the byte of the one committee that the input lists, and those of the hash of a task to the bytes of its two committees, each under a private mask that the other 62 bytes fix. It reads the
committees of a task through the masks of the two hashes in it. It finds the point that an input names by a choice, and it tests the keys that the adversary lists. Its calls are counted and its work is not. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- A byte that the proof gives to each committee. -/
structure Site where (index : ℕ → Fin 256)
variable (T : Site) (pk : Party G → Bytes)
/-- What a call names: a point or a further point that one call answers, or one stream of a run key, a dither, the wide integers or a late pad. -/
inductive Atom (G : Setup)
  | whole (x : Spot G) | stream (rk : Dig) (n : Labels G) (u : Use) (h : Bool) | dither (seed rid salt : Dig) (n : ℕ) (c : Fin 64) (j : Fin 8)
  | more (x : More G) | wide (key : Dig) (j : Fin 4) | pad (k rid : Dig) (n : Labels G) (h : Bool)
def Atom.input (top : Made → Bytes) : Atom G → Option Fun
  | whole x => Making.input pk x
  | stream rk n u h => streamIn rk n u h
  | dither seed rid salt n c j => if n < 2 ^ 16 then some (ditherIn seed rid salt n c j) else none
  | more x => further pk top x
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
  | .half .., y | .source _, y => ((List.ofFn y)[·]?) | .context .., y | .cohort .., y => fun k => if k < 2 then none else (List.ofFn y)[k - 2]? | .coins .., y => ((List.ofFn y)[·]?) | .wide _, _ | .pad .., _ => fun _ => none
/-- The private oracles of the relay: a string for each input, a value for each point, and two masks for each string of 62 bytes, for hashes of committees and of tasks. -/
abbrev Own (G : Setup) := (Fun ⊕ Spot G ⊕ More G) ⊕ Bool × Rear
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
    .ask (.inr (.inr (false, low))) fun g => .ret (ofBytes f fun k => (T.top g ⟨List.ofFn low, 0, ρ, ρ'⟩ ++ List.ofFn low).getD k 0)
  | more (.cohort y ρ) => do
    let low ← below (.inr (.cohort y ρ))
    .ask (.inr (.inr (true, low))) fun g => .ret (ofBytes f fun k => (T.top g ⟨List.ofFn low, 0, ρ, ρ⟩ ++ List.ofFn low).getD k 0)
  | more x => do let y ← below (.inr x); (fun w => ofBytes f fun k => (fixesMore x y k).getD (bytesOf f w k)) <$> string f
  | wide key j => (fun y => ofBytes f (nth (y j))) <$> below (.inr (.wide key))
  | pad k rid n h => do filled f h (nth (← below (.inr (.pad k rid n))))
def rear (y : Bytes) : Rear := block 62 (y.drop 2) 0
/-- The masks that the parts of a task call for. -/
def cellsOf (parts : List Bytes) : List (Bool × Rear) := [(true, rear (parts.getD 3 [])), (true, rear (parts.getD 6 []))]
/-- The masks that tell the committees of an input: of the hash in a half, and of the hashes in a task. -/
def cellsIn : Fun → List (Bool × Rear)
  | .prf _ s y => let l := (decodeParts y).getD []
    if s = label "pair" then [(decide ((l.getD 0 []).length = 1), rear (l.getD 2 []))] else if s = label "sealed coins" then cellsOf ((decodeParts (l.getD 0 [])).getD []) else []
  | .hash y => let l := (decodeParts y).getD []; if l.headD [] = label "task" then cellsOf l.tail else []
  | _ => []
/-- The first bytes of names under the masks at these cells. -/
def tops (l : List (Bool × Rear)) : Broads G (Made → Bytes) :=
  (fun v m => T.top (((l.zip v).lookup (decide (m.old = m.new), block 62 m.cx 0)).getD 0) m) <$> l.mapM fun c => .ask (.inr (.inr c)) .ret
def back : (z : Octet G) → Broads G (Octet.Ans G z)
  | .inl z => below (.inl (.inl z))
  | .inr (.inl f) => do
    let top ← tops T (cellsIn f)
    if h : ∃ a : Atom G, a.input pk top = some f then h.choose.answer T f else string f
  | .inr (.inr (.inl (.streams rk n))) => do
    let y ← below (.inl (.inr (.streams rk n)))
    .ask (.inr (.inl (.inr (.inl (.streams rk n))))) fun w => .ret fun u k =>
      (if (streamIn rk n u false).isSome then (w u k).1 else (y u k).1, if (streamIn rk n u true).isSome then (w u k).2 else (y u k).2)
  | .inr (.inr (.inl x)) => if (input pk x).isSome ∨ ∃ seed rid salt n c, n < 2 ^ 16 ∧ x = .dither seed rid salt n c then .ask (.inr (.inl (.inr (.inl x)))) .ret
    else below (.inl (.inr x))
  | .inr (.inr (.inr x)) => do
    let top ← tops T (match x with | .coins _ d .. => cellsOf d.parts | .context parts .. => cellsOf parts | _ => [])
    if (further pk top x).isSome ∨ (x matches .wide _) ∨ ∃ k rid n, x = .pad k rid n ∧ (inParts n).isSome then .ask (.inr (.inl (.inr (.inr x)))) .ret else below (.inr x)
variable (K : MoulinMajority.Kem)
abbrev Relayed (G : Setup) := Prog (Threshold.Move (RealKem.real K (wire K G)) ⊕ Own G) (Two Threshold.Move.Reply (Own.Ans G))
def asMove : (z : Broad G) → Relayed K G (Broad.Ans G z) | .inl z => .ask (.inl (.oracle z)) .ret | .inr c => .ask (.inr c) .ret
abbrev Start (G : Setup) := (types G Unit).Pub × (Party G → Option (onBytes K G).State)
/-- The relay. -/
def relay (G : Setup) (α : Type) : Common.Layer (Start K G) (Threshold.Move.Reply (S := onBytes K G)) α
    ((types G Unit).Pub × (Party G → Option (RealKem.real K (wire K G)).State)) (Threshold.Move.Reply (S := RealKem.real K (wire K G))) α where
  σ := (Party G → Bytes) × (Party G → Kept)
  Z := Own G
  V := Own.Ans G
  ν := laws (laws Fun.law (laws Spot.law More.law)) fun _ => unif _
  first x := (fun pk => ((x.1, fun i => (x.2 i).map (·, [], [])), pk, fun _ => [])) <$>
    each G.n fun j => (.ask (.inl (.ideal none j)) fun y => .ret (y.getD []) : Relayed K G Bytes)
  host
    | .oracle z, s => (·, s) <$> (back T s.1 z).via (asMove K)
    | .step i run x, s => do
      let o ← x.elim (pure ∘ .inl) fun b => .inr <$> ((order s.1 K i (s.2 i) b).via (back T s.1)).via (asMove K)
      .ask (.inl (.step i run o)) fun y => .ret (y, s.1, update s.2 i (y.elim (s.2 i) fun z => (s.2 i).after z.1))
    | .corrupt i, s => .ask (.inl (.corrupt i)) fun y => .ret (y.map (·, [], []), s)
    | .ideal c j, s => .ask (.inl (.ideal c j)) fun y => .ret (y, s)
  last a _ := pure a
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
