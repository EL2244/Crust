import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Layer
import MoulinMajority.Model.Bytes.ManyKeys
/-! # The reduction to the game with late names, and the two solvers of IND-CCA2

*The reduction* draws the seeds of all keys and runs the books of `ChosenMoves/Reduction`. A private value gives the coins of each ciphertext of an honest party. Toward an honest
receiver the secret in it is not used, and a call of the adversary for the half of a pair key under the secret that decapsulation gives meets the half that the books read.
Toward a corrupt receiver the books encapsulate under the listed key and read the half under that secret. Keys of two honest parties are never formed, and the seeds of corrupt
machines are only handed over.

*The solvers* run the honest machines around the adversary in the game of IND-CCA2 for many keys (`Model/Bytes/ManyKeys`). Nonces and seeds are
private values. A new ciphertext to an honest party is a challenge, a copy sends the same one again, and both ends read its secret from the list of
challenges. Toward a corrupt party a solver draws the coins itself and encapsulates under the listed key, also where it copies a key of the game. The first solver forms each pair key from the two secrets. In the second, a key of two honest parties is a private value, and the secret of a
challenge serves only where a corrupt party hands the challenge on as its own ciphertext. The second solver pays for this case: the
reduction gives such a ciphertext its true secret. Game 3 in the proof of Theorem B of proofs/resets-moulin-majority.md gives it a uniform one, and has one term. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type} (K : MoulinMajority.Kem) {W : Wire G}

abbrev Start' (W : Wire G) := (types G Unit).Pub × (Party G → Option (real K W).State)
/-- The input of the adversary, from that in the scheme with the ideal KEM, the public keys and the seeds of corrupt machines. -/
def dressed (pk : Party G → Bytes) (x : Party G → Dig) (y : Start W) : Start' K W := (y.1, fun i => (y.2 i).map (·, { seed := x i, pk := pk }))

/-! ## The reduction -/
/-- As in ChosenMoves/Reduction, but the private value for a ciphertext gives its coins. -/
def route' (x : Party G → Dig) : (z : Call G) → Shelf G → Prog (Move G ⊕ Cell G ⊕ Extra G) (Two Move.Reply (Two Cell.Ans Extra.Ans)) (z.Ans × Shelf G)
  | .inr (.inr (.sent i s t j)), u => .ask (.inr (.inr (.sent i s t j))) fun y => .ret (if j ∈ G.corrupt then pad (head y) else (encaps K (publicKeys K x j) (head y)).1, u)
  | z, u => route z u
/-- A call under the secret of a ciphertext to an honest party meets the half of a pair key, and the directory answers. All else is as in ChosenMoves/Reduction. -/
def front' (x : Party G → Dig) : (z : Threshold.Move (real K W)) → Books W × Dict G → Calls G (z.Reply × Books W × Dict G)
  | .oracle (.inr (.half k i j h)), s => if j ∉ G.corrupt ∧ k = decaps K (x j) (h.from i j) then .ask (.inr (.inr (.half i j h))) fun y => .ret (y, s)
      else .ask (.inr (.inr (.base (.half k i j h)))) fun y => .ret (y, s)
  | .oracle z, s => front (.oracle z) s
  | .step i run z, s => front (.step i run z) s
  | .corrupt _, s => pure (none, s)
  | .ideal c j, s => pure (if ∀ i ∈ c, i ∈ G.corrupt then some (publicKeys K x j) else none, s)
/-- The reduction draws the seeds of all keys. Its last step is fin. -/
def reduction (W : Wire G) (fin : α → Dict G → Calls G Win) :
    Common.Layer (Start' K W) (Threshold.Move.Reply (S := real K W)) α Unit (Move.Reply (G := G)) Win where
  σ := (Party G → Dig) × (Books W × Dict G) × Shelf G
  Z := Cell G ⊕ Extra G
  V := Two Cell.Ans Extra.Ans
  ν := laws Cell.law Extra.law
  first _ := do
    let x ← sample (unif (Party G → Dig))
    (fun r => (dressed K (publicKeys K x) x r.1.1, x, r.1.2, r.2)) <$> (first W).serve (route' K x) {}
  host z s := (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (front' K s.1 z s.2.1).serve (route' K s.1) s.2.2
  last a s := Prod.fst <$> (fin a s.2.1.2).serve (route' K s.1) s.2.2
/-- For forgeries, and for keys and shares. -/
def unlayer (W : Wire G) := reduction K W fun (f : Claim) d => d.last false f
def exposing (W : Wire G) := reduction K W fun (a : Guess G) d => (fun l => a.win (d.place false l)) <$> stores

/-! ## The solvers -/
/-- Each machine has its own key, and the game gives at most m challenges. -/
def kit (G : Setup) (m : ℕ) : Kit G := ⟨K, id, m⟩
/-- Private values: nonces and seeds of honest parties, and keys of honest pairs by their names. -/
inductive Own (G : Setup)
  | nonce (i : Party G) (s : Source) | seeds (i : Party G) (s : Source) (th : Dig) | key (h : Option (Handle G)) (p : Party G × Party G)
abbrev Own.Ans : Own G → Type | seeds .. => Fin 64 → Dig | _ => Dig
def Own.law : (x : Own G) → PMF x.Ans | nonce .. => unif _ | seeds .. => unif _ | key .. => unif _
abbrev Solving (G : Setup) := Prog (KemCall G ⊕ Oracle G ⊕ Own G) (Two KemCall.Reply (Two (Oracle.Ans G) Own.Ans))
def oracle (z : Oracle G) : Solving G (Oracle.Ans G z) := .ask (.inr (.inl z)) .ret
def mine (z : Own G) : Solving G z.Ans := .ask (.inr (.inr z)) .ret
/-- The spare keys toward corrupt machines, the seeds of corrupt machines, which no step of a solver reads, and the answers to calls of send so far. -/
structure Held (G : Setup) where
  (spare : Party G × Party G → Dig) (seed : Party G → Dig) (sent : List ((Party G × Source × Deal G × Party G) × Ct) := [])
variable (named : Bool) (s : Held G)
/-- The secret of a ciphertext to an honest party j, from the game or the list of its challenges. -/
def secretBy (j : Party G) (c : Ct) : Solving G Short :=
  .ask (.inl (.dec j (List.ofFn c))) fun y => .ret fun n => y.1.getD n 0
/-- The key of i toward j. If named holds, a key of two honest parties is a private value. -/
def Held.key (i j : Party G) : Option (Handle G) → Solving G Dig
  | none => if j ∈ G.corrupt then pure (s.spare (pairOf i j)) else mine (.key none (pairOf i j))
  | some h => if j ∈ G.corrupt then do
      let a ← oracle (.inr (.half h.1.2 i j h.bare)); let b ← oracle (.inr (.half (← secretBy i (h.from j i)) j i h.bare))
      pure fun k => a k ^^^ b k
    else if named then mine (.key (some h) (pairOf i j)) else do
    let a ← oracle (.inr (.half (← secretBy j (h.from i j)) i j h)); let b ← oracle (.inr (.half (← secretBy i (h.from j i)) j i h))
    pure fun k => a k ^^^ b k
/-- The answers to honest party i. A new ciphertext to an honest party is a challenge. -/
def Held.serve (i : Party G) : (x : Wish G) → Held G → Solving G (x.Ans × Held G)
  | .old _ (.nonce u), s => (·, s) <$> mine (.nonce i u)
  | .old _ (.seeds u th), s => (·, s) <$> mine (.seeds i u th)
  | .old κ x, s => do
    let l ← (peers i x).mapM fun j => (j, ·) <$> s.key named i j (κ j)
    (·, s) <$> (x.real i (fun j => (l.lookup j).getD 0) 0).via fun
      | .inl z => oracle (.inl (.inl z)) | .inr y => unspot i κ y <$> oracle (.inl (.inr (spot i κ y)))
  | .cts c, s => (·, s) <$> oracle (.inl (.inr (.hash (.part c.bytes))))
  | .send u t j, s => match s.sent.lookup (i, u, t, j) with
    | some c => pure (c, s)
    | none => (fun c => (c, { s with sent := ((i, u, t, j), c) :: s.sent })) <$>
      if j ∈ G.corrupt then pad <$> sample (unif Short)
      else .ask (.inl (.enc j)) fun y => .ret (y.elim 0 (asCt ·.1))
  | .context parts ρ ρ', s => (·, s) <$> oracle (.inr (.context parts ρ ρ'))
  | .flow j h rid out R, s => do
    let k ← s.key named i j h; let x := if out then (i, j) else (j, i)
    let rk ← oracle (.inl (.inr (.keyed k (.run rid (rising h R (pairOf i j))))))
    pure (update (← oracle (.inl (.inr (.streams rk (nums h R x.1 x.2))))) .online (← oracle (.inr (.pad k rid (marks h R x.1 x.2)))), s)
  | .wide u th, s => do (wideOf ·, s) <$> oracle (.inr (.wide (← oracle (.inr (.source ((← mine (.seeds i u th)) 0))))))
  | .cohort y ρ, s => (·, s) <$> oracle (.inr (.cohort y ρ))
/-- The solver runs the honest machines around the adversary, and says if it reaches the goal. -/
def solver (W : Wire G) (win : Goal (layered W) α) :
    Common.Layer (Start' K W) (Threshold.Move.Reply (S := real K W)) α (Party G → Bytes) (KemCall.Reply (G := G)) Bool where
  σ := (Party G → Bytes) × Log (layered W) × (Party G → Desk G) × Held G
  Z := Oracle G ⊕ Own G
  V := Two (Oracle.Ans G) Own.Ans
  ν := laws (Oracle.law G) Own.law
  first pk := do
    let k ← sample (unif (Party G × Party G → Dig)); let hedge ← sample (unif (Party G → Dig)); let x ← sample (unif (Party G → Dig))
    let pk j := if j ∈ G.corrupt then publicKeys K x j else pk j
    let shown (i : Party G) := if i ∈ G.corrupt then some ((fun j => k (pairOf i j), hedge i), {}) else none
    pure (dressed K pk x (([], ()), shown), pk, ⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}, { spare := k, seed := x })
  host
    | .oracle z, s => (·, s) <$> oracle z
    | .step i run x, s => if i ∉ G.corrupt ∧ (x.isLeft → ∀ t, ¬ s.2.1.Started i run t) then
        (fun y => (some (y.1.1, []), s.1, s.2.1.add (.step i run x y.1.1 []), update s.2.2.1 i y.1.2, y.2)) <$>
          ((s.2.2.1 i).step i W x).serve (Held.serve named i) s.2.2.2
      else pure (none, s)
    | .corrupt _, s => pure (none, s)
    | .ideal c j, s => pure (if ∀ i ∈ c, i ∈ G.corrupt then some (s.1 j) else none, s)
  last a s := (fun b => decide b) <$> (win a ⟨s.2.1, fun i => ((0, 0), s.2.2.1 i), {}⟩).via oracle
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
