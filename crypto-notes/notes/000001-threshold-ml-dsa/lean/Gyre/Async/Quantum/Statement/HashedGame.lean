import Gyre.Async.Quantum.Statement.HashedActs
import Gyre.Async.Statement.Game.Digests
/-! # Hashed digests: the game

This module defines the game in which real digests stand for slices, leaves, key hashes, totals, nodes and vectors.
The game is the real game of Gyre.Async.Statement.Game.Digests, run with the acts of
Gyre.Async.Quantum.Statement.HashedActs.

One hash `h` gives every digest and every challenge. These are the rows that the specification lists for slices,
leaves, key hashes, totals, nodes and vectors, and for the calls deal, kings, check and prove.

The adversary may call `h` on any input. No host reads behind a digest. Gyre.Async.Quantum.Statement.Hashed lists what
stays ideal. -/
open Gyre.Async.Digests Gyre.Async.Game Common.Coin
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
/-- An input of the hash `h`. The inputs `leaf` and `list` are those of `Digs`. The inputs `deal`, `check` and `prove` are
call 0 of the three chains. The input `totals` is call 1 of rule D5, and `next` is call `k` of a chain. A header, a
DEAL and a session stand for their own digests, and their roots are numbers. -/
inductive In (A : Type)
  /-- The leaf input of `Digs` for the leaf `z` at `d`. -/
  | leaf (z : Leaf ℕ A) (d : ℕ)
  /-- The list input of `Digs` for the leaf `z`. -/
  | list (z : Leaf ℕ A)
  /-- Call 1 of rule D5. It hashes the head `d` of call 0 together with the roots `ro` of the totals. -/
  | totals (d : ℕ) (ro : List (List (Leaf ℕ A)))
  /-- A tree node over the two child digests `l` and `r`. -/
  | node (l r : ℕ)
  /-- A vector `e` under the name `x`. -/
  | vec (x : SaltName A) (e : List A × ℕ)
  /-- The kings call on the digest `dg`. -/
  | kings (dg : Digest ℕ A)
  /-- Call 0 of the dealing chain for member `i` in session `s`, on the header `H`. -/
  | deal (s : Sid ℕ A) (i : ℕ) (H : Header ℕ A)
  /-- Call 0 of the check chain. -/
  | check (s : Sid ℕ A) (st : Step) (j : ℕ) (D : Stmts ℕ A) (d : ℕ) (ts : List A)
  /-- Call 0 of the proof chain. -/
  | prove (s : Sid ℕ A) (ds : List (Stmts ℕ A)) (st : Step) (j : ℕ) (hs : List (List A × ℕ))
  /-- Call `k` of a chain. It hashes the head `d` of call `k - 1` together with the values `v`. -/
  | next (d k : ℕ) (v : List A)
variable {L : Type} [Field L] [Algebra Common.Fq L] (p : Game.Setup L) (u : Public) (H : Common.Bytes → Common.Out)
/-- An answer of `h`. It consists of a head of 64 bytes and the values that follow. -/
abbrev Ans (L : Type) := Fin (2 ^ 512) × V L
variable (h h' : In (V L) → Ans L) (τ τ' : Place (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
/-- Rules P1 and P2. Starting from the answer `y` of call `k - 1`, this makes one call for each two masked values. It
returns the last answer and stops when fewer than two values remain. -/
def link (y : Ans L) (k : ℕ) : List (V L) → Ans L
  | a :: b :: v => link (h (.next y.1 k [a, b])) (k + 1) v
  | _ => y
/-- The values of the calls of rules D5, K4 and K6. Every other place reads the streams and draws `τ`. -/
def calls : Place (V L) → V L
  | .deal s i n Hd => let y := h (.deal s i { Hd with roots := Hd.roots.take s.n, masked := [], shown := [] })
    (if n = 0 then y else link h (h (.totals y.1 (Hd.roots.drop s.n))) 2 Hd.masked).2
  | .kings dg => (h (.kings dg)).2
  | .check s st j _ pf => pf.dg.elim 0 fun dg => (link h (h (.check s st j dg.deal (h (.kings dg)).1 pf.ts)) 1 pf.masked).2
  | x => τ x
/-- The values of the calls of rule M2, where call 1 hashes U_0 to U_f. -/
def muls (x : MulCall (V L)) : V L := let y := h (.prove x.s x.ds x.st x.j x.pf.hashes)
  (if x.n = 0 then y else link h (h (.next y.1 1 x.pf.ts)) 2 x.pf.masked).2
/-- The digests. The hash `h'` serves hidden leaves and key hashes, and vectors between honest positions. The game takes
`h` for `h'`. -/
def digs : Digs ℕ (V L) := ⟨fun z d => ((if Hidden p z then h' else h) (.leaf z d)).1, fun z => (h (.list z)).1,
  fun a b => (h (.node a b)).1,
  fun s st j k e => ((if p.pair s j k then h' else h) (.vec (s, st, j, k) e)).1⟩
/-- This applies `Setup.params` to these calls. Each answer lies in the field of its session, and no entry of a proof is
veiled. -/
def params (circ : Circ Common.Fq (V L) ℕ) (strm : Sd L → ℕ → ℕ → ℕ → V L → Use → V L) : Ctx Common.Fq (V L) ℕ :=
  { ({ p with cor := fun _ => true } : Game.Setup L).params u (inField sidOf (calls h τ)) (inField (·.s) (muls h)) π circ strm with
    cor := p.cor }
/-- The context of the game. It is `params` on the circuit for the public value `u` and the hash `H`, with the streams
read from `τ`. -/
def game : Ctx Common.Fq (V L) ℕ := params p u h τ π (p.circuit u H) fun s b i l key v => τ (.stream s b i l key v)
/-- Rule R3 on the proof of a corrupt party. Each entry keeps only its digest. The proof may echo an honest prover's proof
but differ from the proof that the prover made; the game then keeps it as an empty proof, which never counts. -/
def shaped (σ : State ℕ (V L)) (s : Sd L) : Pay ℕ (V L) → Pay ℕ (V L) :=
  let bare (pf : Proof ℕ (V L)) : Proof ℕ (V L) := { pf with hashes := pf.hashes.map fun e => ([], e.2) }
  fun | .proof st pf => .proof st (bare pf)
      | .proofEcho st run j pf => .proofEcho st run j
          (if p.pair s j j then (if σ.Had (.proved s st run j pf) then pf else ⟨none, [], [], []⟩) else bare pf)
      | y => y
/-- The action that the adversary names. The adversary names a frame to send by its name. The game passes frames that the
adversary injects through `shaped`. For all other actions, `Setup.resolve` draws the keys and bytes. -/
def named (σ : State ℕ (V L)) : Act ℕ (V L) → Option (Act ℕ (V L))
  | .loc pid (.send s l y) => Digests.named p σ.procs (.loc pid (.send s l y))
  | .inject pid q (.frame fr) => some (.inject pid q (.frame { fr with pay := shaped p σ fr.sid fr.pay }))
  | a => p.resolve τ ς σ a
/-- One move of the game. It resolves the named action, applies `step`, and keeps the new state only if it satisfies
`Capped`. -/
def move (step : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))) (a : Act ℕ (V L)) (σ : State ℕ (V L)) :
    Option (State ℕ (V L)) := ((named p τ ς σ a).bind (step · σ)).filter fun σ' => p.Capped σ'
/-- The view of the adversary. It holds the messages and signatures. For each honest tree, it holds the digests at all
levels with the key hash, which hold the paths of the tree. For each honest dealing, it holds the totals with the
levels of their tree. -/
abbrev View (L : Type) := State ℕ (V L) × List (List ℕ × List (List (V L)))
/-- The view hides the keys, leaves, vectors, bytes and gives sent toward honest parties, as `Digests.cover` and
`Setup.hide` do. -/
def see (D : Digs ℕ (V L)) (c : Ctx Common.Fq (V L) ℕ) (σ : State ℕ (V L)) : View L :=
  (⟨[], σ.net.map fun y => if p.cor y.x.1 then y else { y with x := (y.x.1, match y.x.2 with
      | .frame fr => .frame { fr with pay := match fr.pay with
        | .mulVec st xs _ => .mulVec st (xs.map fun _ => 0) 0 | pay => shut pay }
      | .give s j _ => .give s j [] | m => m) }, σ.sigs⟩,
    σ.procs.flatMap fun x => x.mem.filterMap fun
      | .made s l (.deal Hd key item) => let r := c.mkRoot s (positionOf x s) Hd.prev Hd.N l key item
        some (levels D (Plan.lg s.m) (r.dropLast.map (leafDig D)) ++ r.getLast?.toList.map (D.leaf · 0), [])
      | .dealt s keys Hd => (x.joinedAt s).map fun y => let zs := totals c (c.weighs s y.1 Hd) s y.1 Hd.prev Hd.N keys y.2
        (levels D (Plan.lg s.m) (totalDigs D zs), zs.map (·.frag))
      | _ => none)
/-- A call of the adversary. The adversary calls a stream, `h` or the hash of FIPS 204, or it names an action with the
paths and totals that it tests. -/
inductive Call (A : Type)
  /-- A call of a stream of session `s`. -/
  | stream (s : Sid ℕ A) (b i l : ℕ) (key : A) (u : Use)
  /-- A call of `h` on any input. -/
  | hash (x : In A)
  /-- A call of the hash of FIPS 204 on bytes. -/
  | fips (x : Common.Bytes)
  /-- Names the action `a`, with `way` giving the paths and totals that it tests. -/
  | act (a : Act ℕ A) (way : Way A)
/-- The type of the reply to each kind of call. A named action gets a view, or none if the move fails. -/
abbrev Call.Reply : Call (V L) → Type
  | .stream .. => V L | .hash _ => Ans L | .fips _ => Common.Out | .act .. => Option (View L)
/-- An adversary. Given the public value, it runs a program of calls that ends in a forgery. -/
abbrev Adv (L : Type) [Field L] := Public → Prog (Call (V L)) Call.Reply Forgery
/-- The reply to one call, with the new state. Streams, `h` and `H` answer from their tables and leave the state
unchanged. An action runs `move` in `game`, with `h` in both digest roles. It then returns the view of the new state,
or none if the move fails, in which case the state stays as it was. -/
def reply : (x : Call (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L)
  | .stream s b i l key v, σ => (τ (.stream s b i l key v), σ)
  | .hash x, σ => (h x, σ)
  | .fips x, σ => (H x, σ)
  | .act a way, σ => let c := game p u H h τ π; let σ' := move p τ ς (step (digs p h h) c way) a σ
    (σ'.map (see p (digs p h h) c), σ'.getD σ)
/-- The value at 0 of a dealing. It is interpolated from the points of the first f + 1 members whose honest processes hold
points of the dealing. -/
def held (c : Ctx Common.Fq (V L) ℕ) (σ : State ℕ (V L)) (s : Sd L) (i : ℕ) (Hd : Header ℕ (V L)) (v : Val) : V L :=
  let at' (j : ℕ) := σ.procs.find? fun x => (x.joinedAt s).any (·.1 = j) && (x.ptsOn s i Hd).isSome
  c.I.interp ((s.members.filter fun j => (at' j).isSome).take (s.f + 1)) (fun j => (at' j).elim 0 (c.myPt · s i Hd v)) 0
/-- `Setup.keysIn`, with t read from the points of honest members. It gives each public key in use, with the encodings of
the messages that honest processes hold under a key with the same rho and t. -/
def keysIn (c : Ctx Common.Fq (V L) ℕ) (σ : State ℕ (V L)) : List (Key × List Common.Bytes) := (used σ).filterMap fun
  | (s, .pub, pub) =>
    let k := u.key (p.omegaOf (valsAt pub.vals .rho)) fun i => (p.scalars (c.stepVals .none s pub .pub (held c σ s))).getD i 0
    some (k, σ.procs.flatMap (·.mem.filterMap fun
      | .held (.msg s' _ m) => if (p.keyAt u s').rho = k.rho ∧ (p.keyAt u s').t = k.t then some (p.enc m) else none
      | _ => none))
  | _ => none
/-- Finite sets of streams and draws, of inputs of `h`, of names of bytes, and of pads (`PadName`). -/
abbrev Inputs (L : Type) := Finset (Place (V L)) × Finset (In (V L)) × Finset (SaltName (V L)) × Finset (PadName L)
/-- The game, with its tables drawn uniformly on the inputs `S`. The game draws the public value, then runs the adversary
against `reply`. The predicate `test` then judges the forgery against the keys from `keysIn`. -/
def real [Fintype L] (Ex : Rho → Mat) (S : Inputs L) (𝒜 : Adv L) (test : Test) : P Bool := do
  let u : Public := (← unif Com, ← unif (Omega → Rho), Ex)
  let τ := inField sidOf (table S.1 (← unif (S.1 → V L))); let h := table S.2.1 (← unif (S.2.1 → Ans L))
  let ς := bytes S.2.2.1 (← unif (S.2.2.1 → Fin (2 ^ 256))); let π := table S.2.2.2 (← unif (S.2.2.2 → V L))
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p u H h τ ς π x σ)) .init
  test (fun x => pure (H x)) (keysIn p u (game p u H h τ π) σ) f
end Gyre.Async.Hashed
