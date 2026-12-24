import Gyre.Async.Statement.Game.DigestMaps
import Gyre.Async.Statement.Game.Simulator
/-! # The game with digests of hidden leaves and no key offset

The game of `Gyre.Async.Statement.Game.Run` shows each key and leaf of honest processes and hides a key by an offset.
This module states the game without that offset. Honest dealers deal the keys that they draw. Each stream between
honest positions reads H at k_l(0), as the specification says. A leaf is hidden if its dealer, its position and its
place are honest. A key hash is hidden if its dealer and its position are honest. The adversary sees the digest of a
hidden leaf or key hash but not its part k_l(h) or k_l(0). It sees no key and no leaf in a frame between honest
parties, and it sees no memory. The program `wrap` turns an adversary of this game into an adversary of the game of
`Gyre.Async.Statement.Game.Run` with the same counts of calls. The two games give a test the same probability except
when the matrix B1 does not bind. The reason is that the lemma that no frame to a corrupt party carries a hidden key
or leaf needs `Ctx.Good`, and `Ctx.Good` includes binding. So `Simulates` and `Unforgeable` carry over with that term
added once more. The module does not state `Holds` for this game.

What stays ideal. A digest holds every field of its leaf except a hidden part, so collisions and late preimages stay
explicit terms. An adversary can find a hidden leaf or key hash before its dealer deals, but it cannot name the digest
here until the dealing. That event stays the term q_H/|K|. The ideal parts listed in the headers of
`Gyre.Async.Statement.Game.Calls`, `Gyre.Async.Statement.Game.Fallback` and `Gyre.Async.Statement.Game.Run` still
stand, except those on the offset and on the tag. -/
open Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (xs : List (Proc ℕ (V L)))

/-- A leaf is hidden when its dealer and its position are honest, and its place is either honest or 0, the place of the
key hash. -/
def Hidden (lf : Leaf ℕ (V L)) : Prop := p.pair lf.sid lf.i lf.l ∧ (lf.h = 0 ∨ p.pair lf.sid lf.h lf.h)
/-- What a root shows of a leaf. A hidden leaf appears with its part set to 0, and any other leaf appears as it is. -/
def digest (lf : Leaf ℕ (V L)) : Leaf ℕ (V L) := if Hidden p lf then { lf with part := 0 } else lf
/-- The part k_l(h) of dealing b of the dealer at position i, if one of the processes `xs` has made that dealing. The
function interpolates the dealt keys over the points 0 to f and evaluates the result at h. -/
def partOf (lf : Leaf ℕ (V L)) : Option (V L) := xs.findSome? fun x =>
  ((x.dealtKeys lf.sid lf.b).filter fun _ => positionOf x lf.sid = lf.i).map fun ks =>
    nodes.interp (List.range (lf.sid.f + 1)) ((Ctx.keyOf ks lf.l).getD · 0) lf.h
/-- The leaf that a digest stands for. For a hidden leaf, the function puts in the dealer's part. If no process has made
that dealing yet, it gives the leaf toward position 0, which is never valid. A leaf that is not hidden stays as it is. -/
def behind (lf : Leaf ℕ (V L)) : Leaf ℕ (V L) :=
  if Hidden p lf then (partOf xs lf).elim { lf with l := 0 } fun a => { lf with part := a } else lf
/-- The number `p.tag` that stands for a DEAL's hash reads the statements of the DEAL only through the digests in their
roots. -/
def Blind : Prop := ∀ D, p.tag D = p.tag (onSts (digest p) D)
/-- An input of H with `g` applied to the leaves in its roots. The function changes the header of a dealing input, the
digest of a kings input and the proof of a check input. Every other input stays as it is. -/
def onPlace (g : Leaf ℕ (V L) → Leaf ℕ (V L)) : Place (V L) → Place (V L)
  | .deal s i n H => .deal s i n (onHd g H) | .kings dg => .kings (onDigest g dg)
  | .check s st j last pf => .check s st j last (onProof g pf) | x => x
/-- A call of the chain of rule M2 with `g` applied to the leaves in the roots of its statements and of its proof. -/
def onMul (g : Leaf ℕ (V L) → Leaf ℕ (V L)) (x : MulCall (V L)) : MulCall (V L) :=
  { x with ds := x.ds.map (onSts g), pf := onProof g x.pf }

/-- A frame's content without the keys and leaves that it carries. The function empties the key lists of a DEAL, an answer
and a complaint. In the leaf of a forward or help frame, it sets the part to 0 and empties the fragments. It also sets
to 0 the third field of a help frame. -/
def shut : Pay ℕ (V L) → Pay ℕ (V L)
  | .deal H _ item => .deal H [] item | .answer b D _ => .answer b D [] | .complaint i b _ => .complaint i b []
  | .forward i H lf => .forward i H { lf with part := 0, frag := [] }
  | .help i b _ lf => .help i b 0 { lf with part := 0, frag := [] } | y => y
/-- What the adversary sees of state `v`: its messages and signatures with digests in their roots, and with `shut` applied
to frames to honest parties. -/
def cover (v : State ℕ (V L)) : Seen L := (⟨[], v.net.map fun y => { y with x := (y.x.1, onMsg (digest p) (match y.x.2 with
    | .frame fr => if p.cor y.x.1 then .frame fr else .frame { fr with pay := shut fr.pay } | m => m)) },
  v.sigs.map fun y => { y with x := onSigned (digest p) y.x }⟩, [])
/-- The action of the game of `Gyre.Async.Statement.Game.Run` that an adversary's action names, when `xs` holds the
processes as `Setup.hide` shows them. A send names a frame that the process made with the same session, position and
frame name, and the result is none if the process made no such frame. In a good dealing, an injected message or a
read, the function replaces each digest by the leaf behind it. Other actions stay as they are. -/
def named : Act ℕ (V L) → Option (Act ℕ (V L))
  | .loc pid (.send s l y) => xs[pid]?.bind (·.mem.findSome? fun
      | .made s' l' y' => if s' = s ∧ l' = l ∧ y'.name = y.name then some (.loc pid (.send s l y')) else none
      | _ => none)
  | .loc pid (.deal (.good s i H)) => some (.loc pid (.deal (.good s i (onHd (behind p xs) H))))
  | .inject pid q m => some (.inject pid q (onMsg (behind p xs) m))
  | .read pid w e => some (.read pid w (onEntry (behind p xs) e))
  | a => some a
/-- At most f positions of the session's committee are corrupt. -/
def Few (s : Sd L) : Prop := (s.positions.filter fun h => (s.party h).any p.cor).length ≤ s.f
/-- The table with each offset set to 0. -/
def plain (τ : Place (V L) → V L) : Place (V L) → V L | .offset .. => 0 | x => τ x
/-- The answer of this game to a call. An action goes through `named`, and the adversary sees `cover` of the hidden state
that follows. A hash input and a call of the chain of rule M2 have their digests replaced by the leaves behind them. A
guess is true only when `Few` holds and `Right` holds. On a table with no offset, `Right` says that x is the drawn
k_l(h). -/
def reply (H : Bytes → Common.Out) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
    (step : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))) :
    (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L)
  | .old (.act a), σ => let σ' := (named p (p.hide σ).procs a).bind (p.move τ ς step · σ)
    (σ'.map fun σ' => cover p (p.hide σ'), σ'.getD σ)
  | .old (.hash x), σ => p.reply H τ υ ς step (.old (.hash (onPlace (behind p σ.procs) x))) σ
  | .old (.guess s b i l h x), σ => (decide (Few p s ∧ p.Right τ s b i l h x), σ)
  | .mul x, σ => (υ (onMul (behind p σ.procs) x), σ)
  | x, σ => p.reply H τ υ ς step x σ
variable [Fintype L] (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
/-- `Game.Setup.real` on a table with no offset, with the answers of `reply`. -/
def real (test : Test) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := plain (inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p H τ υ ς (c.step .none) x σ)) .init
  test (fun x => pure (H x)) (p.keysIn u c σ) f

/-- One call of this game, answered by at most one call of the same kind to the game of `Gyre.Async.Statement.Game.Run`.
Here `xs` holds the processes of the last view. An action that names nothing gets no answer and makes no call. A guess
outside `Few` gets false and makes no call. -/
def relay : (x : Call₂ (V L)) → List (Proc ℕ (V L)) → Coin.Prog (Call₂ (V L)) Call₂.Reply (x.Reply × List (Proc ℕ (V L)))
  | .old (.act a), xs => (named p xs a).elim (.ret (none, xs)) fun a =>
      .ask (.old (.act a)) fun v => .ret (v.map (cover p ·.1), v.elim xs (·.1.procs))
  | .old (.hash x), xs => .ask (.old (.hash (onPlace (behind p xs) x))) fun r => .ret (r, xs)
  | .old (.guess s b i l h x), xs =>
      if Few p s then .ask (.old (.guess s b i l h x)) fun r => .ret (r, xs) else .ret (false, xs)
  | .mul x, xs => .ask (.mul (onMul (behind p xs) x)) fun r => .ret (r, xs)
  | x, xs => .ask x fun r => .ret (r, xs)
/-- The adversary of the game of `Gyre.Async.Statement.Game.Run` that runs an adversary of this game and answers its calls
by `relay`, starting from an empty list of processes. -/
def wrap : Adv L := fun u => Prod.fst <$> (𝒜 u).serve (relay p) []

variable (L)
/-- `wrap` keeps the bounds on call counts. Take setups with `p.Ok` and `Blind p`, any `H` and `Ex`, and either the
forgery test or a test `D` of the adversary's output. For large enough `S`, the test's probability here and in the
game with offsets under `wrap` differ by at most `unbound`. -/
def Carries : Prop := ∀ (p : Game.Setup L) (𝒜 : Adv L), p.Ok → Blind p →
  (∀ q a, Bounded 𝒜 q a → Bounded (wrap p 𝒜) q a) ∧
  ∀ H Ex (test : Test), (test = forged ∨ ∃ D : Forgery → Bool, test = fun _ _ f => pure (D f)) →
    ∀ᶠ S in Filter.atTop, |Coin.Pr (real p H Ex S 𝒜 test) - Coin.Pr (p.real H Ex S (wrap p 𝒜) test)| ≤ unbound
/-- For each setup, `H`, `Ex` and adversary, the probability of a forgery in this game takes one fixed value on all large
enough input sets `S`. -/
def Settles : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L), ∃ x, ∀ᶠ S in Filter.atTop,
  Coin.Pr (real p H Ex S 𝒜 forged) = x
/-- This is the simulator claim for this game. Take a bounded adversary and a test `D` of its output. For large `S`, the
probability of `D` here, less `unbound` and the cost of `wrap p 𝒜`, is at most the probability of `D` on the output of
the simulator `p.sim` run on `wrap p 𝒜`. -/
def Simulates : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a i : ℕ) (D : Forgery → Bool), p.Ok → Blind p →
  Bounded 𝒜 q a → ∀ᶠ S in Filter.atTop,
    Coin.Pr (real p H Ex S 𝒜 fun _ _ f => pure (D f)) - unbound -
           p.cost H Ex S (wrap p 𝒜) (fun _ _ f => pure (D f)) q a ≤
           PrH H (keyed (fun _ _ _ r => pure (D r.1)) Ex (routed Ex (p.sim H S (wrap p 𝒜)) i))
/-- This is claim U for this game. For a bounded adversary and large `S`, the forgery probability, less `unbound` and the
cost of `wrap p 𝒜`, is at most `p.bound` for `wrap p 𝒜`. The remarks of `Game.Unforgeable` on assumed terms and counts
apply here. The term q_H/|K| is also assumed; it covers a hidden leaf or key hash found before its dealing. -/
def Unforgeable : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a : ℕ), p.Ok → Blind p →
  Bounded 𝒜 q a → ∀ᶠ S in Filter.atTop,
    Coin.Pr (real p H Ex S 𝒜 forged) - unbound - p.cost H Ex S (wrap p 𝒜) forged q a ≤
           p.bound H Ex S (wrap p 𝒜)
end Gyre.Async.Digests
