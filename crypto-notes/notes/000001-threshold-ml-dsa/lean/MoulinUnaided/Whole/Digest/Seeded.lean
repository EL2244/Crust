import MoulinUnaided.Whole.Digest.Layer
/-! # Real nonces and digests: the CRS seed in the echo of "handed"

This module defines the layer in which nonces and digests are real, and the game built over a lower game with it. Each
party of the set S of old parties sends the echo of "handed" with the total of toss 2 as its `x`. The coordinator
lists one `x` for all parties of S, which tests that all entries are equal, and the test of echoes (C4) covers it. The
new party keeps `x`, which enters the digest at "stored" and the name of the stored share. Beyond the protocol, the
adversary reads the book and the view, and calls the free oracles of the game below. -/
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two Tab)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long σ I Q α : Type} {R : Q → Type}

/-- The two maps that carry the CRS seed. `total` reads the total of toss 2 from a digest, and `note` writes a seed as a
reply. -/
structure Says (G : Setup) (It : Type) where (total : Digest G → List ℕ) (note : List ℕ → It)
/-- The book of the layer below, together with the CRS seed `x` that each run of a new party has kept. -/
abbrev Book (G : Setup) (It : Type) := DigestLayer.Book G It × (ℕ → List ℕ)
variable [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  (A : Codes G It Pad Share Long) (B : Stack G It Pad Share Long σ R) (S : Says G It) (nb : ℕ) (b : Book G It) (v : View G It)
def Says.Ok : Prop := (∀ x, B.wave (S.note x) = none) ∧ ∀ m x y, B.near m y = B.near m (S.note x) → y = S.note x
/-- What the party of the run `y` holds after the replies `L`. A party of the set S of old parties keeps its hold with `L`
as its later replies; a new party gets a fresh hold with an entry of its kept seed, written as a reply, and its last
piece, ahead of `L`. -/
def holds (y : ℕ × Started G × Digest G × Hold G It) (L : List It) : Hold G It :=
  if y.2.1.seat ∈ y.2.1.task.old then { y.2.2.2 with after := past L }
  else ⟨false, y.2.2.1, y.2.2.2.rid, (some (S.note (b.2 y.1)), some (b.1.last y.1)) :: past L⟩
/-- The calls of the layer below, where `relay` also names the CRS seed `x` of the echo "handed". -/
inductive Turn (G : Setup) (It O : Type)
  | start (j : Party G) (t : Moulin.Engine.Task G) (name : Naming) | reply (c : ℕ) (r : Common G) (ns : Party G → Piece) (held : Fin 192 → Cell → Moulin.Fp)
  | gate (c : ℕ) | net (r : ℕ) (j : Party G) (x : It) | turn (c : ℕ) (x : It) | other (y : O)
  | relay (r : ℕ) (j : Party G) (l : List (It × Option Piece)) (g : Option Piece) (last : Piece) (x : List ℕ)
  | early (c : ℕ) (l : List (It × Option Piece)) (g : Option Piece)
/-- The same call without the seed `x`, as a call of the layer below. -/
def Turn.bare {O : Type} : Turn G It O → DigestLayer.Turn G It O
  | .start j t name => .start j t name | .reply c r ns held => .reply c r ns held | .gate c => .gate c | .net r j x => .net r j x
  | .turn c x => .turn c x | .other y => .other y | .relay r j l g last _ => .relay r j l g last | .early c l g => .early c l g
/-- The run that a call moves, and the first test that it meets. For `net` the echo at the party's present count of replies, if the party tests it,
checks the listed form of `x`, and the call meets no test when there is no such echo. For `relay` to a new party, the
test of "handed" expects the seed `x`. When no items arrived, the test is that of "weights" and it expects the empty
list. Other calls use the layer below. -/
def aim : Turn G It B.Other → Option (Aim G (chained G It Pad Share Long))
  | .net r j x => (b.1.through v r j).map fun y => let t := y.2.1.task; let L := v.items r j; ⟨y.1, j, t,
      ((later t j L.length).filter fun e => j ∈ testers t (.inr e)).elim .other fun e =>
        .test (.inr e) ((holds S b y L).chain A B) (B.listed x)⟩
  | .relay r j l g _ x => ((b.1.through v r j).filter (j ∉ ·.2.1.task.old)).map fun y => let L := v.items r j
      ⟨y.1, j, y.2.1.task, .test (.inr (if L = [] then .weights else .handed)) ((offered y L l g).chain A B)
        fun _ => if L = [] then [] else x⟩
  | x => b.1.aim A B v x.bare
/-- What the call has done, when the view went from `v` to `v'`, the party showed `o` and `N` is a new nonce. For `net`, a
call that starts a signing request either records the pad of the newest request or does nothing. For the echo "handed"
the value sent is the total read from the digest that S held at the final check. `relay` always stores the offered hold. Only when the party
showed an output and items had arrived does it also store the last piece and the seed `x` and send the echo "stored".
Otherwise it does nothing more. -/
def note (v' : View G It) (o : Option B.Out) (N : Piece) :
    Turn G It B.Other → Done (chained G It Pad Share Long) × Book G It
  | .net r j x => Prod.map id (·, b.2) <| (o.bind fun o => (b.1.through v r j).bind fun y => let L := v'.items r j
      if (B.wave x).isSome then some (if B.padded o then b.1.pad A B v'.waves.getLast? else (.nothing, b.1)) else
      (later y.2.1.task j L.length).map fun e =>
        b.1.echo A B j (.inr e) (holds S b y L) (if e = .handed then S.total y.2.2.2.d else B.said o) r L).getD (.nothing, b.1)
  | .relay r j l g last x => (b.1.through v r j).elim (.nothing, b) fun y => let L := v.items r j
    let b₁ := { b.1 with held := offered y L l g :: b.1.held }
    let b₂ : Book G It := ({ b₁ with last := Function.update b.1.last y.1 last }, Function.update b.2 y.1 x)
    if o.isSome ∧ L ≠ [] then Prod.map id (·, b₂.2)
      (b₂.1.echo A B j (.inr .stored) (holds S b₂ y (l.map (·.1) ++ L)) [] r (l.map (·.1) ++ L)) else (.nothing, b₁, b.2)
  | x => Prod.map id (·, b.2) (b.1.note A B v v' o N x.bare)

/-- The calls of the adversary to the layer. `pass` makes a call with a vector for the encryptions to one receiver, `book`
shows the book and the view, and `free` calls an oracle of the game below. -/
inductive Call (B : Stack G It Pad Share Long σ R) | pass (x : Turn G It B.Other) (off : Dealt) | book | free (x : Q)
/-- The reply to each call. `pass` returns what the party showed, the new book and what the call has done; `book` returns
the book and the view; `free` returns the answer of the oracle, or none. -/
abbrev Call.Reply : Call B → Type
  | .pass .. => (Option B.Out × Book G It) × Done (chained G It Pad Share Long) | .book => Book G It × View G It | .free x => Option (R x)
/-- How the layer answers a call, given the book. For `pass` it finds the deed of the call, lets the stack act on it,
draws a new nonce and records the result with `note`; it answers nothing when the call has no deed, and `free` answers
nothing when the oracle is not free. -/
def layer : (x : Call B) → Book G It → Coin.Prog Q R (x.Reply × Book G It)
  | .book, b => (fun v => ((b, v), b)) <$> B.look
  | .free x, b => if B.free x then (fun r => (some r, b)) <$> Coin.call x else pure (none, b)
  | .pass x off, b => do
    let v ← B.look
    let some y := b.1.deed A B nb v off x.bare | pure (((none, b), .nothing), b)
    let o ← B.act y; let v' ← B.look; let N ← Coin.unif Piece
    let z := note A B S b v v' o N x
    pure (((o, z.2), z.1), z.2)
variable (Λ : Game I R α) (B : Stack G It Pad Share Long Λ.σ R)
abbrev atop (last : α → Book G It × Λ.σ → Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool) : Game I (Call.Reply B) α where
  σ := Book G It × Λ.σ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first i := (fun y => (y.1, (.empty, fun _ => []), y.2)) <$> Λ.first i
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (layer A B S nb x s.1)).serve Λ.host s.2
  last := last
abbrev game : Game I (Call.Reply B) α := atop A S nb Λ B fun a s => (· || decide (s.1.1.Lost A B)) <$> Λ.last a s.2
/-- The network of this layer, whose queries are the calls `Turn`. `aim` reads the book and the view with one call, and
`go` sends one `pass`. -/
abbrev net {σ : Type} (B : Stack G It Pad Share Long σ R) : Net G (chained G It Pad Share Long) I (Call.Reply B) where
  Q := Turn G It B.Other
  μ := Unit
  R _ := Option B.Out × Book G It
  free x := match x with | .free y => B.free y | _ => false
  notes _ := ()
  ring := B.ring
  aim x _ := (fun y : Book G It × View G It => aim A B S y.1 y.2 x) <$> Coin.call Call.book
  go x off _ := (·, ()) <$> Coin.call (Call.pass x off)
/-- What the tests see of the state. `logged` finds an echo in the log of sent messages. `sealed` reads the vector dealt to
one receiver from the oldest matching echo of toss 1 of the party, and it gives zero when there is none. `refit`
recomputes the newest step on the given streams of honest pairs. It applies them to the final check when `n` names no online round. When `n` names one and a step is stored, it
applies them to that step and keeps the stored streams of the step for the other pairs. In the remaining case it leaves the state unchanged. -/
def sight {σ : Type} (B : Stack G It Pad Share Long σ R) : Sight (net (I := I) A S B) (Book G It × σ) where
  logged z i n d x := ∃ y ∈ z.2.1.1.sent, y.seat = i ∧ y.name = n ∧ y.hold.chain A B = d ∧ y.x = x
  sealed z d i j := (z.1.1.sent.reverse.find? fun y => y.seat = i ∧ y.name = .inl .one ∧ y.hold.chain A B = d).elim 0
    fun y => B.sealed z.2 y.hold.d i j
  refit _ t n π r := match n, π, r.2.1.1.step with
    | none, π, _ => let y := B.regate t.old (merge t π (Classical.arbitrary _)) r.2.2; ((some y.1, r.1.2), r.2.1, y.2)
    | some _, π, some (j, g, L) => let y := B.repad g L j (merge t π ((B.pads r.2.2 g L).getD (Classical.arbitrary _))) r.2.2
      ((some y.1, r.1.2), r.2.1, y.2)
    | _, _, _ => r

def Call.isOra {σ : Type} {B : Stack G It Pad Share Long σ R} : Call B → Bool | .free y => B.free y | _ => false
end MoulinUnaided.Whole.DigestLayer.Seeded
