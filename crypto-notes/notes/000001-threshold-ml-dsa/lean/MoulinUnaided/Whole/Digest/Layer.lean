import MoulinUnaided.Whole.Digest.Chain
import MoulinUnaided.Whole.Pairwise.Layer
/-! # Real nonces and digests over the protocol
This module defines a layer that puts real nonces and real digests over an underlying game with ideal ones. It also
defines the book that the layer keeps, the net on the layer, and the claims about them. Each run draws a nonce
uniformly. The coordinator lists nonces by their values, and the layer writes the nonces and the sid into the replies
that it passes on. What is ideal comes from the underlying game. Beyond the protocol, the coordinator chooses a number
for each committee and names the image of a stored share at each start, and each committee enters the sid as a pair
with its number. -/
open Common.Coin Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise
open _root_.Common (ofCoins Two Tab)
open _root_.Common (Game Layer Nothing onBelow)
variable {G : Setup} {It Pad Share Long σ I Q α : Type} {R : Q → Type}

/-- A step of the underlying game. It is a start, a reply, the final check, a message on the network, a relay, a step of a
signing request, or another call. -/
inductive Deed (G : Setup) (It O : Type)
  | start (j : Party G) (t : Engine.Task G) | reply (c : ℕ) (r : Common G) (held : Fin 192 → Cell → Fp) (off : Dealt)
  | gate (c : ℕ) (sid : Piece) | net (r : ℕ) (j : Party G) (x : It) | relay (r : ℕ) (j : Party G) (L : List It)
  | turn (c : ℕ) (x : It) | other (y : O)
/-- What the underlying game shows. It shows each run's party, digest and echo before the final check. It shows the
replies after each final check by the number of that check and by party. It shows each signing request's party, the
number of its final check, and its replies. -/
structure View (G : Setup) (It : Type) where
  (runs : List (Party G × Digest G × Option Echo)) (items : ℕ → Party G → List It) (waves : List (Party G × ℕ × List It))
/-- A value for each ordered pair of parties. -/
abbrev Pairs (G : Setup) (V : Type) := Party G → Party G → V
/-- The interface of the underlying game. `act` makes a step and returns what the party shows if the step goes on, `look`
returns the view, and the other fields read outputs, items, tasks and stored shares, or read and change the state. -/
structure Stack (G : Setup) (It Pad Share Long σ : Type) {Q : Type} (R : Q → Type) where
  (Out Other : Type) (free : Q → Bool) (act : Deed G It Other → Prog Q R (Option Out)) (look : Prog Q R (View G It))
  (said : Out → List ℕ) (padded : Out → Bool) (near : ℕ → It → It) (wave : It → Option (List ℕ × Common.Bytes))
  (listed : It → Party G → List ℕ) (len : Engine.Task G → ℕ) (made : List (Engine.Task G) → ℕ → List It → ℕ) (ring : ℕ → ℕ) (key : ℕ → Common.Bytes)
  (sealed : σ → Digest G → Party G → Party G → Dealt) (regate : Finset (Party G) → Pairs G (Pad × Share) → σ → Out × σ)
  (pads : σ → ℕ → List It → Option (Pairs G Long)) (repad : ℕ → List It → Party G → Pairs G Long → σ → Out × σ)
variable [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  (A : Codes G It Pad Share Long) (B : Stack G It Pad Share Long σ R) (nb : ℕ)

/-- The task `t` is a resharing. -/
def Reshares (t : Engine.Task G) : Prop := t.kind matches .hand ..
/-- The number of the stored share that the task `t` uses, for a batch or a resharing. Key generation has none. -/
def number (t : Engine.Task G) : Option ℕ := match t.kind with | .make _ => none | .batch _ _ no _ | .hand _ _ no _ => some no
/-- What the coordinator names at a start: the name of the stored share, its image, a number for the task's committee, and
a number for the new committee. -/
abbrev Naming := Piece × Piece × ℕ × ℕ
/-- The task `t` as the coordinator names it in `name`. Each committee enters as a pair with the number that the
coordinator chose for it, and a resharing also carries the key bytes of its stored share's number. -/
def named (t : Engine.Task G) (name : Naming) : Named ℕ := let S := (t.old.sort (· ≤ ·)).map G.point; let z := name.2.2
  match t.kind with
  | .make ρ => ⟨1, 0, ρ.pair z.1, S, none, none⟩
  | .batch _ home _ K => ⟨2, K, home.pair z.1, S, name.1, none⟩
  | .hand _ home no ρ => ⟨3, 0, home.pair z.1, S, name.1, some (ρ.pair z.2, B.key no, name.2.1)⟩
/-- The parties in the order of the list of nonces: first the old parties, then the new ones, each in increasing order. -/
def parties (t : Engine.Task G) : List (Party G) := t.old.sort (· ≤ ·) ++ (t.new \ t.old).sort (· ≤ ·)
/-- The sid `D` as twelve digits in base P, which the reply of round 1 carries to the underlying game. -/
def digits (D : Piece) : List Fp := List.ofFn fun i : Fin 12 => (D.val / Moulin.P ^ i.val : ℕ)
/-- The name that the underlying game reads from the digest d. It reads the values of the oldest reply in the digest,
which is the reply of round 1, as a number in base P. It is 0 if there is no reply. -/
def sidOf (d : Digest G) : Piece := d.2.getLast?.elim 0 fun r => (Nat.ofDigits Moulin.P (r.body.vals.map ZMod.val) : ℕ)
/-- The value F that the hash reads for part number `n` of a run on the task `t`, counted from 0. It clears the handle of
a reply. -/
def near (t : Engine.Task G) (n : ℕ) : Part G It → Part G It
  | .inl r => .inl { r.near t n with handle := 0 } | .inr x => .inr (x.map (B.near (n - B.len t - 1)))
/-- A premise on the codes. At each place of a resharing, the values F and F' fix the part, and the attempts and the
message of an item that starts a signing request fix that item. -/
def Splits : Prop := (∀ t name n x y, Reshares t → near B t n x = near B t n y →
    A.rest (named B t name) n x = A.rest (named B t name) n y → x = y) ∧
  ∀ x y, (B.wave x).isSome → B.wave x = B.wave y → x = y
/-- Part number `n` of a run on the task `t`, named `s`. The part starts a signing request, or it enters a resharing as F
with a value for F', or else it enters whole. The value for F' is the one that the coordinator named, or else the hash
of F'. -/
def link (s : Named ℕ) (t : Engine.Task G) (n : ℕ) (x : Part G It × Option Piece) : Link G It :=
  match x.1.getRight?.join.bind B.wave with
  | some y => .wave y.1 y.2
  | none => if Reshares t then .split (near B t n x.1) (x.2.getD (A.of (.rest (A.rest s n x.1)))) else .view x.1
/-- The parts of a list in order. Each part is numbered by the count of parts after it. -/
def links (s : Named ℕ) (t : Engine.Task G) : List (Part G It × Option Piece) → List (Link G It)
  | [] => [] | x :: l => link A B s t l.length x :: links s t l
/-- The value F' of each part, as the hash reads it. Each part is numbered by the count of parts after it. -/
def rests (s : Named ℕ) : List (Part G It × Option Piece) → List Hashed | [] => [] | x :: l => .rest (A.rest s l.length x.1) :: rests s l
/-- The reply `r` as the protocol has it, with its handle cleared. The reply of round 1 holds the values of the nonces
from `ρ` in place of the sid. -/
def valued (t : Engine.Task G) (ρ : Sid) (first : Prop) (r : Common G) : Part G It := .inl { r with
  handle := 0, body.vals := if first then [] else r.body.vals
  nonces := fun j => .inr (if first then (((parties t).zip ρ.2).lookup j).elim 0 ZMod.val else 0) }
/-- The replies of a digest as parts. Each part carries the handle of its reply as its value for F', unless `old` marks an
old party. -/
def before (t : Engine.Task G) (ρ : Sid) (old : Bool) : List (Common G) → List (Part G It × Option Piece)
  | [] => [] | r :: l => (valued t ρ (l = []) r, if old then none else some r.handle) :: before t ρ old l
/-- What a party holds: its digest in the underlying game, the sid, and the replies from the reply to the echo of the
final check on. `old` marks a party of the set S of old parties. -/
structure Hold (G : Setup) (It : Type) where (old : Bool) (d : Digest G) (rid : Sid) (after : List (Option It × Option Piece))
/-- All parts of what a party holds: the replies after the final check, then the replies of its digest. -/
def Hold.parts (a : Hold G It) : List (Part G It × Option Piece) := a.after.map (Prod.map .inr id) ++ before a.d.1 a.rid a.old a.d.2
/-- The chain of what a party holds: the sid and the list of its parts. -/
def Hold.chain (a : Hold G It) : Chain G It := (a.rid, links A B a.rid.1 a.d.1 a.parts)
/-- The underlying test of echoes accepts `a'` for `a`. If both are old parties, their digests must be equal; otherwise
their tasks, their values F and their handles must be equal. In both cases their replies after the final check must agree. -/
def Hold.Same (a a' : Hold G It) : Prop :=
  (if a.old ∧ a'.old then a.d = a'.d else a.d.near = a'.d.near) ∧ a.after.map (·.1) = a'.after.map (·.1)
/-- The replies `L`, with the empty reply to the echo of the final check at the end. -/
def past (L : List It) : List (Option It × Option Piece) := L.map (some ·, none) ++ [(none, none)]
/-- The echo that party `j` sends after `n` replies that follow the reply to the echo of the final check. A new party
sends only the echo "stored", and its count leaves out the reply to the echo "handed". -/
def later (t : Engine.Task G) (j : Party G) (n : ℕ) : Option Echoed := if j ∉ t.old then (if n = 7 then some .stored else none) else
  match t.kind, n with
  | .make _, 2 | .hand .., 2 => some .omega1 | .make _, 3 | .hand .., 3 => some .omega2
  | .make _, 5 => some .t1 | .make _, 6 => some .t2 | .make _, 7 => some .stored
  | .batch .., 1 => some .key1 | .batch .., 2 => some .key2
  | .hand .., 4 => some .weights | .hand .., 5 => some .tie1 | .hand .., 6 => some .tie2 | .hand .., 7 => some .handed
  | _, _ => none

/-- A run in the book: its party, its task, the named task, and its nonce. -/
structure Started (G : Setup) where (seat : Party G) (task : Engine.Task G) (named : Named ℕ) (nonce : Piece)
/-- An echo in the book: the party, the echo's name, what the party holds, and the value x that it sent. -/
structure Told (G : Setup) (It : Type) where (seat : Party G) (name : Title) (hold : Hold G It) (x : List ℕ)
/-- The public log of the layer. It keeps each run, each run's sid, the runs that passed the echo of toss 1, the value for
F' in the reply to the echo "handed", the listed nonces that no run had drawn, and what S held at each final check. It
also keeps each stored share with its party and the chain that names it, the echoes sent, the chains held after a reply before the final check, at a later echo
or at a relay that makes a step, and the
newest step under a pad. -/
structure Book (G : Setup) (It : Type) where
  (runs : List (Started G)) (rid : ℕ → Option Sid) (met : List ℕ) (last : ℕ → Piece) (listed : List (Party G × Piece))
  (gates : List (Hold G It)) (names : List (Party G × ℕ × Hold G It)) (sent : List (Told G It)) (held : List (Hold G It))
  (step : Option (Party G × ℕ × List It))
/-- The empty book. -/
def Book.empty : Book G It := ⟨[], fun _ => none, [], 0, [], [], [], [], [], none⟩
variable (b : Book G It) (v : View G It)
/-- The number of the run that drew the nonce `N` at party `j`, or else the value of `N`. -/
def Book.write (j : Party G) (N : Piece) : ℕ ⊕ ℕ := (b.runs.findIdx? fun y => y.seat = j ∧ y.nonce = N).elim (.inr N.val) .inl
/-- A flag that counts as a win for the adversary. It is raised if two runs at one party drew the same nonce, if a run
drew a nonce that was listed before, if two held chains are equal where the underlying test of echoes would tell them
apart, or if two stored shares with different numbers have equal digests. -/
def Book.Lost : Prop := ¬ (b.runs.map fun y => (y.seat, y.nonce)).Nodup ∨ (∃ y ∈ b.runs, (y.seat, y.nonce) ∈ b.listed) ∨
  (∃ a ∈ b.held, ∃ a' ∈ b.held, a.chain A B = a'.chain A B ∧ ¬ a.Same a') ∨
  ∃ y ∈ b.names, ∃ z ∈ b.names, A.digest (y.2.2.chain A B) = A.digest (z.2.2.chain A B) ∧ y.2.1 ≠ z.2.1
/-- Run `c` with its digest and echo in the underlying game. It is defined only if the view `v` shows the run at the same
party and task. -/
def Book.sees (c : ℕ) : Option (Started G × Digest G × Option Echo) :=
  b.runs[c]?.bind fun y => (v.runs[c]?.filter fun z => z.1 = y.seat ∧ z.2.1.1 = y.task).map (y, ·.2)
/-- The first run of party j whose sid is the sid of final check number r, with what S held at that check. The run must be
in the view and must have passed the echo of toss 1. A new party never passes the final check itself, so only the sid
ties its run to the check. -/
def Book.through (r : ℕ) (j : Party G) : Option (ℕ × Started G × Digest G × Hold G It) := b.gates[r]?.bind fun g =>
  ((List.range b.runs.length).find? fun c => b.rid c = some g.rid ∧ ∃ y ∈ b.runs[c]?, y.seat = j).bind fun c =>
    ((b.sees v c).filter fun _ => c ∈ b.met).map fun y => (c, y.1, y.2.1, g)
/-- What the party of `y` holds after the replies `L`. A new party also holds the reply to the echo "handed" with its
value for F'. -/
def Book.holds (y : ℕ × Started G × Digest G × Hold G It) (L : List It) : Hold G It :=
  if y.2.1.seat ∈ y.2.1.task.old then { y.2.2.2 with after := past L }
  else ⟨false, y.2.2.1, y.2.2.2.rid, (none, some (b.last y.1)) :: past L⟩

/-- A call of the adversary to the layer. A start comes with what the coordinator names, and a reply comes with the values
of the nonces. A relay gives a new party replies after the final check, with values for F' that the coordinator may
name. It makes a step in the underlying game only if the coordinator names no values of its own. The call early gives
a new party such replies while no old party has passed the final check on the run's sid. It only runs the test of
echoes on the echo weights and never makes a step in the underlying game. -/
inductive Turn (G : Setup) (It O : Type)
  | start (j : Party G) (t : Engine.Task G) (name : Naming) | reply (c : ℕ) (r : Common G) (ns : Party G → Piece) (held : Fin 192 → Cell → Fp)
  | gate (c : ℕ) | net (r : ℕ) (j : Party G) (x : It) | turn (c : ℕ) (x : It) | other (y : O)
  | relay (r : ℕ) (j : Party G) (l : List (It × Option Piece)) (g : Option Piece) (last : Piece)
  | early (c : ℕ) (l : List (It × Option Piece)) (g : Option Piece)
/-- What a new party holds with the replies `l`. If no replies `L` came after the final check, the value `g` for the reply
to the echo of the final check follows; otherwise the replies `L` follow. -/
def offered (y : ℕ × Started G × Digest G × Hold G It) (L : List It) (l : List (It × Option Piece)) (g : Option Piece) : Hold G It :=
  ⟨false, y.2.2.1, y.2.2.2.rid, l.map (Prod.map some id) ++ if L = [] then [(none, g)] else past L⟩
/-- The run that a call acts on, and the first test on it. -/
def Book.aim : Turn G It B.Other → Option (Aim G (chained G It Pad Share Long))
  | .start j t _ => some ⟨b.runs.length, j, t, .start⟩
  | .reply c r ns _ => (b.sees v c).map fun z => let y := z.1; ⟨c, y.seat, y.task,
      if z.2.1.2 = [] then .first (y.named, (parties y.task).map ns) (if Reshares y.task then .inr y.named else .inl y.named.roster) else
      ((z.2.2.filter fun e => e = .one ∨ c ∈ b.met).bind fun e => (b.rid c).map fun ρ => Step.test (.inl e)
        (Hold.chain A B ⟨y.seat ∈ y.task.old, z.2.1, ρ, []⟩) fun i => if i ∈ e.pieces y.task then r.aux i else []).getD .other⟩
  | .gate c => ((b.sees v c).filter fun z => z.1.seat ∈ z.1.task.old ∧ z.2.1.2.length = B.len z.1.task ∧ c ∈ b.met).bind fun z =>
      (b.rid c).map fun ρ => ⟨c, z.1.seat, z.1.task, .test (.inl .final) (Hold.chain A B ⟨true, z.2.1, ρ, []⟩) fun _ => []⟩
  | .net r j x => (b.through v r j).map fun y => let t := y.2.1.task; let L := v.items r j; ⟨y.1, j, t,
      ((later t j L.length).filter fun e => j ∈ testers t (.inr e)).elim .other fun e =>
        .test (.inr e) ((b.holds y L).chain A B) (B.listed x)⟩
  | .relay r j l g _ => ((b.through v r j).filter (j ∉ ·.2.1.task.old)).map fun y => let L := v.items r j
      ⟨y.1, j, y.2.1.task, .test (.inr (if L = [] then .weights else .handed)) ((offered y L l g).chain A B) fun _ => []⟩
  | .turn c _ => v.waves[c]?.bind fun w => (b.through v w.2.1 w.1).map fun y => ⟨y.1, w.1, y.2.1.task, .other⟩
  | .early c l g => ((b.sees v c).filter fun z => z.1.seat ∉ z.1.task.old ∧ c ∈ b.met).bind fun z =>
      ((b.rid c).filter fun ρ => ∀ y ∈ b.gates, y.rid ≠ ρ).map fun ρ => ⟨c, z.1.seat, z.1.task, .test (.inr .weights)
        (Hold.chain A B ⟨false, z.2.1, ρ, l.map (Prod.map some id) ++ [(none, g)]⟩) fun _ => []⟩
  | .other _ => none
/-- The reply `r` to run `y` on the digest `d`, as the underlying game reads it. The first reply carries the nonces as run
numbers or values, and the digits of the sid. In a resharing, the handle at an old party becomes the hash of F'. -/
def Book.rewrite (y : Started G) (d : Digest G) (r : Common G) (ns : Party G → Piece) : Common G :=
  let t := y.task; let ρ : Sid := (y.named, (parties t).map ns); let first := d.2 = []
  { r with
    nonces := fun j => if first ∧ j ∈ t.old ∪ t.new then b.write j (ns j) else .inr 0
    body.vals := if first then digits (A.of (A.sid ρ)) else r.body.vals
    handle := if ¬ Reshares t then 0 else if y.seat ∈ t.old then A.of (.rest (A.rest y.named d.2.length (valued t ρ first r))) else r.handle }
/-- The step in the underlying game for a call, if its tests pass; `off` is added for the encryptions to one receiver. A
start needs a valid task, an honest party of the committee, and fewer than `nb` runs. For a batch or a resharing, it
also needs a stored share of that number whose digest the coordinator names, held by the party itself if the party is
old. -/
def Book.deed (off : Dealt) : Turn G It B.Other → Option (Deed G It B.Other)
  | .start j t name => if t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ b.runs.length < nb ∧ ∀ no ∈ number t, ∃ y ∈ b.names,
      y.2.1 = no ∧ A.digest (y.2.2.chain A B) = name.1 ∧ (j ∈ t.old → y.1 = j) then some (.start j t) else none
  | .reply c r ns held => (b.sees v c).map fun z => .reply c (b.rewrite A z.1 z.2.1 r ns) held off
  | .gate c => (b.aim A B v (.gate c)).bind fun _ => (b.sees v c).bind fun z => ((b.rid c).filter fun ρ => ∀ g ∈ b.gates, g.rid ≠ ρ).bind
      fun ρ => (v.runs.findIdx? fun y => (honest z.1.task.old).head? = some y.1 ∧ y.2.1 = z.2.1).map (.gate · (A.of (A.sid ρ)))
  | .net r j x => (b.through v r j).map fun _ => .net r j x
  | .relay r j l g last => ((b.aim A B v (.relay r j l g last)).filter fun _ => (∀ x ∈ l, x.2 = none) ∧ g = none).map fun _ =>
      .relay r j (l.map (·.1) ++ v.items r j)
  | .turn c y => (b.aim A B v (.turn c y)).map fun _ => .turn c y
  | .early .. => none
  | .other y => some (.other y)
/-- What a call has done, together with the new book. -/
abbrev Noted (G : Setup) (It Pad Share Long : Type) [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long]
  [Nonempty Long] := Done (chained G It Pad Share Long) × Book G It
/-- Party `j` sends the echo `n` on `a`, which is what it holds. At the echo "stored", the book adds the stored share of
final check number `r`, written on the replies `L`. -/
def Book.echo (j : Party G) (n : Title) (a : Hold G It) (x : List ℕ) (r : ℕ) (L : List It) : Noted G It Pad Share Long :=
  (.echo n (a.chain A B) x, { b with
    sent := ⟨j, n, a, x⟩ :: b.sent, held := a :: b.held
    names := if n = .inr .stored then (j, B.made ((b.gates.take (r + 1)).map (·.d.1)) r L, a) :: b.names else b.names })
/-- The number of replies that a signing request has had. -/
def tally (L : List It) : ℕ := (L.takeWhile fun x => (B.wave x).isNone).length
/-- The signing request `w` of a batch has sent a step under a pad. The book notes this only while the request has had
fewer than four replies. -/
def Book.pad (w : Option (Party G × ℕ × List It)) : Noted G It Pad Share Long :=
  (w.bind fun w => b.gates[w.2.1]?.bind fun g => if h : g.d.1.kind matches .batch .. ∧ tally B w.2.2 < 4 then
    some (Done.wave ⟨_, h.2⟩ (Hold.chain A B { g with after := past w.2.2 }), { b with step := w }) else none).getD (.nothing, b)
/-- The echo that the party of `y` sends on the digest `d`, where the underlying game shows `e`. The echo is that of the
final check once the digest is full, and the party must be among its senders. -/
def echoed (y : Started G) (d : Digest G) (e : Option Echo) : Option Echo :=
  (if d.2.length = B.len y.task then some .final else e).filter (y.seat ∈ ·.senders y.task)
/-- Run `c` has taken the reply of round 1, holds `d`, and sends the echo of toss 1. The book keeps the run's sid and
lists the nonces that no run has drawn. -/
def Book.first (c : ℕ) (y : Started G) (ns : Party G → Piece) (d : Digest G) (x : List ℕ) : Noted G It Pad Share Long :=
  let ρ : Sid := (y.named, (parties y.task).map ns)
  Book.echo A B { b with
    rid := Function.update b.rid c ρ
    listed := ((parties y.task).filter fun j => (b.write j (ns j)).isRight).map (fun j => (j, ns j)) ++ b.listed }
    y.seat (.inl .one) ⟨y.seat ∈ y.task.old, d, ρ, []⟩ x 0 []
/-- Run `c` has taken a later reply and holds `a`. It sends the echo `n` if `n` is not the echo of toss 1 and the run has
passed that echo. -/
def Book.next (c : ℕ) (j : Party G) (n : Option Echo) (a : Hold G It) (x : List ℕ) : Noted G It Pad Share Long :=
  (n.filter fun n => n ≠ .one ∧ c ∈ b.met).elim (.nothing, { b with held := a :: b.held }) fun n => b.echo A B j (.inl n) a x 0 []
/-- What a call has done. The view went from `v` to `v'`, the party showed `o`, and `N` is a fresh nonce. -/
def Book.note (v' : View G It) (o : Option B.Out) (N : Piece) : Turn G It B.Other → Noted G It Pad Share Long
  | .start j t name => if v.runs.length < v'.runs.length then
      (.started, { b with runs := b.runs ++ [⟨j, t, named B t name, N⟩] }) else (.nothing, b)
  | .reply c _ ns _ => (o.bind fun o => (b.sees v c).bind fun z => (b.sees v' c).bind fun z' =>
      let y := z.1; let n := echoed B y z'.2.1 z'.2.2
      if z.2.1.2 = [] then
        if n = some .one ∧ ns y.seat = y.nonce ∧ b.rid c = none ∧ z'.2.1.2 ≠ [] then some (b.first A B c y ns z'.2.1 (B.said o)) else none
      else (b.rid c).map fun ρ => Book.next A B { b with met := if z.2.2 = some .one then c :: b.met else b.met } c y.seat n
        ⟨y.seat ∈ y.task.old, z'.2.1, ρ, []⟩ (B.said o)).getD (.nothing, b)
  | .gate c => (o.bind fun _ => (b.sees v c).bind fun z => (b.rid c).map fun ρ =>
      (Done.gated b.gates.length, { b with gates := b.gates ++ [⟨true, z.2.1, ρ, []⟩] })).getD (.nothing, b)
  | .net r j x => (o.bind fun o => (b.through v r j).bind fun y => let L := v'.items r j
      if (B.wave x).isSome then some (if B.padded o then b.pad A B v'.waves.getLast? else (.nothing, b)) else
      (later y.2.1.task j L.length).map fun e => b.echo A B j (.inr e) (b.holds y L) (B.said o) r L).getD (.nothing, b)
  | .relay r j l g last => (b.through v r j).elim (.nothing, b) fun y => let L := v.items r j
    let b₁ := { b with held := offered y L l g :: b.held }; let b₂ := { b₁ with last := Function.update b.last y.1 last }
    if o.isSome ∧ L ≠ [] then b₂.echo A B j (.inr .stored) (b₂.holds y (l.map (·.1) ++ L)) [] r (l.map (·.1) ++ L) else (.nothing, b₁)
  | .turn c _ => if o.any B.padded then b.pad A B v'.waves[c]? else (.nothing, b)
  | .early .. | .other _ => (.nothing, b)

inductive Call (B : Stack G It Pad Share Long σ R) | pass (x : Turn G It B.Other) (off : Dealt) | book | free (x : Q)
abbrev Call.Reply : Call B → Type
  | .pass .. => (Option B.Out × Book G It) × Done (chained G It Pad Share Long) | .book => Book G It × View G It | .free x => Option (R x)
def layer : (x : Call B) → Book G It → Prog Q R (x.Reply × Book G It)
  | .book, b => (fun v => ((b, v), b)) <$> B.look
  | .free x, b => if B.free x then (fun r => (some r, b)) <$> call x else pure (none, b)
  | .pass x off, b => do
    let v ← B.look
    let some y := b.deed A B nb v off x | pure (((none, b), .nothing), b)
    let o ← B.act y; let v' ← B.look; let N ← unif Piece
    let z := b.note A B v v' o N x
    pure (((o, z.2), z.1), z.2)
variable (Λ : Game I R α) (B : Stack G It Pad Share Long Λ.σ R)
abbrev atop (last : α → Book G It × Λ.σ → Common.Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool) : Game I (Call.Reply B) α where
  σ := Book G It × Λ.σ
  Z := Λ.Z
  V := Λ.V
  ν := Λ.ν
  first i := (fun y => (y.1, .empty, y.2)) <$> Λ.first i
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (ofCoins (layer A B nb x s.1)).serve Λ.host s.2
  last := last
abbrev game : Game I (Call.Reply B) α := atop A nb Λ B fun a s => (· || decide (s.1.Lost A B)) <$> Λ.last a s.2
/-- What the layer hashes for each held chain, together with F' of each of its parts. -/
def Book.hashed {σ : Type} (B : Stack G It Pad Share Long σ R) (b : Book G It) : List Hashed :=
  b.held.flatMap fun a => A.inputs a.rid (a.chain A B).2 ++ rests A a.rid.1 a.parts
/-- The streams `π` for each pair of honest old parties in increasing order, and `π₀` for every other pair. -/
def merge {β : Type} (t : Engine.Task G) (π π₀ : Pairs G β) (a b : Party G) : β :=
  if a < b ∧ a ∈ t.old \ G.C ∧ b ∈ t.old \ G.C then π a b else π₀ a b
abbrev net {σ : Type} (B : Stack G It Pad Share Long σ R) : Net G (chained G It Pad Share Long) I (Call.Reply B) where
  Q := Turn G It B.Other
  μ := Unit
  R _ := Option B.Out × Book G It
  free x := match x with | .free y => B.free y | _ => false
  notes _ := ()
  ring := B.ring
  aim x _ := (fun y : Book G It × View G It => y.1.aim A B y.2 x) <$> call Call.book
  go x off _ := (·, ()) <$> call (Call.pass x off)
def sight {σ : Type} (B : Stack G It Pad Share Long σ R) : Sight (net (I := I) A B) (Book G It × σ) where
  logged z i n d x := ∃ y ∈ z.2.1.sent, y.seat = i ∧ y.name = n ∧ y.hold.chain A B = d ∧ y.x = x
  sealed z d i j := (z.1.sent.reverse.find? fun y => y.seat = i ∧ y.name = .inl .one ∧ y.hold.chain A B = d).elim 0
    fun y => B.sealed z.2 y.hold.d i j
  refit _ t n π r := match n, π, r.2.1.step with
    | none, π, _ => let y := B.regate t.old (merge t π (Classical.arbitrary _)) r.2.2; ((some y.1, r.1.2), r.2.1, y.2)
    | some _, π, some (j, g, L) => let y := B.repad g L j (merge t π ((B.pads r.2.2 g L).getD (Classical.arbitrary _))) r.2.2
      ((some y.1, r.1.2), r.2.1, y.2)
    | _, _, _ => r

def run {β : Type} (p : Prog Q R β) (z : Λ.σ × Tab Λ.V) : PMF (β × Λ.σ × Tab Λ.V) := distM 0 (p.serve (Pairwise.below Λ).answer z)
def moved {O β : Type} (wave : It → Option (List ℕ × Common.Bytes)) : Deed G It O → List β → Option β
  | .net _ _ x, l => if (wave x).isSome then l.getLast? else none | .turn c _, l => l[c]? | _, _ => none
def Shifts {O : Type} (l l' : List (Party G × Digest G)) : Deed G It O → Prop
  | .start j t => l' = l ∨ l' = l ++ [(j, t, [])]
  | .reply c r .. => l' = l ∨ ∃ y ∈ l[c]?, l' = l.set c (y.1, y.2.1, r :: y.2.2)
  | _ => l' = l
def View.digs : List (Party G × Digest G) := v.runs.map fun y => (y.1, y.2.1)
structure Stack.Lawful (Good : Λ.σ → Prop) (view : Λ.σ → View G It) (Has : Λ.σ → Party G → Digest G → Prop) : Prop where
  init : ∀ r ∈ (distM 0 (Pairwise.below Λ).init).support, Good r.2.1 ∧ (view r.2.1).runs = [] ∧ ∀ g L, B.pads r.2.1 g L = none
  look : ∀ z, run Λ B.look z = .pure (view z.1, z)
  free : ∀ x z, B.free x → ∀ r ∈ (Λ.law x z).support, r.2.1 = z.1
  keeps : ∀ y z, Good z.1 → ∀ r ∈ (run Λ (B.act y) z).support, Good r.2.1 ∧ Shifts (view z.1).digs (view r.2.1).digs y ∧
    ∀ i d, Has z.1 i d → Has r.2.1 i d ∧ B.sealed r.2.1 d i = B.sealed z.1 d i
  has : ∀ c x held off z, Good z.1 → ∀ r ∈ (run Λ (B.act (.reply c x held off)) z).support, r.1.isSome →
    ∀ i d, (view r.2.1).runs[c]? = some (i, d, some .one) → Has r.2.1 i d
  gate : ∀ c sid z, Good z.1 → ∀ y ∈ (view z.1).runs[c]?, ∀ π₀, let p := run Λ (B.act (.gate c sid)) z
    p = p.bind fun r => if r.1.isSome then (Common.unif _).map fun π =>
      let o := B.regate y.2.1.1.old (merge y.2.1.1 π π₀) r.2.1; (some o.1, o.2, r.2.2) else .pure r
  regates : ∀ s P π, B.sealed (B.regate P π s).2 = B.sealed s
  repads : ∀ s g L j π, let o := B.repad g L j π s
    B.sealed o.2 = B.sealed s ∧ view o.2 = view s ∧ B.pads o.2 g L = some π ∧ B.padded o.1
  pads : ∀ y z, Good z.1 → ∀ r ∈ (run Λ (B.act y) z).support,
    match (moved B.wave y (view r.2.1).waves).filter fun _ => r.1.any B.padded with
    | none => B.pads r.2.1 = B.pads z.1
    | some (j, g, L) => (∀ g' L', (g', L') ≠ (g, L) → B.pads r.2.1 g' L' = B.pads z.1 g' L') ∧
      (∃ π ∈ B.pads r.2.1 g L, (∀ π₀ ∈ B.pads z.1 g L, π = π₀) ∧ ∃ o ∈ r.1, B.repad g L j π r.2.1 = (o, r.2.1)) ∧
      match y with | .net g' .. => g = g' | .turn c _ => ∃ w ∈ (view z.1).waves[c]?, g = w.2.1 | _ => True
  fresh : ∀ y z t, Good z.1 → let p := run Λ (B.act y) z
    p = p.bind fun r => match (moved B.wave y (view r.2.1).waves).filter fun w => r.1.any B.padded ∧ B.pads z.1 w.2.1 w.2.2 = none with
      | none => .pure r
      | some (j, g, L) => (Common.unif _).map fun π =>
        let o := B.repad g L j (merge t π ((B.pads r.2.1 g L).getD (Classical.arbitrary _))) r.2.1; (some o.1, o.2, r.2.2)

def Call.isOra {σ : Type} {B : Stack G It Pad Share Long σ R} : Call B → Bool | .free y => B.free y | _ => false
end MoulinUnaided.Whole.DigestLayer
