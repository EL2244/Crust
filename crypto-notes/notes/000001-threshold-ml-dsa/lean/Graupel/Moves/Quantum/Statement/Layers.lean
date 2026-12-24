import Graupel.Adaptive.Quantum.Statement.AfterLayers
import Graupel.Moves.Statement.Imitate
/-! # Across resharing under adaptive corruption, for calls in superposition: the two lower layers

An answer to a call in superposition must draw nothing and keep the state. Four kinds of requests answer such calls: an
oracle call, a read of the coins of a corrupted party, and a read of a stream or of the bytes of blinds. The layers of this
file answer all other requests by the code and the rules of Moves/Statement/Imitate and Moves/Statement/Sums, with two steps
moved to requests. The coin of a list comes from below as soon as the last honest piece on the list is opened. The unlock
strings of a party are fetched from the ideal signer when the party is corrupted. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (Layer)
open Graupel.Adaptive.After (Staged)
variable {Z σ : Type} {R : Z → Type} {E : Evaluator} {L : Line}

namespace Wide.Steady
/-- Marks the requests that answer a call in superposition. -/
def looks : Both E L → Bool | .inl (.ora _) | .inl (.read _ (.coins ..)) => true | .inl _ => false | .inr y => y.reads
variable (P : Setting E) (c : Code R E L σ) (m : Memory E L)
/-- The oracles of the game, where coin answers for the coin's oracle. -/
def oracle (coin : Toss → Prog Z R Digest) (s : σ) : (z : Oracle) → Prog Z R z.Ans
  | .coin tid l pieces => coin (tid, l, pieces)
  | z => (·.1) <$> c.oracle m s z
/-- The coins of a party whose corruption has ended, as in Code.shown. For any other party the reply is a fixed value. -/
def coinsAt (s : σ) (z : Place L) : Prog Z R z.Ans :=
  if m.falling = none ∧ z.j ∈ (m.book z.c).marked then (·.1) <$> c.shown P m s z.c (.coins z.j z.string z.u z.x) else pure default
/-- What a layer adds to its code: the coin's oracle, and a step before and after each other request. -/
structure Extra (R : Z → Type) (E : Evaluator) (L : Line) (σ : Type) where
  (coin : Memory E L → σ → Toss → Prog Z R Digest) (before after : Call E L → Memory E L → σ → Prog Z R σ)
omit m in
/-- The rules, with oracle calls and reads of coins that keep the state. -/
def serve (q : Extra R E L σ) : (x : Call E L) → Memory E L × σ → Prog Z R (x.Reply × Memory E L × σ)
  | .ora z, s => (·, s) <$> oracle c s.1 (q.coin s.1 s.2) s.2 z
  | .read r (.coins i string u x), s => (·, s) <$> coinsAt P c s.1 s.2 ⟨r, i, string, u, x⟩
  | x, (m, s) => do let a ← q.before x m s; let r ← c.serve P x (m, a); (r.1, r.2.1, ·) <$> q.after x r.2.1 r.2.2
omit c
/-- The coin that was kept for the list and the pieces that the point p names, if any. -/
def keptAt (kept : Job L × ByParty Digest → Option (List Digest × Digest)) (p : Toss) : Option Digest :=
  (m.listed.find? fun y => P.tid y.1 = p.1 ∧ y.2 = p.2.1).bind fun y => (kept y).bind fun r => if p.2.2 = r.1 then some r.2 else none
variable (s : Commit.State (seals caps engine)) (y : Job L × ByParty Digest)
/-- The list y is the one that its identifier names, and no honest piece on it waits for its opening. -/
def Ripe : Prop := (m.listed.find? fun z => P.tid z.1 = P.tid y.1 ∧ z.2 = y.2) = some y ∧
  ∀ k ∈ y.1.signers, ¬ s.Waits (.coin (P.tid y.1) k) ((y.2 k).getD 0)
/-- The pieces behind the commitments of the list y. -/
def pieces (stream : Stem × Digest → Prog Z R (Digest × Rounded)) : Prog Z R (List Digest) :=
  (fun f => y.1.signers.sort.map fun k => (f k).1) <$>
    each 128 fun k => if k ∈ y.1.signers then behind s stream (.coin (P.tid y.1) k) ((y.2 k).getD 0) else pure 0
omit s in
/-- If the list y is ripe and has no coin yet, its coin comes from below. -/
def toss (s : Store E L) : Below L (Store E L) := if Ripe P m s.seals y ∧ s.tossed y = none then do
    let p ← pieces P s.seals y fun z => cell (.seal (.inr z)); let r ← below (.more (coinPrefix (P.tid y.1) y.2) y.1.extra)
    pure { s with tossed := update s.tossed y (some (p, r.getD 0, s.made)), made := s.made + y.1.extra + 1 }
  else pure s
omit m s y
/-- The additions to the code imitating. After an opening, the coins of all lists are asked for. -/
def eager : Extra (Two (Sums.Call.Reply (L := L)) (Cell.Ans (L := L))) E L (Store E L) where
  coin m s p := (keptAt P m (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) p).elim (cell (.coin p)) pure
  before _ _ := pure
  after
    | .reveal .., m, s | .bare .., m, s => m.listed.foldlM (fun s y => toss P m y s) s
    | _, _, s => pure s
omit P
variable (L) in
/-- **From single attempts to sums, with calls that keep the state.** Such a call costs one call below or at most two private
calls. -/
def imitate (S : Source) (F : Primitives E) :
    Layer (Public engine) (Asked E L S) Output (Public engine) (Staged (Sums.Call.Reply (L := L)) Change S.Choice) Output :=
  let host : (x : Both E L) → Table × Memory E L × Store E L → Below L (x.Reply × Table × Memory E L × Store E L)
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> serve ⟨F, s.1⟩ (imitating ⟨F, s.1⟩) (eager ⟨F, s.1⟩) x s.2
    | .inr y, s => (fun r => (r, s.1, s.2.1.stored y r, s.2.2)) <$> below (.deal y)
  After.through Cell.law host id none (fun i => do
      let A ← top (.inr (.a i.rho)); let a ← top (.inr (.main i.seed)); let a' ← top (.inr (.sub i.seed))
      pure (i, Table.above ⟨i, A, a, a'⟩, .start, ⟨.start _, 0, fun _ => none, .start, fun _ => none, 0, 0, fun _ => none, 0⟩))
    (fun x s => if x.isEarly then host x s else pure (Tamper.any x, s)) (fun b s => (fill b s.1, s.2)) (·.1)
    fun d s => (d.1.table s.1, s.2.1.dealt d.2, s.2.2)
end Wide.Steady

namespace Sums.Steady
/-- Marks the requests that answer a call in superposition. -/
def looks : Call L → Bool | .ora _ | .look _ => true | .deal y => y.reads | _ => false
/-- Asks for the string at the point z, if it is an unlock string of the machine i that the signer below holds. -/
def fetch (i : Seat L) (s : Held L) (z : Place L) : Below L (Held L) := match z, s.string z with
  | ⟨c, j, string, .unlock, x⟩, some τ => if (c, j) = i then
      (fun n => { s with written := update s.written ⟨c, j, string, .unlock, x⟩ (some (n.getD 0)) }) <$> below (.round (.string τ j))
    else pure s
  | _, _ => pure s
variable (E)
/-- The state of the rules on sums and that of the code. -/
abbrev Summing (L : Line) := Tries L (Option (Fin P4) × Vec 5 Fq) × Held L
/-- The answers on the table t. A look reads what was written, or else one private oracle. A corruption that is served goes
on through the points whose coins entered a sum, and fetches the party's unlock strings, at one message each. -/
def summing (t : Table) : (x : Call L) → Summing L → Below L (x.Reply × Summing L)
  | .look z, s => (·, s) <$> if z.j ∈ s.1.deal.fallen z.c then some <$> (s.2.written z).elim (coins z) pure else pure none
  | .fall i, s => (calling E t).serve E t (.fall i) s >>= fun r =>
      if r.1.isSome then (r.1, r.2.1, ·) <$> s.1.taken.foldlM (fetch i) r.2.2 else pure r
  | x, s => (calling E t).serve E t x s
/-- **From sums to one ideal signer, with calls that keep the state.** -/
def toSign (L : Line) (E : Evaluator) (S : Source) :
    Layer (Public engine) (Staged (Call.Reply (L := L)) Change S.Choice) Output (Public engine) (After.Signing S) Output :=
  let host (x : Call L) (s : Table × Summing L) : Below L (x.Reply × Table × Summing L) := (fun r => (r.1, s.1, r.2)) <$> summing E s.1 x s.2
  After.through (laws Place.law Deal.Cell.law) host id none (fun i => do
      let A ← below (.ora (.inr (.a i.rho))); let a ← below (.ora (.inr (.main i.seed))); let a' ← below (.ora (.inr (.sub i.seed)))
      let c ← sample (unif (Fin (L.t 0 - 1) → RQ))
      pure (i, Table.above ⟨i, A, a, a'⟩, .start, ⟨.start 0 c, [], fun _ => none, fun _ => none⟩))
    (fun x s => if x.isEarly then host x s else pure (Tamper.any x, s)) (fun b s => (fill b s.1, s.2)) (·.shift)
    fun d s => (d.table s.1, { s.2.1 with deal := s.2.1.deal.dealt }, { s.2.2 with stock := s.2.2.stock.changed d.shares })
end Sums.Steady
end Graupel.Reshare.Moves
