import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Whole.Commit.Scheme
import MoulinUnaided.Whole.Pads
/-! # Real commitments to check shares in Reveal and Zero

This module wraps the game with pads in a layer that adds real lattice commitments to the check shares σ_j. In the
second round of Reveal or Zero, a party draws r and sends Com_j(σ_j; r). In the third round it sends the opening, and
the test of an opening (C5) is real on each listed opening. Three servers answer the layer: the protocol text, a
simulator that commits to values it knows, and a late server that sends uniform commitments and finds r once σ_j is
shown. Everything that the game with pads keeps ideal stays ideal, except these commitments. With the ideal
preprocessing F_prep, the adversary also receives the trapdoors of the commitment keys. -/
open Moulin MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Face After draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap Value Bits Keyed Opens com sigma fit comKeys)
open Common (Layer Nothing onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α τ Q : Type} {R : Q → Type}

/-- A value for each party's listed commitment, given as a function of the party and the commitment's list. The protocol
text uses 0. -/
abbrev Reading (G : Setup) := Party G → List ℕ → F
/-- The value that the trapdoors `s` decode from each corrupt party's listed commitment. It is 0 at honest parties. -/
def reading (s : Trap (eng G)) : Reading G := fun i l =>
  if i ∈ G.C then Proof.elem (invFun sigma (LatticeCommit.read (s i) l)) else 0
variable (β : Reading G)
/-- The list `l` with `β i` of its aux entry added to the value of each party `i`. -/
def valued (l : Listing G) : Listing G := ⟨fun i => l i + β i (l.aux i), l.aux⟩
/-- The item with the values of `β` added to a list of commitments, with other items unchanged. `up (-β)` removes the
values again. -/
def up : Item G → Item G | .coms l => .coms (valued β l) | x => x
/-- The tag `t` with `up β` applied to each item of its digest. -/
def upTag (t : Tag G) : Tag G := (t.1, t.2.1, t.2.2.1.map (up β), t.2.2.2)
def upWave (a : Request G) : Request G := { a with
  start := a.start.map (up β), seen := a.seen.map (up β)
  out3 := a.out3.map (Prod.map (·.map (up β)) id), out4 := a.out4.map (Prod.map (·.map (up β)) id) }
def upMember (a : PartyRun G) : PartyRun G := ⟨a.seen.map (up β), match a.stage with
  | .opens y c k => .opens y (match a.seen with | .coms c :: _ => valued β c | _ => c) k | x => x⟩

/-- A reply of the layer pairs a reply of the game with pads with a list of numbers. The list holds the commitment in the
second round of Reveal and the bits of r in the third. -/
abbrev Reply (x : Ask G) := PadLayer.Reply x × List ℕ
/-- The calls that the layer makes to its server. `pass x` forwards the query `x`, and one further call gives the set S of
run `r`. `commit r j` makes party `j`'s commitment in run `r`, and `opening r j σ` gives its opening after the base
game has shown `σ`. `waive r j l` comes before the base game takes the openings `l`. -/
inductive Low (G : Setup)
  | pass (x : Ask G) | seats (r : ℕ) | commit (r : ℕ) (j : Party G) | opening (r : ℕ) (j : Party G) (σ : F)
  | waive (r : ℕ) (j : Party G) (l : Listing G)
/-- The reply to each call of the layer. A passed query gets a reply of the game with pads, a request for the set S of a
run gets a set of parties, and a commitment call gets a commitment value. An opening call gets a value with the bits
of r, and a waiver gets no data. -/
abbrev Low.Reply : Low G → Type
  | pass x => PadLayer.Reply x | seats _ => Finset (Party G) | commit .. => Value | opening .. => F × Bits | waive .. => Unit
/-- What honest parties sent in the second and third rounds of Reveal. Each entry holds the party, the run, the digest and
the sent list. -/
abbrev Log (G : Setup) := List (Party G × ℕ × Seen G × List ℕ)
/-- The upward query that delivers the item `y` to party `j` of run `r`. -/
abbrev net (r : ℕ) (j : Party G) (y : Item G) : Ask G := .up ⟨.net r j y, trivial⟩
/-- The upward query that reads the current digests, requests and tags. -/
abbrev look : Ask G := .up ⟨.look, trivial⟩
variable (K : ComKeys (eng G))
/-- The reply `y` to party `j` of run `r`, where `L` is the party's digest and `P` is its set S. On sums or opened values,
the layer passes the reply on. If the party then stays quiet, it commits and logs its commitment. On a list of
commitments, it goes on only if the log shows what each honest party of `P` sent. It opens only if the game with pads
then asks for an opening. On a list of openings, it goes on only if three things hold. First, the log matches. Second,
the head of `L`, with the values of `β` taken away, is a list of commitments with value 0. Third, the opening of each
party of `P` passes the test of an opening (C5). If all three hold, the layer first makes a waiver call and then
passes the reply on. Otherwise the party stays where it is. -/
def takes (r : ℕ) (j : Party G) (y : Item G) (L : Seen G) (P : Finset (Party G)) (log : Log G) :
    Prog (Low G) Low.Reply (Reply (net r j y) × Log G) :=
  let go : Prog (Low G) Low.Reply (Option Msg × Option Long) := call (Low.pass (net r j (up β y)))
  let sent (l : Listing G) := ∀ i ∈ P \ G.C, (i, r, L, l.aux i) ∈ log
  match y with
  | .sums .. | .opened .. => go >>= fun m => if m.1 = some .quiet then
      (fun u : Value => ((m, u.list), (j, r, y :: L, u.list) :: log)) <$> call (Low.commit r j) else pure ((m, []), log)
  | .coms l => if sent l then go >>= fun
      | (some (.opening σ), p) => (fun o : F × Bits =>
        (((some (.opening o.1), p), o.2.list), (j, r, up β y :: L, o.2.list) :: log)) <$> call (Low.opening r j σ)
      | m => pure ((m, []), log)
    else pure (((none, none), []), log)
  | .opens l _ => if sent l ∧ ∃ c L', L = up β (.coms c) :: L' ∧ c.val = 0 ∧
        ∀ i ∈ P, Opens (K i) (c.aux i) (sigma (coords (l i))) (l.aux i) then
      call (Low.waive r j l) >>= fun _ => (fun m => ((m, []), log)) <$> go
    else pure (((none, none), []), log)
  | _ => (fun m => ((m, []), log)) <$> go
def layer : (x : Ask G) → Log G → Prog (Low G) Low.Reply (Reply x × Log G)
  | .up ⟨.net r j y, _⟩, log => if j ∈ G.C then pure (((none, none), []), log) else do
    let v : PadLayer.Reply (look (G := G)) ← call (Low.pass look)
    takes β K r j y (v.1.1 r j) (← call (Low.seats r)) log
  | .up ⟨.relay r j L, h⟩, log => (fun m => ((m, []), log)) <$> call (Low.pass (.up ⟨.relay r j (L.map (up β)), h⟩))
  | .up ⟨.look, _⟩, log => (fun v : PadLayer.Reply (look (G := G)) => ((((fun r j => (v.1.1 r j).map (up (-β)),
      v.1.2.1.map fun a => (a.1, a.2.1, a.2.2.map (up (-β))), v.1.2.2.map (upTag (-β))), v.2), []), log)) <$> call (Low.pass look)
  | x, log => (fun m => ((m, []), log)) <$> call (Low.pass x)

/-- The list of sets S of old parties. It is extended by the set S of the request in `x` when `x` is a final check that
returns a value. -/
def ran : (x : Ask G) → PadLayer.Reply x → List (Finset (Party G)) → List (Finset (Party G))
  | .gate _ a .., some _, l => l ++ [a.t.old] | _, _, l => l
/-- The check value σ_j that a party holds in the second round of Reveal. It is 0 in every other stage. -/
def held : Stage G → F | .coms _ σ _ => σ | _ => 0
/-- The state `s` with the check value `σ` written into its newest tag. -/
def retag (s : Box.State G) (σ : F) : Box.State G := { s with tags := s.tags.modifyHead fun t => (t.1, t.2.1, t.2.2.1, σ) }
/-- The state in which party `j` of run `r`, if it waits for openings, holds the list `l` in place of its stored list.
Otherwise the state is unchanged. -/
def waived (s : Box.State G) (r : ℕ) (j : Party G) (l : Listing G) : Box.State G := match s.place r j with
  | ⟨L, .opens y _ k⟩ => s.put r j ⟨L, .opens y l k⟩ | _ => s
/-- A server for the calls of the layer, whose state `τ` holds a state of the base game. `answer` answers a query, and
`get` and `put` read and write the base state. `noise` is what a party adds to σ_j in the second round of Reveal. -/
structure Inner (G : Setup) (τ : Type) {Q : Type} (R : Q → Type) where
  (answer : (x : Ask G) → τ → Prog Q R (PadLayer.Reply x × τ)) (get : τ → Box.State G) (put : τ → Box.State G → τ)
  (noise : τ → ℕ → Party G → PMF F)
/-- The sets S of old parties, one for each run. The notes also hold each party's newest check value with its randomness
r, by run. -/
abbrev Notes (G : Setup) := List (Finset (Party G)) × (ℕ → Party G → F × Bits)
def commits (text : Bool) (h : Inner G τ R) : (x : Low G) → Notes G × τ → Prog Q R (x.Reply × Notes G × τ)
  | .pass x, (n, w) => (fun r => (r.1, (if text then n.1 else ran x r.1 n.1, n.2), r.2)) <$> h.answer x w
  | .seats r, (n, w) => pure (if text then (h.get w).runs[r]?.elim ∅ (·.parties) else n.1.getD r ∅, n, w)
  | .commit r j, (n, w) => do
    let σ := held ((h.get w).place r j).stage + (← sample (h.noise w r j)); let b ← sample (unif Bits)
    pure (com (K j) (sigma (coords σ)) b, (n.1, update n.2 r (update (n.2 r) j (σ, b))), w)
  | .opening r j _, (n, w) => pure (n.2 r j, n, h.put w (retag (h.get w) (n.2 r j).1))
  | .waive r j l, (n, w) => pure ((), n, if text then h.put w (waived (h.get w) r j l) else w)
def host (text : Bool) (h : Inner G τ R) (x : Ask G) (z : Log G × Notes G × τ) : Prog Q R (Reply x × Log G × Notes G × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer β K x z.1).serve (commits K text h) z.2
/-- The initial state of the layer: an empty log, no sets S, zero notes, and the server state `w`. -/
def start (w : τ) : Log G × Notes G × τ := ([], ([], 0), w)

/-- The interface of the game. The adversary's outer queries are the upward queries. The ideal preprocessing F_prep
answers each toss, and it answers the final check when a session identifier exists; without one, the final check
yields nothing. -/
abbrev face (G : Setup) : Face (eng G) where
  Q := Ask G
  W := Dig
  I := Unit
  T := Party G → Option Long
  R := Reply
  outer x := ∃ y, x = .up y
  box | _, .toss ρ v => .ask (Ask.coin ρ v) (.ret ·.1)
      | some sid, .final a u out => .ask (Ask.gate sid a u out) (.ret ·.1)
      | none, .final .. => pure none
/-- The server of the protocol text on the game with pads. It adds no noise to check values. -/
def padded : Inner G (PadLayer.State G) Ora.Ans := ⟨PadLayer.answer, (·.w.1), fun z s => { z with w := (s, z.w.2) }, fun _ _ _ => pure 0⟩
def bound (pads : Bool) (last : α → Box.State G → X Bool) : Keyed (face G) α where
  K := ⟨ComKeys (eng G) × Log G × Notes G × PadLayer.State G, Ora, Ora.Ans, Ora.law,
    (fun y => (y.1, 0, start y.2)) <$> (PadLayer.padded pads last).init,
    fun x z => (fun r => (r.1, z.1, r.2)) <$> host 0 z.1 true padded x z.2,
    fun sid e z => (fun r => (r.1, z.1, z.2.1, z.2.2.1, r.2)) <$> PadLayer.enter pads sid e z.2.2.2, fun b z => last b z.2.2.2.w.1⟩
  give K z := (K, z.2)

def opensLate : (x : Low G) → List (Finset (Party G)) × (ℕ → Party G → Value) →
    Prog (Ask G ⊕ Empty) (Two PadLayer.Reply Nothing) (x.Reply × List (Finset (Party G)) × (ℕ → Party G → Value))
  | .pass x, n => (fun r => (r, ran x r n.1, n.2)) <$> call (R := Two PadLayer.Reply Nothing) (Sum.inl x)
  | .seats r, n => pure (n.1.getD r ∅, n)
  | .commit r j, n => (fun u => (u, n.1, update n.2 r (update (n.2 r) j u))) <$> sample (unif Value)
  | .opening r j σ, n => (fun b => ((σ, b), n)) <$> sample (fit (K j) (sigma (coords σ)) (n.2 r j))
  | .waive .., n => pure ((), n)
/-- The server of the simulator behind the game with pads. In the second round of Reveal, the first honest party (i_0) of
a run adds a uniform element to its check value when the value told to the simulator does not hold on its digest. -/
def simulated : Inner G (Kept G × Sim G) Proof.Box.Call.Reply where
  answer x z := (fun r => (r.1.1, r.1.2, r.2)) <$> (PadLayer.host x z.1).serve
    (fun | .inl y, m => (Join.translate y).serve Sim.answer m | .inr e, _ => e.elim) z.2
  get z := z.2.s
  put z s := (z.1, { z.2 with s := s })
  noise z r j := if ∃ u ∈ z.2.s.runs[r]?, lead u.parties = some j ∧
    ¬ (z.2.told r).Holds (· = (z.2.told r).d) u (z.2.s.place r j).seen then unif F else pure 0

end MoulinUnaided.Whole.CheckLayer
