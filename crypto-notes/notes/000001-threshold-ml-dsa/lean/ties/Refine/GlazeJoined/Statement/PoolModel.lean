import Refine.GlazeJoined.Statement.PoolCalls
import Refine.MoulinUnaided.Statement.EnginePath
import Refine.MoulinUnaided.Statement.EngineJoin
/-! # A pool and the party of the engine's model

The claim speaks of the text, which the code computes. It plays no game on the bytes of a pool, so it carries no bound to them. The model reads the task, the
channel keys, the reference string and the name of a pool from oracles or from the network, and the text hashes them. -/
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Common _root_.Moulin
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Form Abort
open _root_.Glaze.Game.Joined.OnEngine (Request)
open _root_.Moulin.Engine (Setup Scene Got)
open Refine.Glaze (Four four)

/-- The party p takes replies in turn and refuses none. The list gives each state in which it waited, with the reply as it read it. -/
inductive Through {S A B : Type} (O : Calls) (T : Session S A B) : Party S → List (Party S × Landed) → Party S → Prop
  | done (p) : Through O T p [] p
  | reply {p p' q y l t} : (Party.round O T (some p) y).2 = some p' → land p.waiting.fields p.ch.parties p.ch.place y = some l →
      Through O T p' t q → Through O T p ((p, l) :: t) q
/-- The shares of E and of mu in a list of outputs, and the links of such shares on sixteen columns. -/
def coinsOf (r : Request) (u : List Fp) : List Fp := (List.range r.A).map fun k => u.getD (2 * k) 0
def masksOf (r : Request) (u : List Fp) : List Four := (List.range r.G).map fun g j => u.getD (2 * (4 * g + j) + 1) 0
def linked (lam e : List Fp) (mu : List Four) : List Fp := (List.range e.length).map fun k =>
  mu[k / 4]! (Fin.ofNat 4 k) + ∑ p ∈ Finset.range 4, lam.getD (4 * p + k % 4) 0 * e.getD (k / 4 * 4 + p) 0
/-- The member μ passes List, Toss and Link on the shares e and mu under the name sid, waits in these three rounds, and ends with x under the digest dg.
lam holds the columns that it draws from the toss, and at Link it sends the values v plus the links of its pads of List. -/
def Passes {S : Type} (H : Glaze.Hash) (O : Calls) (a : Ask) (μ : Member) (sid dg : Bytes) (e : List Fp) (mu : List Four)
    (list tossed link : Party S × Landed) (lam v : List Fp) (x : Ready) : Prop :=
  ∃ m₁ m₂ m₃ m₄ entry, μ.listing H a sid e mu = some m₁ ∧ m₁.toss a (list.2.common.getD 0 []) (list.1.ch.absorb O list.2).dg = .ok m₂ ∧
    (m₂.link H a (tossed.2.common.getD 0 [])).run = some (.ok (m₃, lam, entry)) ∧
    (m₃.settle H a (link.2.values P 0) (link.2.common.getD 1 [])).run = some (.ok m₄) ∧ x = { m₄.pool with last := dg } ∧
    list.1.waiting = withFirst [listed a.entry] [m₁.entry] ∧ tossed.1.waiting = withFirst [listed a.secret] [m₁.secret] ∧
    link.1.waiting = withFirst [.values (4 * a.quartets), listed a.tied] [packMod (x.own.flatMap List.ofFn), entry] ∧
    x.sid = sid ∧ μ.padded H a sid e mu = some (x.e, x.mu) ∧ (∃ y ∈ lambda H x.toss, lam = y.flatMap List.ofFn) ∧
    x.links = ((List.range a.quartets).map fun g => four ((link.2.values P 0).drop (4 * g))) ∧
    ∃ z ∈ μ.padded H a sid (e.map 0) (mu.map 0), x.own.flatMap List.ofFn = List.zipWith (· + ·) v (linked lam z.1 z.2)
/-- **A run that ends is a run of the model's party.** A member at its seat starts before the upload and ends with x. Then it took a first reply and waited for
the upload, the key, the products, the rounds of the program, List, Toss, Link and the five rounds of the final check, in this order. The model's party, with each
draw a value that some title and place give under one of the keys of the member's four streams f (so two draws may share a value), has a path on which it sends the
bytes of the engine's rounds and the shares of the program, less the pads of the channel, and gets what the member reads in the replies. The three tosses of the
engine open against the commitments that came with the upload: toss 1 gives the projections, toss 2 the weights on all that was opened, the links too, and toss 3
the challenge. At List and Toss the party opens nothing, and its reply to Toss is the sixteen columns of the member. The member runs List on the shares of the
party's outputs, sends at Link the party's shares of the links plus the links of its pads, and keeps the sums that the party gets.
Free are the uniform masks on the products (one coin, which Sampled ties to no stream), the pad on Ko, so that the message of round 2 is bound by Refine.MoulinUnaided.Engine.OnPath alone, and what the member commits to and opens of its own tosses
of the engine. Entries, secrets, ties and proofs are those of the text. The session of the model puts codes of
them into the replies to List, Toss and Link, and here these replies hold the columns and the links alone. So the path is one of the party on the program, and no run of that session. No witness runs the lattice engine to this end. -/
def Composed : Prop := ∀ (G : Setup) (D₀ : Scene G) j σ H O (p q : Party (Pooling (Engine.Held G) _)) tr y l x μ,
  let r := p.state.ask.model; let S := pooling H O (Engine.lattice O j D₀ (shown r) (held r)) (run r Met.read)
  r.Accepted → Sits r D₀ j σ → p.ch.party → p.ch.parties.signers = σ.signers → p.ch.place = σ.place → p.state.phase = .nonces →
  p.state.own = some μ → Through O S p tr q → land q.waiting.fields q.ch.parties q.ch.place y = some l →
  (Party.round O S (some q) y).1 = .ok (.done x) → let D := { D₀ with s := Engine.strOf O p.ch.crs }
  ∃ w up key mul prog list tossed link two com three res, tr = [w, up, key, mul] ++ prog ++ [list, tossed, link] ++ [two, com, three, res] ∧
  ∃ (t : ℕ → Wire.Coin) (f : ℕ → Stream) (m : ℕ → Moulin.Engine.Sent G) (g : ℕ → Got G) (ms : List (Moulin.Engine.Sent G)) (gs : List (Got G)) (a b c : Moulin.Engine.Sent G × Got G)
    (k : Moulin.Engine.Kept G), ∃ o,
    let opens (l : Landed) ι := toss O up.1.ch.sid up.2 0 (ι - 1) l 0 ι = .ok (t ι)
    let sends (y : Party _ × Landed) (i n : ℕ) (e : EngineStep) := Engine.sent D j (m n).body.ring (m n).body.pr e <+: y.1.waiting.data.drop i
    let u := o.held.map (D.share j k.σ)
    (∀ z ∈ [(1, w), (2, up), (3, key), (6, two)], up.1.state.coins.stream O .early "engine" z.2.1.ch.next [] = .ok (f z.1)) ∧ opens key.2 1 ∧ opens two.2 2 ∧ opens three.2 3 ∧
    Engine.PathBy (Engine.Sampled O (Engine.keysOf f)) (D.party j (Engine.drawnOf O ((f 1).first 64) j 0)).run
      ([(m 1, g 1), (m 2, g 2), (m 3, g 3)] ++ (ms.zip gs ++ [a, b, c] ++ [(m 5, g 5)]) ++ [(m 6, g 6), (m 7, g 7), (m 8, g 8)]) (some k) ∧
    (sends up 1 1 .upload ∧ sends key 1 2 .jointKey ∧ sends mul 0 3 .multiply ∧ sends com 0 6 .commit ∧ sends res 0 8 .respond ∧
      List.Forall₂ (fun y (m : Moulin.Engine.Sent G) => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = Prep.opening O ch m.body.vals) prog ms ∧
      a.1.body.vals = [] ∧ b.1.body.vals = []) ∧
    ((g 1).body.ring = Engine.got D up.2 1 .upload ∧ (g 2).body.ring = Engine.got D key.2 1 .jointKey ∧
      (g 2).coin.1 = Engine.coin1 D ((t 1).stream O) ∧ (g 3).body.cells = cells r (mul.2.values P 0) ∧
      (g 3).body.pr = Engine.projectionsIn D mul.2 0 ∧
      (∀ n c, (g 3).held n c = (readMod P (mul.2.own.getD 0 [])).getD ((held r σ.place σ.signers.length).idxOf (16384 * n.val + c.val)) 0) ∧
      gs.map (·.body.vals) = prog.map (·.2.values P 0) ∧ c.2.body.vals = link.2.values P 0 ∧ (g 5).coin.2.1.1 = Engine.linkWeights ((t 2).stream O) ∧
      (∀ i, Met.lane D ((g 5).coin.2.1.2 i) k.cells k.seen = Met.read (first r k.cells ++ k.seen) ((t 2).stream O (12 + i) 0)) ∧
      k.seen.map (·.2) = (prog ++ [link]).flatMap (·.2.values P 0) ∧
      (g 6).body.ring = Engine.got D com.2 0 .commit ∧ Moulin.Engine.challenge (g 7).coin.2.2 = Engine.challengeOf ((t 3).stream O 0 0) ∧
      (g 8).body.ring = Engine.got D res.2 0 .respond) ∧
    q.waiting.fields = [echo "final" [] .all .signers] ∧ k.out = some o ∧
    Passes H O p.state.ask μ up.1.ch.sid (q.ch.absorb O l).dg (coinsOf r u) (masksOf r u) list tossed link b.2.body.vals c.1.body.vals x

end Refine.GlazeJoined.Pooled
