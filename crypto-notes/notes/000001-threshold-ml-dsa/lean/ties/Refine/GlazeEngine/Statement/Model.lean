import Refine.GlazeEngine.Statement.Met
import Refine.MoulinUnaided.Statement.EnginePath
import Refine.MoulinUnaided.Statement.EngineJoin
import Refine.Glaze.Statement.Carried
/-! # A pool and the games

These claims speak of the text, which the code computes. A member's run is a run of the party of the engine's model on the layout of
Glaze.Game.OnEngine, and its coins are those that the game of Refine.Glaze.Carried.carried hands a signer. No claim plays a game on the
bytes of a pool, so none carries a bound to them. The games read the task, the channel keys, the reference string and the name of a pool from
oracles or from the network, and the text hashes them. -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request Form
open _root_.Glaze.Game (rows)
open _root_.Glaze.Game.OnEngine (Request coinAt)
open _root_.Moulin.Engine (Setup Scene Got Sent)
open Refine.Glaze.Play (delivered keyFor str)

/-- The party p takes replies in turn and refuses none. The list gives each state in which it waited, with the reply as it read it. -/
inductive Through {S A B : Type} (O : Calls) (T : Session S A B) : Party S → List (Party S × Landed) → Party S → Prop
  | done (p) : Through O T p [] p
  | reply {p p' q y l t} : (Party.round O T (some p) y).2 = some p' → land p.waiting.fields p.ch.parties p.ch.place y = some l →
      Through O T p' t q → Through O T p ((p, l) :: t) q
/-- **A run that ends is a run of the model's party.** A member at its seat starts before the upload and ends with x. Then it took a first
reply and waited for the upload, the key, the products, the rounds of the program and the five rounds of the final check, in this order. The model's party,
with each draw a value that some title and place give under one of the keys of the member's four streams f (so two draws may share a value), has a path on which it sends the bytes of these rounds, less the pads on the program's shares, and
gets what the member reads in the replies: the three tosses open against the commitments that came with the upload, toss 1 gives the
projections, toss 2 the weights on all that was opened, and toss 3 the challenge. The member pads the coins in the shares of that party's
outputs, which are the shares on record, and names them by the digest after the last echo. The uniform masks on the products are one coin that Sampled leaves free. The pad on Ko is free here, so the message of round 2 is bound by Refine.MoulinUnaided.Engine.OnPath
alone. What the member commits to and opens of its own tosses is not bound, and no witness runs the lattice engine to this end. -/
def Composed : Prop := ∀ (r : Request) (G : Setup) (D₀ : Scene G) j σ H O (p q : Party (Pooling (Engine.Held G) _)) tr y l x i pairs,
  let S := pooling H O (Engine.lattice O j D₀ (shown r) (held r)) (run r G Met.read)
  Fits r → Sits r D₀ j σ → p.ch.party → p.ch.parties.signers = σ.signers → p.ch.place = σ.place → p.state.phase = .nonces →
  p.state.own = some (i, pairs) → Through O S p tr q → land q.waiting.fields q.ch.parties q.ch.place y = some l →
  (Party.round O S (some q) y).1 = .ok (.done x) → let D := { D₀ with s := Engine.strOf O p.ch.crs }
  ∃ w up key mul prog two com three res, tr = [w, up, key, mul] ++ prog ++ [two, com, three, res] ∧
  ∃ (t : ℕ → Wire.Coin) (f : ℕ → Stream) (m : ℕ → Sent G) (g : ℕ → Got G) (ms : List (Sent G)) (gs : List (Got G)) (k : Moulin.Engine.Kept G), ∃ o,
    let opens (l : Landed) ι := toss O up.1.ch.sid up.2 0 (ι - 1) l 0 ι = .ok (t ι)
    let sends (y : Party _ × Landed) (i n : ℕ) (e : EngineStep) := Engine.sent D j (m n).body.ring (m n).body.pr e <+: y.1.waiting.data.drop i
    (∀ z ∈ [(1, w), (2, up), (3, key), (6, two)], up.1.state.coins.stream O .early "engine" z.2.1.ch.next [] = .ok (f z.1)) ∧ opens key.2 1 ∧ opens two.2 2 ∧ opens three.2 3 ∧
    Engine.PathBy (Engine.Sampled O (Engine.keysOf f)) (D.party j (Engine.drawnOf O ((f 1).first 64) j 0)).run
      ([(m 1, g 1), (m 2, g 2), (m 3, g 3)] ++ (ms.zip gs ++ [(m 5, g 5)]) ++ [(m 6, g 6), (m 7, g 7), (m 8, g 8)]) (some k) ∧
    (sends up 1 1 .upload ∧ sends key 1 2 .jointKey ∧ sends mul 0 3 .multiply ∧ sends com 0 6 .commit ∧ sends res 0 8 .respond ∧
      List.Forall₂ (fun y (m : Sent G) => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = Prep.opening O ch m.body.vals) prog ms) ∧
    ((g 1).body.ring = Engine.got D up.2 1 .upload ∧ (g 2).body.ring = Engine.got D key.2 1 .jointKey ∧
      (g 2).coin.1 = Engine.coin1 D ((t 1).stream O) ∧ (g 3).body.cells = cells r (mul.2.values P 0) ∧
      (g 3).body.pr = Engine.projectionsIn D mul.2 0 ∧
      (∀ n c, (g 3).held n c = (readMod P (mul.2.own.getD 0 [])).getD ((held r σ.place σ.signers.length).idxOf (16384 * n.val + c.val)) 0) ∧
      gs.map (·.body.vals) = prog.map (·.2.values P 0) ∧ (g 5).coin.2.1.1 = Engine.linkWeights ((t 2).stream O) ∧
      (∀ i, Met.lane D ((g 5).coin.2.1.2 i) k.cells k.seen = Met.read (first r k.cells ++ k.seen) ((t 2).stream O (12 + i) 0)) ∧
      (g 6).body.ring = Engine.got D com.2 0 .commit ∧ Moulin.Engine.challenge (g 7).coin.2.2 = Engine.challengeOf ((t 3).stream O 0 0) ∧
      (g 8).body.ring = Engine.got D res.2 0 .respond) ∧
    q.waiting.fields = [echo "final" [] .all .signers] ∧ k.out = some o ∧ x.2.2 = mul.2.values P 0 ∧
    (∀ v, Inside r v → (holder r x.2.1).share (Moulin.Engine.one v) = k.σ v) ∧
    x.1 = padded H p.state.ask i pairs (coinAt (o.held.map (D.share j k.σ))) up.1.ch.sid (q.ch.absorb O l).dg

/-- **On a row of the game, a request is the game's.** The request of a group with the numbers of the row has the chain, the count and far of the
game's request. For a rising set of T parties it is refused just if the game refuses it, and else each task of the game with T parties and this
count of blocks has its layout. -/
def InGame : Prop := ∀ (Y : Glaze.Play.Setup) X k H set B, Y.ρ ∈ rows → B < 2 ^ 32 → let a := Ask.of H (Y.numbers X k) set B
  a.model = Glaze.Game.OnEngine.Row.request Y.ρ (B * Y.ρ.K) ∧
  (set.length = Y.ρ.T → set.IsChain (· < ·) → (∀ i ∈ set, i < Y.ρ.N) → (a.Placed ↔ a.model.Accepted)) ∧
  ∀ C R (t : Moulin.Engine.Task (Glaze.Game.OnEngine.setup Y.G C R)), a.Placed → t.old.card = Y.ρ.T →
    Glaze.Game.OnEngine.blocks t = B → Glaze.Game.OnEngine.layout t = a.model.layout True _
/-- **The coins are those that the game delivers**, if the name is the hash of the digest and the table g holds the pads that the streams give. -/
def Delivers : Prop := ∀ (Y : Glaze.Play.Setup) (g : Y.Tables) dealt X i S id B u sid dg, Y.ρ ∈ rows → B < 2 ^ 32 →
  let κ := keyFor X (dealt i) i S; let n := B * Y.ρ.K
  str id = poolId X.H dg → (∀ l ∈ S.erase i, ∃ y ∈ padOf X.H (str ((dealt i).2.2.pair l)) (str id) sid i l n, ∀ k < n,
    g (.inl (.inr (.inl (.inr (.pads ((dealt i).2.2.pair l) id (min i l) (max i l) k))))) = y k) →
  padded X.H (.of X.H (Y.numbers X (dealt i).1) κ.set B) i κ.pairs u sid dg = some (delivered g dealt X i S id B u)
end Refine.GlazeEngine
