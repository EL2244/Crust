import Refine.MoulinBlock.Statement.Met
import Refine.MoulinBlock.Statement.EnginePath
/-! # The rounds of a block lie on the path of the model's party -/
noncomputable section
namespace Refine.MoulinBlock.Met
open Classical Common _root_.Moulin
open Refine.MoulinUnaided.Wire hiding Form
open _root_.Block.Joined.Layout (placing)
open _root_.MoulinBlock.Engine (Setup Scene Got Sent Kept)

/-- The steps send these lists, get these replies of the same lengths, and end in b. -/
inductive Goes {β : Type} : Steps β → List (List Fp × List Fp) → β → Prop
  | done (b) : Goes (.done (.ok b)) [] b
  | round {x next y t b} : y.length = x.length → Goes (next y) t b → Goes (.round x next) ((x, y) :: t) b
/-- A signer holds the shares a and b, which τ gives at the slots of the block, and the engine opened x. If its program ends on
the replies of tr, then the model's party on τ, on replies rs with these values, sends the same lists, and ends with the same
outputs and opened forms. -/
def Walked : Prop := ∀ [set : Grade] (G : Setup) (D : Scene G) j σ O t (a b x : List Fp) τ given g ω (read : _ → ω) tr out, Sits D j σ →
  D.L = (placing .block).layout .block (_root_.MoulinUnaided.Joined.rowOf set.size) none → D.c1.2 = signsIn O t →
  (∀ v, Inside .block v → τ v = (a ++ b).getD (place .block v) 0) → let least := decide (σ.place = 0)
  Goes (Runs.blockRun G read O t (some (a, b, least)) x) tr out → ∀ rs : List (Got G), rs.map (·.body.vals) = tr.map (·.2) →
  ∃ o h seen, ∃ ms : List (Sent G), out = (Runs.blockOf (.party τ least) o, read (first .block (Runs.cells x) ++ seen)) ∧
    ms.map (·.body.vals) = tr.map (·.1) ∧ seen.length ≤ 8388608 ∧
    Engine.Path (D.shows j τ given (D.L.run (Runs.cells x) g D.c1.2) ⟨g, 0, []⟩ []).run (ms.zip rs) (some (some o, h, seen))

/-! ## A whole run -/
/-- The signer p takes replies in turn and refuses none. The list gives each state in which it waited, with the reply as it read it. -/
inductive Through {S A B : Type} (O : Calls) (T : Session S A B) : Party S → List (Party S × Landed) → Party S → Prop
  | done (p) : Through O T p [] p
  | reply {p p' q y l t} : (Party.round O T (some p) y).2 = some p' → land p.waiting.fields p.ch.parties p.ch.place y = some l →
      Through O T p' t q → Through O T p ((p, l) :: t) q
/-- **A run of a block up to the loading is a run of the model's party.** A signer at its seat starts on the nonces and comes to
the round that loads. Then it waited for the nonces, the upload, the key, the products, the rounds of the program and the five
rounds of the final check, in this order. The model's party, with draws read from the signer's streams f, has a path on which it sends
the bytes of these rounds, less the pads on the program's shares, and gets what the signer reads in the replies: the three
tosses open against the commitments that came with the upload, toss 1 gives the projections and the public signs, toss 2 the
weights on all that was opened, and toss 3 the challenge. The signer loads what that party keeps. The pad on Ko is free here,
so the message of round 2 is bound by OnPath alone. The signer's nonce of round 0, what it commits to and opens of its own tosses, and the final echo are not bound. -/
def Composed : Prop := ∀ [set : Grade] (G : Setup) (D₀ : Scene G) j σ O (p q : Party (Blocking (Engine.Held G) _)) tr x, Sits D₀ j σ →
  D₀.L = (placing .block).layout .block (_root_.MoulinUnaided.Joined.rowOf set.size) none →
  p.ch.party → p.ch.parties.signers = σ.signers → p.ch.place = σ.place → p.state.phase = .nonces →
  Through O (blocking O (Engine.lattice O j D₀ shown held) (Runs.blockRun G read O)) p tr q → q.state.phase = .load x →
  let D := { D₀ with s := Engine.strOf O p.ch.crs }
  ∃ w up key mul prog two com three res fin, tr = [w, up, key, mul] ++ prog ++ [two, com, three, res, fin] ∧
  ∃ (t : ℕ → MoulinUnaided.Wire.Coin) (f : ℕ → Stream) (m : ℕ → Sent G) (r : ℕ → Got G) (ms : List (Sent G)) (rs : List (Got G)) (k : Kept G), ∃ o,
    let opens (l : Landed) ι := toss O up.1.ch.sid up.2 0 (ι - 1) l 0 ι = .ok (t ι)
    let sends (y : Party _ × Landed) (i n : ℕ) (e : EngineStep) := Engine.sent D j (m n).body.ring (m n).body.pr e <+: y.1.waiting.data.drop i
    let b := Runs.blockOf (.party k.σ (decide (σ.place = 0))) o
    (∀ n ∈ [1, 2, 3, 6], ∃ i, up.1.state.coins.stream O .early "engine" i [] = .ok (f n)) ∧ opens key.2 1 ∧ opens two.2 2 ∧ opens three.2 3 ∧
    Engine.PathBy (MoulinUnaided.Engine.Sampled O (MoulinUnaided.Engine.keysOf f)) (D.party j (Engine.drawnOf O ((f 1).first 64) j 0)).run
      ([(m 1, r 1), (m 2, r 2), (m 3, r 3)] ++ (ms.zip rs ++ [(m 5, r 5)]) ++ [(m 6, r 6), (m 7, r 7), (m 8, r 8)]) (some k) ∧
    (sends up 1 1 .upload ∧ sends key 1 2 .jointKey ∧ sends mul 0 3 .multiply ∧ sends com 0 6 .commit ∧ sends res 0 8 .respond ∧
      List.Forall₂ (fun y (m : Sent G) => ∃ ch : Chan, y.1.ch = ch.sent ∧ y.1.waiting = MoulinUnaided.Wire.Prep.opening O ch m.body.vals) prog ms) ∧
    ((r 1).body.ring = Engine.got D up.2 1 .upload ∧ (r 2).body.ring = Engine.got D key.2 1 .jointKey ∧
      (r 2).coin.1 = Engine.coin1 D ((t 1).stream O) ∧ (r 3).body.cells = Runs.cells (mul.2.values P 0) ∧
      (r 3).body.pr = Engine.projectionsIn D mul.2 0 ∧
      (∀ n c, (r 3).held n c = (readMod P (mul.2.own.getD 0 [])).getD ((held σ.place σ.signers.length).idxOf (16384 * n.val + c.val)) 0) ∧
      rs.map (·.body.vals) = prog.map (·.2.values P 0) ∧ (r 5).coin.2.1.1 = MoulinUnaided.Engine.linkWeights ((t 2).stream O) ∧
      (∀ i, lane D ((r 5).coin.2.1.2 i) k.cells k.seen = read (first .block k.cells ++ k.seen) ((t 2).stream O (12 + i) 0)) ∧
      (r 6).body.ring = Engine.got D com.2 0 .commit ∧
      Moulin.Engine.challenge (r 7).coin.2.2 = MoulinUnaided.Engine.challengeOf ((t 3).stream O 0 0) ∧
      (r 8).body.ring = Engine.got D res.2 0 .respond) ∧
    k.out = some o ∧ k.signs = signsIn O (t 1) ∧ x.2 = b.2 ∧ fin.1.state.loadedShares O (fin.1.ch.absorb O fin.2) b = .ok x.1
end Refine.MoulinBlock.Met
