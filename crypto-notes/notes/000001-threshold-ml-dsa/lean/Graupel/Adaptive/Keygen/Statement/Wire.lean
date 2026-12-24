import Graupel.Adaptive.Keygen.Statement.Claim
import Graupel.Keygen.Links.Statement.Wire
/-! # Key generation under adaptive corruption: rounds 23 to 32 on real messages

The parties run the code of Keygen.Links.Statement.Wire, with real digests, pads, echo tags, commitments, encrypted points, coins
and stored keys, over the ideal engine of Game. The key store reads each secret stream from a random function of its input before
the hash. A fall opens this function: from then on the adversary reads all streams of pairs with the fallen party, under each name
of a key, and all its coins. When a party begins round 23, the coordinator may give it a key of its own choice for each peer that has
fallen. It marks such a peer by a key other than 0, and the streams under the name for this peer then come from a part of the function
that is open from the start. These streams are uniform, where
Keygen.Links takes the PRF at the named key, and no witness names such a key. The limits that Keygen.Links.Statement.Tools and Wire list hold here too.

*No keys.* This game has no KEM message, seed or decapsulation key, no key of a pair, no long-term secret and no key of coins. The
random function stands in their place, and it is read on inputs before the hash. So a constant hash and a zero PRF meet all claims on
this game. Keyed puts uniform keys, a random oracle and the hash under the streams. A failed decapsulation enters only as unlike
names, with no term. Terms for the KEM and its failures are in Made and Whole. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Stream Host handed honest)
open Graupel.Keygen.Links (Tools Ring Seat Order Steps Vow)
open Graupel.Release (Entry)
variable (Λ : Tools) (T N : ℕ) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count)

/-! ## The key store -/
/-- The point of G, and the secret streams on their inputs before the hash. -/
abbrev Spot := Digest × Party × Digest
abbrev Secret := Λ.Secret Λ.Name Λ.Hist
/-- The oracles of Game, G and the secret streams. -/
abbrev Cell := Ask ⊕ Spot ⊕ Secret Λ
abbrev Cell.Ans : Cell Λ → Type := Two Ask.Ans (Two (fun _ => Vow) (Tools.Secret.Ans Λ))
def Cell.law : (z : Cell Λ) → PMF z.Ans := laws (laws Query.law Stream.dist) (laws (fun _ => unif _) (Tools.Secret.dist Λ))
variable {Λ}
/-- The party that calls the store. -/
def caller : Keygen.Links.Prim Λ → Party
  | .link i .. | .pad i .. | .tag i .. | .test i .. | .point i .. | .encrypt i .. | .decrypt i .. | .stored i .. | .masks i _
  | .errors i _ | .coinKey i .. | .vow i .. | .reveal i => i
  | .G _ => 0
/-- A stream shows once a party that holds its key has fallen. With the greater party first, it is under a key of the coordinator. -/
def Shown (C : Finset Party) : Secret Λ → Prop
  | .inl ((_, a, b), _) => b < a ∨ a ∈ C ∨ b ∈ C
  | .inr (.masks _ i) | .inr (.errors _ i _) | .inr (.opening _ i ..) | .inr (.coinKey i ..) => i ∈ C
/-- The cell of a stream for a party that holds keys of the coordinator for the peers of O. -/
def turned (O : Finset Party) (z : Λ.Paired Λ.Name Λ.Hist) : Λ.Paired Λ.Name Λ.Hist :=
  if z.1.2.1 ∈ O ∨ z.1.2.2 ∈ O then ((z.1.1, z.1.2.2, z.1.2.1), z.2) else z
variable (Λ) in
/-- The store, and for each party the peers whose keys were named. -/
abbrev Store := Ring Λ × (Party → Finset Party)
/-- Code of a party over the store, while the parties of C have fallen. read gives the oracles. -/
def running {Q α : Type} {R : Q → Type} (read : (z : Cell Λ) → Prog Q R z.Ans) (C : Finset Party) (p : Steps Λ α) (w : Store Λ) :
    Prog Q R (α × Store Λ) := p.serve (fun
  | .inl (.inl z), w => (·, w) <$> read (.inl (.inl (.inl z)))
  | .inl (.inr z), w => (·, w) <$> read (.inl (.inr z))
  | .inr x, w => (fun r => (r.1, r.2, match x with | .link i _ keys => update w.2 i {j ∈ C | keys j ≠ 0} | _ => w.2)) <$>
      (Ring.answer N ∅ x w.1).via fun
        | .inl (.inl (.inl z)) => read (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => read (.inl (.inr z))
        | .inl (.inr z) => read (.inr (.inl z)) | .inr (.inl z) => read (.inr (.inr (.inl (turned (w.2 (caller x)) z))))
        | .inr (.inr z) => read (.inr (.inr (.inr z)))) w

/-! ## The game -/
variable (Λ)
/-- The moves of signing, the calls of the streams and of G, an order to a party, a fall, and a look at a secret stream. The
call seat hands rows to one party. The game below refuses it, and the games for one party in Wired may take it. -/
inductive Call
  | move (x : Move (scheme F T N)) | stream (z : Stream) | hash (x : Spot) | order (i : Party) (o : Order Λ) | fall (i : Party)
  | look (z : Secret Λ) | seat (j : Party) (x : Held)
abbrev Call.Ans : Call Λ T N F → Type
  | move x => x.Reply | stream z => z.Ans | hash _ => Vow | order .. => Option Keygen.Links.Message
  | fall _ => Option (Seat Λ × State E × List (State E)) | look z => Option (Tools.Secret.Ans Λ z) | seat .. => Unit
/-- A move of signing runs if it calls an oracle or goes to a party that has stored. -/
def Open (s : Party → Seat Λ) : Move (scheme F T N) → Prop | .oracle _ => True | .step i .. => (s i).round = 32 | _ => False
abbrev Code := Prog (Cell Λ) (Cell.Ans Λ)
def onAsk {α : Type} (p : Keygen.Code α) : Code Λ α := p.via fun z => call (R := Cell.Ans Λ) (.inl z)
/-- Whether the engine has ended, the parties in key generation, the store, and the parties in signing with the record. -/
abbrev Stage := Bool × (Party → Seat Λ) × Store Λ × Config (scheme F T N) × List Entry
def answer : (x : Call Λ T N F ⊕ Names) → Stage Λ T N F → Code Λ (Tamper.Named (Call.Ans Λ T N F) Names x × Stage Λ T N F)
  | .inr σ, (b, s, w, g, l) => if b then pure ((), b, s, w, g, l) else do
      let d ← sample Keygen.Whole.Drawn.law; let u ← sample (unif (Party → Held)); let C := fallen T N F g
      pure ((), true, fun i => { s i with held := handed N C (mixed C σ u) d.whole i, round := 22 }, w, g, l)
  | .inl (.move x), (b, s, w, u) => if Open Λ T N F s x then (fun r => (r.1, b, s, w, r.2)) <$> onAsk Λ (signing T N F x u)
      else pure (refusal T N F x, b, s, w, u)
  | .inl (.stream z), u => (·, u) <$> call (Sum.inl (Sum.inr z))
  | .inl (.hash x), u => (·, u) <$> call (Sum.inr (Sum.inl x))
  | .inl (.order i o), (b, s, w, g, l) => let C := fallen T N F g
      if i ∉ honest N C then pure (none, b, s, w, g, l) else (fun y => (y.1.1, b, update s i y.1.2.2, y.2,
        y.1.2.1.elim g fun p => ⟨{ g.log with pub := p.table }, update g.state i (holding p), ()⟩, l)) <$>
        running N call C ((s i).step T N loads o) w
  | .inl (.fall i), (b, s, w, u) => if N ≤ i.val then pure (none, b, s, w, u) else
      (fun r => (r.1.map (s i, ·), b, s, w, r.2)) <$> onAsk Λ (signing T N F (.corrupt i) u)
  | .inl (.look z), u => if Shown (fallen T N F u.2.2.2.1) z then (fun y => (some y, u)) <$> call (Sum.inr (Sum.inr z)) else pure (none, u)
  | .inl (.seat ..), u => pure ((), u)
abbrev Adversary := Unit → Prog (Call Λ T N F ⊕ Names) (Tamper.Named (Call.Ans Λ T N F) Names) (Forgery types)
/-- The chance that A forges under the key of the last store. -/
def forge (A : Adversary Λ T N F) : ℝ := (Env.random (Cell.law Λ)).Pr do
  let r ← (A ()).serve (answer Λ T N loads F) (false, Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅),
    ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])
  let (_, s, _, g, l) := r.2
  ((∃ i, (s i).round = 32) ∧ ·) <$> onAsk Λ (onQuery ((model F T N).forged 4 (c.new T N F l) r.1 g))
end Graupel.Adaptive.Keygen.Wire
