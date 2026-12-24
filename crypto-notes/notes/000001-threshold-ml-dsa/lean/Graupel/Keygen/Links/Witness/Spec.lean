import Graupel.Keygen.Links.Statement.Stored
import Graupel.Keygen.Whole.Witness.Spec
/-! # Rounds 23 to 32 on real messages can end well and can be won, and echoes and pads do work

All parties of the committee are honest here, and the streams come from a random function. The coordinator relays, and no test on
loading is run. Each control cuts one part of the parties' code, and a coordinator then does what a claim forbids. No control ends in a
forgery, and none cuts the commitments, the last echo of round 22 or the capsules in the context of a key. No claim shows that the
stored key signs. -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Whole
open Whole.Control (rate)
variable (Λ : Tools) (T N : ℕ) {E : Evaluator} (F : Primitives E)

/-! ## The coordinator -/
abbrev Player := Prog (Call Λ T N F ⊕ Names) (Tamper.Named (Call.Ans Λ T N F) Names)
def order (i : Party) (o : Order Λ) : Player Λ T N F Message := (·.getD {}) <$> .ask (.inl (.inr (.inr (.inr (i, o))))) .ret
/-- Gives each party the common part p i, with the sealed points and the tags that the messages m hold for it. -/
def deliver (p : Party → Part) (m : Party → Message) : Player Λ T N F (Party → Message) :=
  each 128 fun i => order Λ T N F i (.reply (p i) (fun j => (m j).sealed i) fun j => (m j).tags i)
def total (m : Party → Message) : Padded := ∑ i, (m i).padded
/-- The same part for all parties, which joins the list l. -/
def common (p : (Party → Message) → Part) (y : List Part × (Party → Message)) : Player Λ T N F (List Part × (Party → Message)) :=
  (y.1 ++ [p y.2], ·) <$> deliver Λ T N F (fun _ => p y.2) y.2
/-- The view after the parts l. -/
def viewOf (l : List Part) : Player Λ T N F View := l.zipIdx.foldlM (fun v y => ((v.take (23 + y.2) (y.1.reply 0 0 0 0 0)).getD (pure v)).via fun
  | .inl z => .ask (.inl (.inl (.oracle z))) .ret | .inr z => .ask (.inl (.inr (.inl z))) .ret) .start
/-- The true sums, in rounds 23 to 31. -/
def sums : ℕ → (Party → Message) → Part
  | 23, m => .opened (total m).1 (total m).2.1 | 24, m => .sums (∑ i, (m i).rows.1) (∑ i, (m i).rows.2)
  | 26, m => .lengths (∑ i, (m i).shown) (fun r => (total m).2.2.1 (.second r)) fun r => (total m).2.2.1 (.third r)
  | 28, m => .digits fun d => (total m).2.2.1 (.digit d) | 29, m => .lists (total m).2.1 fun j => (m j).list
  | 30, m => .vows fun j => (m j).vow | 31, m => .openings fun j => (m j).opening | _, m => .coin (total m).2.1
/-- The relay up to the messages of round 23 + k. -/
def upTo (k : ℕ) : Player Λ T N F (List Part × (Party → Message)) := do
  let _ ← (.ask (.inr 0) .ret : Player Λ T N F Unit)
  let m ← each 128 fun i => order Λ T N F i (.begin default [] default 0)
  (List.range' 23 k).foldlM (fun y ι => common Λ T N F (sums ι) y) ([], m)
def relay : Player Λ T N F (List Part × (Party → Message)) := upTo Λ T N F 9
/-- A run, and then the forger with unbounded time of Graupel.Witness.RunSpec. -/
def forging (msg : Bytes) : Unit → Player Λ T N F (Forgery types) := fun _ => do
  let v ← viewOf Λ T N F (← relay Λ T N F).1
  (Graupel.Control.breaker F T N v.table.pk msg).via fun x => .ask (.inl (.inl x)) .ret
/-- A run that ends with some output. -/
def ends {β : Type} (p : Player Λ T N F β) : Unit → Player Λ T N F (Forgery types) := fun _ =>
  (fun _ => ⟨⟨View.start.table.pk, committee T N⟩, [], ⟨[], 0, 0⟩⟩) <$> p

/-! ## The game with a part cut out -/
/-- The game in which the calls of the parties to the key store pass through cut, and whose goal is a test on the engine's values, the
output and the last state. -/
def trial {β : Type} (cut : (x : Prim Λ) → Steps Λ x.Ans) (p : Player Λ T N F β) (test : Whole.Drawn → β → Floor Λ T N F → Prop) : ℝ :=
  let H := wire Λ T N ∅ (fun _ => True) F
  (Env.random H.ν).Pr do
    let d ← sample Whole.Drawn.law; let y ← H.init
    let answer : (x : H.Q ⊕ Names) → Bool × H.S → Prog H.Z H.V (Tamper.Named H.R Names x × Bool × H.S)
      | .inl x, s => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> ((front Λ T N ∅ (fun _ => True) F x s.2.1).via fun
          | .inl z => .ask (.inl z) .ret | .inr z => cut z).serve (below Λ N ∅) s.2.2
      | .inr σ, s => if s.1 then pure ((), s) else ((), true, ·) <$> H.enter (handed N ∅ σ d.whole) s.2
    (fun r => test d r.1 r.2.2.1) <$> p.serve answer (false, y.2)
variable {Λ}
/-- Each tag of the marked echoes passes. -/
def noEcho (mark : Echoed → Prop) : (x : Prim Λ) → Steps Λ x.Ans
  | .test i j e h t => if mark e then pure True else prim (.test i j e h t)
  | x => prim x
def noPads : (x : Prim Λ) → Steps Λ x.Ans | .pad _ _ _ x => pure x | x => prim x
variable (Λ)

/-! ## Three ways to cheat -/
/-- Party 0 gets another coin in round 27, and each party gets digit sums that pass K4 on its own weights. -/
def splitWeights : Player Λ T N F Unit := do
  let (l, m) ← upTo Λ T N F 4
  let p (i : Party) : Part := .coin ((total m).2.1 + if i = 0 then 1 else 0)
  let m ← deliver Λ T N F p m
  let digits (i : Party) := (fun (v : View) (d : Digit) =>
    (((d.1.total v.table v.bits v.weights v.shown).elim 0 fun y => Checks.digit y.valMinAbs d.2 : ℤ) : Moulin.Fp)) <$> viewOf Λ T N F (l ++ [p i])
  let J₀ ← digits 0; let J ← digits 1
  let _ ← deliver Λ T N F (fun i => .digits (if i = 0 then J₀ else J)) m
/-- Party 1 gets a list in which the commitment of party 0 is made anew, once party 0 has opened. -/
def splitVows : Player Λ T N F Unit := do
  let (_, m) ← upTo Λ T N F 7
  let hash (r : Digest) : Player Λ T N F Vow := .ask (.inl (.inr (.inr (.inl (Λ.sid default, 0, r))))) .ret
  let c (j : Party) := (m j).vow
  let o ← each 128 fun i => if i = 1 then pure {} else order Λ T N F i (.reply (.vows c) 0 0)
  let r := (o 0).opening; let y ← hash r; let y' ← hash (r + 1)
  let o := update o 1 (← order Λ T N F 1 (.reply (.vows (update c 0 (y'.1, y'.2 + (c 0).2 - y.2))) 0 0))
  let _ ← deliver Λ T N F (fun i => .openings fun j => (o j).opening + if i = 1 ∧ j = 0 then 1 else 0) o
/-- Party 0 alone gets the reply to round 24, and its message is read as the second coin. -/
def earlyCoin : Player Λ T N F Coin := do
  let (_, m) ← upTo Λ T N F 1
  (·.padded.2.1) <$> order Λ T N F 0 (.reply (sums 24 m) (fun j => (m j).sealed 0) 0)

/-! ## Claims -/
def Each (p : ∀ (_ : Tools) (_ _ : ℕ) (E : Evaluator), Primitives E → Prop) : Prop := ∀ Λ T N E F, 2 ≤ T → T ≤ N → N ≤ 128 → p Λ T N E F
/-- With nothing cut, this is the game of the claims. -/
def Same : Prop := ∀ Λ T N (E : Evaluator) (F : Primitives E) (A : Adversary Λ T N ∅ (fun _ => True) F) test,
  trial Λ T N F prim (A ()) (fun _ _ => test) = ending A test
/-- The relay makes all parties store the true t and true shares at least as often as both bits are 1 and the sizes pass, which is 1/11 or more. -/
def Ends : Prop := Each fun Λ T N _ F => Counted (C := ∅) (loads := fun _ => True) (ends Λ T N F (relay Λ T N F)) 0 0 1281 ∧
  rate T N ∅ (·.bit = 1) ≤ trial Λ T N F prim (relay Λ T N F) fun d _ s => (∀ i : Party, i.val < N → (s.1 i).round = 32) ∧
    s.2.1.log.pub.t = image s.2.1.log.pub.A d.made.s ∧ TrueShares T d.made (honest N ∅) fun i => (State.secrets (s.2.1.state i)).share
/-- The forger with unbounded time wins after such a run. -/
def Won : Prop := Each fun Λ T N _ F => ∀ msg, rate T N ∅ (·.bit = 1) ≤ (wire Λ T N ∅ (fun _ => True) F).chance N ∅ (forging Λ T N F msg)
/-- Without the echo of round 28 two parties list on different weights, and without those of rounds 30 and 31 two parties store on
different histories, about as often as a run ends well. -/
def NoEchoes : Prop := Each fun Λ T N _ F =>
  rate T N ∅ (·.bit = 1) ≤ trial Λ T N F (noEcho (· = .weights)) (splitWeights Λ T N F) (fun _ _ => Split) + 1 / 2 ^ 200 ∧
  rate T N ∅ (·.bit = 1) ≤ trial Λ T N F (noEcho (· ≠ .weights)) (splitVows Λ T N F) fun _ _ => Split
/-- Without the pads, the message of party 0 shows the coin before party 1 has taken the table, since the named shares of the others are 0
and the ideal engine gives it the whole coin. With the pads it does not. -/
def NoPads : Prop := Each fun Λ T N _ F => let seen (d : Whole.Drawn) (ω : Coin) (s : Floor Λ T N F) := ω = d.coin 1 ∧ (s.1 1).round = 24
  rate T N ∅ (·.bit = 1) ≤ trial Λ T N F noPads (earlyCoin Λ T N F) seen ∧
    trial Λ T N F prim (earlyCoin Λ T N F) seen ≤ 1 / Checks.P' ^ 12
end Graupel.Keygen.Links.Control
