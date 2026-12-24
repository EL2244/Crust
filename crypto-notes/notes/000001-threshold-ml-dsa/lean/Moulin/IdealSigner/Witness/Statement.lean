import Moulin.IdealSigner.Statement
import Moulin.Witness.Test
/-! # The game can be played and won

These callers show that the premises can be met, and that a key can be kept, a response released and a forgery accepted.
They win with tiny chances. How often an honest attempt is released is not stated here. -/
noncomputable section
namespace Moulin.IdealSigner.Witness
open Common Classical

/-- Code on the oracles, run through the signer's oracle calls. -/
def asking {β : Type} (p : Prog Oracle Oracle.Answer β) : Prog Call Call.Reply β := p.via fun z => call (Call.oracle z)
/-- The pick for the empty message, from `ρ`, `t` and the honest part of `w`. -/
def picking (rho : Rho) (t w : Vec 6 Fq) : Prog Oracle Oracle.Answer (Option Pick) := do
  let A ← call (Oracle.expandA rho); let mu ← digest (call <| Oracle.hash ·) (.of (rho, A) t) []
  pick (call <| Oracle.hash ·) A mu (rounded w 0 0)
/-- A caller that makes a key and one attempt at the size `k`, computes the pick, and tests on its challenge, or on `other` if
that is given. If a response is released on a challenge of weight 49, it guesses a fixed key that is spread over `[-4, 4]`. -/
def signer (k : Size) (other : Option Poly) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let _ ← call (Call.block (0, k) 0); let w ← call (Call.commit (0, k) 0 [] 0 0)
  let p ← asking (picking (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd)) (w.getD 0))
  let c := other.getD (p.elim 0 Pick.c)
  let _ ← call (Call.test (0, k) 0 c); let z ← call (Call.release (0, k) 0)
  pure ⟨none, if z.join.isSome ∧ ∑ i, c i ^ 2 = 49 then [Moulin.Witness.key] else []⟩
/-- The game in which the signer's key is `s`. -/
def started (s : Pair) (C : Caps) : Game Unit Call.Reply Output := Game.on Oracle.law (pure ((), s, State.empty))
  (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> answer C σ.1 x σ.2) fun o σ => wins (call <| Oracle.hash ·) .message o σ.2
/-- It meets the premises of `Classical` at both sizes, and a response can be released when the signer holds that key. -/
def Signs : Prop := ∀ k, Range ⟨0, 1, 1⟩ 2 ∧ (∀ i, Law.Calls Call.isOracle (signer k none i) 35) ∧
  Sends Call.isOracle (signer k none) 7 ∧ Moulin.Witness.key ∈ Stock.key.support ∧
  0 < (started Moulin.Witness.key ⟨0, 1, 1⟩).chance (signer k none) ∧ 0 < (game ⟨0, 1, 1⟩ .message).chance (signer k none)
/-- Control: with a cap of no attempts, or with a test on a polynomial of weight 49 that fails the filter and so is not
the pick, nothing is released. -/
def Refused : Prop := ∀ k, (game ⟨0, 1, 0⟩ .message).chance (signer k none) = 0 ∧
  (game ⟨0, 1, 1⟩ .message).chance (signer k (some fun i => if i.val < 49 then 1 else 0)) = 0
/-- A caller that hands in a fixed signature on the empty message, with `z = 0` and no hints, after it commits to `msg`. -/
def forger (msg : Bytes) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let _ ← call (Call.seed 0); let _ ← call Call.publish
  let _ ← call (Call.block (0, .small) 0); let _ ← call (Call.commit (0, .small) 0 msg 0 0)
  pure ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩
/-- Both games can be won by a forgery alone, the game on messages also after a commitment to another message. Control:
neither is won on a message that was committed to. -/
def Forges : Prop := 0 < (game ⟨0, 1, 1⟩ .message).chance (forger [0]) ∧ 0 < (game ⟨0, 0, 0⟩ .mu).chance (forger [0]) ∧
  ∀ new, (game ⟨0, 1, 1⟩ new).chance (forger []) = 0
/-- An adversary with one quantum call of `H`, on a register for two points. -/
def probing : Quantum.Attacker Unit Call Call.Reply Output where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start := Pi.single (fun _ => false, fun _ => 0, ()) 1
  tree _ := .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2)) (.ret ⟨none, []⟩)
/-- It meets the caps that `Quantum` and `Figure` ask for. -/
def Probes : Prop := probing.Caps Call.isOracle 1 1 1 0 ∧ Sends Call.isOracle probing.shadow 0
end Moulin.IdealSigner.Witness
