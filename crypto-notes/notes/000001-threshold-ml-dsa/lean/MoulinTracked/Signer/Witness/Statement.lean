import MoulinTracked.Signer.Statement
import Moulin.Witness.Test
/-! # The premises can be met, and the game can be played and won

The constants of the three kits meet the premises of `General` on the test and on the dithers, and at both kits on lines all its premises
hold together. At each kit a caller can draw and make a block and have a response released, and at any kit a forgery can be accepted.
They win with tiny chances, whatever the nonce is. How often an honest attempt is released is not stated here. -/
noncomputable section
namespace MoulinTracked.Signer.Witness
open Common Moulin Classical
open IdealSigner (Oracle Caps Output)
open scoped ENNReal

/-- The tests are fair and the dithers leave smooth widths. This speaks of the variance, the thresholds, the window and the dithers.
It does not read the nonce, which enters through the rejection theorem alone. -/
def Met : Prop := (@Tested lines18 0.0546 7841 ∧ @Dithered lines18) ∧ (@Tested lines35 0.0573 7841 ∧ @Dithered lines35) ∧
  ∀ k, @Tested (four k) 0.06273 ⊤ ∧ @Dithered (four k)
variable [K : Kit]
/-- All premises of `General`, where each drawn block is charged. -/
def Premises (B0 : ℝ) (D : ℝ≥0∞) (a : ℕ) (s u e : ℝ) : Prop := 0 < K.source.variance ∧ 0 < K.source.split ∧ 2 ≤ a ∧ 0 ≤ s ∧ 0 ≤ u ∧
  0 ≤ e ∧ Tested B0 D ∧ Dithered ∧ Rejection.Bounded K.source B0 D (fun n Q ε => .ofReal ((1 + s) ^ n * (1 + u) ^ Q) ^ (1 / (a : ℝ)) *
    ε ^ (((a : ℝ) - 1) / a) + n * .ofReal e) (fun _ _ => True)
omit K in
/-- They hold together at both kits on lines. -/
def Premised : Prop := @Premises lines18 0.0546 7841 1680 (197 / 2 ^ 54) (395 / 2 ^ 65) (59 / 2 ^ 188) ∧
  @Premises lines35 0.0573 7841 464 (391 / 2 ^ 57) (111 / 2 ^ 65) (29 / 2 ^ 185)
/-- Code on the oracles, run through the signer's oracle calls. -/
def asking {β : Type} (p : Prog Oracle Oracle.Answer β) : Prog Call Call.Reply β := p.via fun z => call (Call.oracle z)
/-- The pick for the empty message, from `ρ`, `t` and the honest part of `w`. -/
def picking (rho : Rho) (t w : Vec 6 Fq) : Prog Oracle Oracle.Answer (Option Pick) := do
  let A ← call (Oracle.expandA rho); let mu ← digest (call <| Oracle.hash ·) (.of (rho, A) t) []
  pick (call <| Oracle.hash ·) A mu (rounded w 0 0)
/-- A caller that makes a key, draws and makes a block, computes the pick of attempt `j`, and tests on its challenge, or on
`other` if that is given. If a response is released on a challenge of weight 49, it guesses a fixed key that is spread over `[-4, 4]`. -/
def signer (j : Slot) (other : Option Poly) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let _ ← call (Call.draw 0); let _ ← call (Call.block 0 0); let w ← call (Call.commit 0 j [] 0 0)
  let p ← asking (picking (sd.getD 0).rho (reduceQ (t.elim 0 Prod.snd)) (w.getD 0))
  let c := other.getD (p.elim 0 Pick.c)
  let _ ← call (Call.test 0 j c); let z ← call (Call.release 0 j)
  pure ⟨none, if z.join.isSome ∧ ∑ i, c i ^ 2 = 49 then [Moulin.Witness.key] else []⟩
/-- The game in which the signer's key is `s`. -/
def started (s : Pair) (C : Caps) : Game Unit Call.Reply Output := Game.on Oracle.law (pure ((), s, State.empty))
  (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> answer C σ.1 x σ.2) fun o σ => wins (call <| Oracle.hash ·) .message o σ.2
/-- It meets the premises on calls and messages, and at each attempt of the block a response can be released when the signer holds
that key. -/
def Plays : Prop := ∀ j, (∀ i, Law.Calls Call.isOracle (signer j none i) 35) ∧ Sends Call.isOracle (signer j none) 8 ∧
  Moulin.Witness.key ∈ Stock.key.support ∧ 0 < (started Moulin.Witness.key ⟨0, 1, 1⟩).chance (signer j none) ∧
  0 < (game ⟨0, 1, 1⟩ .message).chance (signer j none)
def Signs : Prop := @Plays lines18 ∧ @Plays lines35 ∧ ∀ k, @Plays (four k)
/-- Control: with a cap of no attempts, or with a test on a polynomial of weight 49 that fails the filter and so is not
the pick, nothing is released. -/
def Refused : Prop := ∀ [Kit] j, (game ⟨0, 1, 0⟩ .message).chance (signer j none) = 0 ∧
  (game ⟨0, 1, 1⟩ .message).chance (signer j (some fun i => if i.val < 49 then 1 else 0)) = 0
/-- Control: a block that was not drawn is refused, and so is a second draw under one number. -/
def Undrawn : Prop := ∀ [Kit] C s no σ, (σ.drawn.lookup no = none → ∀ a, answer C s (.block no a) σ = pure (none, σ)) ∧
  (σ.drawn.lookup no ≠ none → answer C s (.draw no) σ = pure (none, σ))
/-- A caller that hands in a fixed signature on the empty message, with `z = 0` and no hints, after it commits to `msg`. -/
def forger (j : Slot) (msg : Bytes) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let _ ← call (Call.seed 0); let _ ← call Call.publish
  let _ ← call (Call.draw 0); let _ ← call (Call.block 0 0); let _ ← call (Call.commit 0 j msg 0 0)
  pure ⟨some ([], ⟨take 48 Moulin.Witness.answer, 0, fun _ => false⟩), []⟩
/-- Both games can be won by a forgery alone, the game on messages also after a commitment to another message. Control:
neither is won on a message that was committed to. -/
def Forges : Prop := ∀ [Kit] j, 0 < (game ⟨0, 1, 1⟩ .message).chance (forger j [0]) ∧ 0 < (game ⟨0, 0, 0⟩ .mu).chance (forger j [0]) ∧
  ∀ new, (game ⟨0, 1, 1⟩ new).chance (forger j []) = 0
/-- An adversary with one quantum call of `H`, on a register for two points. -/
def probing : Quantum.Attacker Unit Call Call.Reply Output where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start := Pi.single (fun _ => false, fun _ => 0, ()) 1
  tree _ := .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2)) (.ret ⟨none, []⟩)
/-- It meets the caps that `Holds` asks of quantum adversaries. -/
def Probes : Prop := ∀ [Kit], probing.Caps Call.isOracle 1 1 1 0 ∧ Sends Call.isOracle probing.shadow 0
/-- The source of `lines18` with each nonce set to 0. -/
def zero18 : Rejection.Source Lines.p18.Public Lines.p18.Secret 238 := ⟨fun _ _ _ => 0, 477308375200, 165⟩
/-- Control: `Tested` and `Dithered` read no nonce, and the rejection theorem does. It fails for the nonce 0 on one use, even at the
factor 1.0001 and the added term 0.0001. -/
def Needed : Prop := ¬ Rejection.Bounded zero18 0.0546 7841
  (fun _ _ ε => .ofReal 1.0001 * ε ^ ((1680 - 1) / 1680 : ℝ) + .ofReal 0.0001) fun n Q => n = 1 ∧ Q = 1
end MoulinTracked.Signer.Witness
