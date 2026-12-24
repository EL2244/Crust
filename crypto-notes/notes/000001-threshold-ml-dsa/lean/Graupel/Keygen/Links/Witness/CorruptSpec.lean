import Graupel.Keygen.Links.Witness.Spec
/-! # Rounds 23 to 32 on real messages can end well and can be won with corrupt parties

The coordinator is the relay of Spec, which names the share 0 for each corrupt party and the key 0 for each pair with a corrupt
party. It plays each corrupt party with the parties' own code. The streams come from a random function, and no test on loading is run.
True shares ask nothing if fewer than T parties are honest, and no claim shows that the stored key signs. -/
noncomputable section
namespace Graupel.Keygen.Links.Control
open Classical Finset Function Common Common.Threshold Whole
open Whole.Control (rate)
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) {E : Evaluator} (F : Primitives E)

/-- Tapes whose bytes are all 255. They give draws of 0. -/
def full : Coins := (fun _ _ _ => 255, fun _ _ _ => 255, fun _ => 255, fun _ => 255)
/-- The key store of the coordinator calls the oracles and G through the game, and takes its coins from these tapes. It holds the
keys of all its pairs, so it never asks for the stream of a pair. -/
def supplied : (z : Public ⊕ Λ.Secret Λ.Name Λ.Hist) → Player Λ T N F (Two Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl (.inl (.inl z)) => .ask (.inl (.inl (.oracle z))) .ret
  | .inl (.inl (.inr z)) => .ask (.inl (.inr (.inl z))) .ret
  | .inl (.inr x) => .ask (.inl (.inr (.inr (.inl x)))) .ret
  | .inr (.inl _) => pure 0
  | .inr (.inr _) => pure full
/-- An order to a corrupt party runs on a seat of the coordinator. All other calls go to the game. -/
def playing : (x : Call Λ T N F ⊕ Names) → (Party → Seat Λ) × Ring Λ →
    Player Λ T N F (Tamper.Named (Call.Ans Λ T N F) Names x × (Party → Seat Λ) × Ring Λ)
  | .inl (.inr (.inr (.inr (i, o)))), (s, w) => if i ∈ C then (fun y => (y.1.1, update s i y.1.2.2, y.2)) <$>
        (((s i).step T N (fun _ => True) o).serve (below Λ N univ) w).via (supplied Λ T N F)
      else .ask (.inl (.inr (.inr (.inr (i, o))))) fun r => .ret (r, s, w)
  | x, u => .ask x fun r => .ret (r, u)
/-- The coordinator p, which also plays the corrupt parties. Their seats hold the share 0 and wait at round 22. -/
def joining {β : Type} (p : Player Λ T N F β) : Player Λ T N F β :=
  Prod.fst <$> p.serve (playing Λ T N C F) (fun i => { Seat.blank i with round := 22 }, ⟨default, 0, fun _ => none⟩)

/-- One statement for each committee and each set of fewer than T corrupt members. -/
def Committees (p : ∀ (_ : Tools) (_ _ : ℕ) (_ : Finset Party) (E : Evaluator), Primitives E → Prop) : Prop :=
  ∀ Λ T N C E F, T ≤ N → N ≤ 128 → #C < T → (∀ c ∈ C, c.val < N) → p Λ T N C E F
/-- The relay makes all honest parties store the true t and true shares at least as often as both bits are 1 and the sizes pass, which
is 1/11 or more. For each corrupt party it calls the oracles 30 times and G 1,290 times at most. -/
def EndsWithCorrupt : Prop := Committees fun Λ T N C _ F =>
  let A : Adversary Λ T N C (fun _ => True) F := ends Λ T N F (joining Λ T N C F (relay Λ T N F))
  Counted A (30 * #C) (1290 * #C) 1281 ∧ rate T N C (·.bit = 1) ≤ (wire Λ T N C (fun _ => True) F).trial N C A fun κ s =>
    (∀ i ∈ honest N C, (s.1.1 i).round = 32) ∧ s.1.2.1.log.pub.t = image s.1.2.1.log.pub.A κ.s ∧
      TrueShares T κ (honest N C) fun i => (State.secrets (s.1.2.1.state i)).share
/-- The forger with unbounded time wins after such a run, with ten more calls of oracles. -/
def WonWithCorrupt : Prop := Committees fun Λ T N C _ F => ∀ msg,
  let A : Adversary Λ T N C (fun _ => True) F := fun _ => joining Λ T N C F (forging Λ T N F msg ())
  Counted A (30 * #C + 10) (1290 * #C) 1281 ∧ rate T N C (·.bit = 1) ≤ (wire Λ T N C (fun _ => True) F).chance N C A
end Graupel.Keygen.Links.Control
