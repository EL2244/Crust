import Refine.Glaze.Statement.Bytes
/-! # Masks of 80 bits, counted by answered blocks

Unbiased charges each call of a mask. Here the adversary unmask B answers the calls of masks that B makes from a table of its
own, and mends each response by the masks of the pairs that hold a corrupt party. So B's calls are not charged, and it gains
by them only if a call names the key of two honest parties or two keys are equal. The claim charges 380 masks for each of the
Qs blocks that may be answered: 19 at each of 20 parties. At Qs = 2^64 and the order 2^14 the factor is below 1 + 2^-22. The draws
for the private table are not counted. The keys of pairs are uniform and read by the game's oracles alone, where the crate's
dealer draws them from seeds and the crate hashes them for its engine and its entries too. No code is refined here. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Prog Two Dig call aside)
open Common.Threshold (Adversary Forgery)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- Key, content and attempt. -/
abbrev MaskAt := B32 × Dig × ℕ
def maskPoint (x : MaskAt) : Y.Point := .inl (.inr (.inl (.inl (.mask x.1 x.2.1 x.2.2))))
def maskLaw (Y : Setup) (x : MaskAt) : PMF Response := biased (maskPoint (Y := Y) x)
/-- The set of each pool, and content and attempt of each proved block, as the replies show them. -/
abbrev Marks (Y : Setup) := (Party Y.ρ → B32 → Finset (Party Y.ρ)) × (Party Y.ρ → B32 → ℕ → Dig × ℕ)
abbrev Mending (Y : Setup) := Prog (Common.Threshold.Move Y.S ⊕ MaskAt) (Two Common.Threshold.Move.Reply fun _ => Response)
def passOn (x : Common.Threshold.Move Y.S) : Mending Y x.Reply := call (R := Two _ fun _ => Response) (.inl x)
def ownMask (x : MaskAt) : Mending Y Response := call (R := Two Common.Threshold.Move.Reply fun _ => Response) (.inr x)
def gameMask (x : MaskAt) : Mending Y Response := passOn (.oracle (maskPoint x))
/-- The notes after the reply y of party i to the input x. -/
def Marks.next (t : Marks Y) (i : Party Y.ρ) : In₂ Y.G → Said₂ Y.G → Marks Y
  | .pool1 id S _, .line _ => (update t.1 i (update (t.1 i) id S), t.2)
  | .prove id b k _, .proved (.proved ct ..) _ =>
    (t.1, update t.2 i (update (t.2 i) id (update (t.2 i id) b (ct, Glaze.Game.number b k))))
  | _, _ => t
def shifted (d : Response) : Said₂ Y.G → Said₂ Y.G | .inner (.response z) => .inner (.response (z + d)) | y => y
/-- Calls of masks go to the private table. A response loses the game's masks of corrupt pairs and gains the private ones. -/
def mending (key : Party Y.ρ → Party Y.ρ → B32) : (x : Common.Threshold.Move Y.S) → Marks Y → Mending Y (x.Reply × Marks Y)
  | .oracle (.inl (.inr (.inl (.inl (.mask k ct n))))), t => (·, t) <$> ownMask (k, ct, n)
  | .step i run (.inr (x, os)), t => do
    let y ← passOn (.step i run (.inr (x, os)))
    let d ← match x with
      | .answer id b _ => signed (Γ := Y.G) (t.1 i id) i <$> forMembers (Γ := Y.G) (((t.1 i id).erase i).filter (· ∈ Y.C)) 0 fun l => do
        pure ((← ownMask (key l i, t.2 i id b)) - (← gameMask (key l i, t.2 i id b)))
      | _ => pure 0
    pure (y.map fun y => ((shifted d y.1.1, y.1.2), y.2), y.elim t fun y => t.next i x y.1.1)
  | x, t => (·, t) <$> passOn x
def unmask {α : Type} (B : Adversary Y.S α) : Adversary Y.S α := fun x => aside (maskLaw Y)
  (Prod.fst <$> (B x).serve (mending fun l => (x.2 l).elim 0 (·.1.1.1.2.2.pair)) (fun _ _ => ∅, fun _ _ _ => 0))

/-- **Masks of 80 bits give way to uniform masks**, at each order a up to 2^14, for q calls of oracles and M other moves. -/
def Unmasked : Prop := ∀ (Y : Setup) (B : Adversary Y.S _) (q M : ℕ) (a : ℝ), Y.ρ ∈ rows → 1 < a → a ≤ 2 ^ 14 →
  (∀ x, Common.Law.Calls (·.isOracle) (B x) q ∧ Common.Law.Calls (!·.isOracle) (B x) M) →
  Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) B ≤ 400 * (q + 2 ^ 10) / 2 ^ 256 + Real.exp (380 * Y.n.Qs * a / 2 ^ (108.8 : ℝ)) *
    Y.model.adv (.random (Streams.oracles Y.N)) Y.C (Y.model.unapproved 0) (unmask B) ^ (1 - 1 / a) ∧
  ∀ x, Common.Law.Calls (·.isOracle) (unmask B x) (q + 19 * M) ∧ Common.Law.Calls (!·.isOracle) (unmask B x) M
/-- Control: at each row some game is won by three calls and no move, on all laws of the oracles. In the proof the dealer passes
the key zero alone. -/
def WonMasked : Prop := ∀ ρ ∈ rows, ∃ (Y : Setup) (B : Adversary Y.S _), Y.ρ = ρ ∧
  (∀ x, Common.Law.Calls (·.isOracle) (B x) 3 ∧ Common.Law.Calls (!·.isOracle) (B x) 0) ∧
  ∀ ν, Y.model.adv (.random ν) Y.C (Y.model.unapproved 0) B = 1

end Refine.Glaze.Play
