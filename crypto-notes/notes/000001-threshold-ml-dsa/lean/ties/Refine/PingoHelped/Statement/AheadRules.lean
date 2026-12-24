import Refine.PingoHelped.Statement.AheadSteps
/-! # Helpers ahead: the order of steps on a block and the spending of a series, in one pool -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
variable {Γ : Family}

def Block.rank : Block → ℕ
  | .rooted .. => 0 | .committed .. => 1 | .bound .. => 2 | .scored .. => 3 | .proved .. => 4 | .coined .. => 5 | .folded .. => 6
  | .opened .. => 7 | .used => 8
/-- The eight steps of a block, with what the caller gives them. -/
def Holder.steps (H : Holder Γ) (O : Outside) (u : Bytes) (own : Option Bytes) : List (Bytes → Stage → Option (Except Abort Bytes × Stage)) :=
  let same (r : Ready) (_ : ℕ) := r
  [blocking same (H.commit O · · u), blocking same (H.reveal · · own), blocking same (H.score O · · u), H.proving O, blocking same (H.coin O),
    blocking same fun _ _ => H.second, blocking same (H.opening O), blocking same H.answer]

/-- On a ready pool, step number i (Reveal past the test of an approval) replies only on a block of rank at most i and leaves it at a rank
above i, a refusal on a block uses it up, each other block stays or is used up, and a spent series stays spent. -/
def Once : Prop := ∀ (Γ : Family) (H : Holder Γ) O u own r request y s, let b := number (request.take 2)
  ∀ i : ℕ, ∀ f ∈ (H.steps O u own)[i]?, f request (.ready r) = some (y, s) → ∃ r', s = .ready r' ∧
    (r' = r ∧ (request.length < 2 ∨ r.x.blocks.length ≤ b) ∧ ¬ y.isOk ∨
      if y.isOk then (r.x.blocks[b]!).rank ≤ i ∧ i < (r'.x.blocks[b]!).rank else r'.x.blocks[b]! = .used) ∧
    (∀ a ≠ b, r'.x.blocks[a]! = r.x.blocks[a]! ∨ r'.x.blocks[a]! = .used) ∧ ∀ n : ℕ, r.x.series[n]! = none → r'.x.series[n]! = none
/-- Prove replies only in a series that is not spent. On a block that is Scored it spends the series and uses all its other blocks up,
whatever follows. -/
def Spends : Prop := ∀ (Γ : Family) (H : Holder Γ) O r r' request y, let b := number (request.take 2); let n := b / H.Z.blocks
  H.proving O request (.ready r) = some (y, .ready r') → (y.isOk → r.x.series[n]! ≠ none) ∧
    (2 ≤ request.length → (r.x.blocks[b]!).rank = 3 → r'.x.series[n]! = none ∧ ∀ a ≠ b, a / H.Z.blocks = n → r'.x.blocks[a]! = .used)
/-- Step number i replies only on a block of rank i, and Open in the plain form also on rank 4. -/
def InTurn : Prop := ∀ (Γ : Family) (H : Holder Γ) O u own r request y s, let b := number (request.take 2)
  ∀ i : ℕ, ∀ f ∈ (H.steps O u own)[i]?, f request (.ready r) = some (y, s) → y.isOk → (r.x.blocks[b]!).rank = i ∨ i = 6 ∧ H.Z.coin = false ∧ (r.x.blocks[b]!).rank = 4
/-- A step that replies leaves the next rank. -/
def Next : Prop := ∀ (Γ : Family) (H : Holder Γ) O u own r request y s, let b := number (request.take 2)
  ∀ i : ℕ, ∀ f ∈ (H.steps O u own)[i]?, f request (.ready r) = some (y, s) → y.isOk →
    2 ≤ request.length ∧ ∃ r', s = .ready r' ∧ (r'.x.blocks[b]!).rank = i + 1
/-- ahead and close leave a spent series spent, and each block as it is or used up. Reveal changes nothing unless (D7) passes (Refines adds its test of the description), and it replies
only on the own commitment, with a content that hashes the mu of the approval. -/
def Stays : Prop := ∀ (Γ : Family) (H : Holder Γ) r,
  (∀ n, ∀ s ∈ [(Holder.ahead n (.ready r)).2, H.close n (.ready r)], ∃ r', s = .ready r' ∧ (∀ a : ℕ, r.x.series[a]! = none → r'.x.series[a]! = none) ∧
    ∀ b : ℕ, r'.x.blocks[b]! = r.x.blocks[b]! ∨ r'.x.blocks[b]! = .used) ∧
  ∀ kid set signers party ctx msg request y s, H.approve kid set signers party ctx msg request (.ready r) = some (y, s) →
    (¬ (kid = H.K.kid ∧ set = H.K.signers ∧ signers = H.K.active ∧ party = H.party) → y = .error .Refused ∧ s = .ready r) ∧
    (y.isOk → let b := number (request.take 2); ∃ a sd cm mu cms padded, muOf H.K.tr ctx msg = some mu ∧ r.x.blocks[b]! = .committed a sd cm ∧
      (cms.drop (64 * H.K.j)).take 64 = cm ∧ y = .ok sd ∧
      s = .ready (Holder.put r b (.bound a (Refine.Pingo.content r.tr b mu cms (sumName r.x.pid b padded)) mu cms padded)))

end Refine.PingoHelped.Ahead
