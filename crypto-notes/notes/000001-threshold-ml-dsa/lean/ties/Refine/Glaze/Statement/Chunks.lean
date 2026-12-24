import Refine.Glaze.Statement.Pairs
import Refine.Glaze.Statement.Recoded
/-! # The stream of the coefficients, read in chunks

In Statement/Bytes a call at the label of the coefficients of the MAC check shows L bytes and costs 2^16 typed calls. Here the
adversary names how much it reads, c + 1 chunks of 96 bytes, and the call is charged c + 1. There is no cap at 2^16. One
permutation of Keccak gives 136 bytes, which cost 2. A caller that reads on pays again for the first chunks, so one that doubles
its reads pays 1 to about 2.5 bits over its permutations. The stream falls into segments, each of which draws the 12 elements of one attempt from at least 96 bytes. thinned A
asks the values of the first c + 1 attempts alone and draws their segments, from a conditional law for which no program is given.
Other calls still show L bytes at the cost one, and thinned draws up to 3 L bytes for each. No code is refined here. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Prog Two Pair Dig call sample)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- The calls on each path cost at most n in all. -/
def CostsAtMost {Q α : Type} {A : Q → Type} (cost : Q → ℕ) : Prog Q A α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, CostsAtMost cost (k b) n
  | .ask x k, n => cost x ≤ n ∧ ∀ r, CostsAtMost cost (k r) (n - cost x)
def coefficientsAt (s : Dig) : Spot := ("glaze/check-coefficients", Glaze.strings [str s])
/-- A call of Statement/Bytes at another place, or a seed and a count of chunks. -/
abbrev Asked₈ (Y : Setup) := {y : Asked Y // ∀ s, y ≠ .inl (.inr (coefficientsAt s))} ⊕ Dig × ℕ
abbrev Shown₈ (Y : Setup) : Asked₈ Y → Type := Two (fun y => Shown₆ Y y.1) fun _ => Fin Y.L → Fin 256
abbrev Chunker (Y : Setup) := (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Asked₈ Y) (Shown₈ Y) (Bytes × Bytes)
def Asked₈.cost : Asked₈ Y → ℕ | .inl y => y.1.isLeft.toNat | .inr x => x.2 + 1
def Asked₈.isMove : Asked₈ Y → Bool | .inl y => y.1.isRight | .inr _ => false
/-- The first c + 1 chunks. -/
def upTo {L : ℕ} (c : ℕ) (x : Fin L → Fin 256) (j : Fin L) : Fin 256 := if j.val < 96 * (c + 1) then x j else 0
/-- The same adversary in the game of Statement/Bytes, where it drops the other bytes. -/
def Chunker.wide (A : Chunker Y) : Reader Y := fun x => (A x).via fun
  | .inl y => call (R := Shown₆ Y) y.1
  | .inr (s, c) => upTo c <$> call (R := Shown₆ Y) (.inl (.inr (coefficientsAt s)))

/-- The law of 12 elements with the bytes from which they are drawn. -/
def segments : PMF (List F × Bytes) :=
  let m (a : List F × Bytes) := flows {f | ∃ j, drawF f 12 0 = some (a.1, j) ∧ Mldsa.read f 0 j = a.2}
  if h : HasSum m 1 then ⟨m, h⟩ else .pure default
def weightOf (l : List F) (j : Fin 4) (e : Fin 3) : Score := field.symm (l.getD (3 * j + e) 0)
/-- A segment of a stream, or its bytes after all segments. -/
abbrev Piece := Dig × Option (Fin (2 ^ 16))
def Piece.drawn : Piece → Prog (Y.Point ⊕ Move Y) (Tells Y) Bytes
  | (s, some n) => call (R := Tells Y) (.inl (weightAt s n)) >>= fun v => sample ((Common.given segments (weightOf ·.1 = v)).map (·.2))
  | (_, none) => sample ((Common.unif (Fin Y.L → Fin 256)).map str)
def chunksOf (L : ℕ) (s : Dig) (c : ℕ) : Prog Piece (fun _ => Bytes) (Fin L → Fin 256) := do
  let x ← Common.each (min (c + 1) (2 ^ 16)) fun n => call (R := fun _ : Piece => Bytes) (s, some (n.castLE (min_le_right ..)))
  let tail ← if 2 ^ 16 ≤ c then call (R := fun _ : Piece => Bytes) (s, none) else pure []
  pure (upTo c (cut L ((List.ofFn x).flatten ++ tail)))
/-- Pieces are drawn once and kept, and all other calls go to filling. -/
def thinning : (y : Asked₈ Y) → ((Place Y → Option (List (Fin Y.L → Fin 256))) × (Spot → Option (Fin Y.L → Fin 256))) × (Piece → Option Bytes) →
    Prog (Y.Point ⊕ Move Y) (Tells Y) (Shown₈ Y y ×
      ((Place Y → Option (List (Fin Y.L → Fin 256))) × (Spot → Option (Fin Y.L → Fin 256))) × (Piece → Option Bytes))
  | .inl y, t => (fun r => (r.1, r.2, t.2)) <$> filling y.1 t.1
  | .inr (s, c), t => (fun r => (r.1, t.1, r.2)) <$>
      (chunksOf Y.L s c).serve (fun p u => (fun b => (b, update u p (some b))) <$> (u p).elim p.drawn pure) t.2
def thinned (A : Chunker Y) : Listener Y := fun x => Prod.fst <$> (A x).serve thinning ((fun _ => none, fun _ => none), fun _ => none)

/-- **Chunks cost what they read.** -/
def Chunked : Prop := ∀ (Y : Setup) (K : Funs Y) (A : Chunker Y), Y.ρ ∈ rows →
  Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (toModel K (recoded K.φ (filled A.wide))) =
    Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (toModel K (recoded K.φ (thinned A))) ∧
  ∀ q M x, CostsAtMost Asked₈.cost (A x) q → Common.Law.Calls Asked₈.isMove (A x) M →
    (Common.Law.Calls Sum.isLeft (A.wide x) q ∧ Common.Law.Calls Sum.isRight (A.wide x) M) ∧
    Common.Law.Calls Sum.isLeft (thinned A x) q ∧ Common.Law.Calls Sum.isRight (thinned A x) M

end Refine.Glaze.Play
