import MoulinHelped.Adaptive.Proof.PatchPlan
import MoulinHelped.Adaptive.Static.Proof.Programs.Plan
import MoulinHelped.Adaptive.Static.Proof.Redraw.SwapBase
/-! # The solution of the patch's linear system, written out

Each output of a key generation or plain batch has a kept value of its own, so the move of that value is the move of the output. The
autocorrelation is the inverse transform of 128 kept values, so these move by the transform of its move. Three random values of the
check then undo what the move does to the last product, and the blinds undo what it does to the degree tests. All else stays. -/
open Moulin MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {β : Type}


/-- The results r of the relations c, where the kept masks start at place n. -/
def Placed : List (Relation Affine) → ℕ → List (Fp × Affine) → Prop
  | [], _, r => r = []
  | _ :: _, _, [] => False
  | x :: c, n, y :: r => if x.mask = some true then y.2 = cell true n + y.1 • 1 ∧ Placed c (n + 1) r else Placed c n r
/-- If the kept masks start at place n, each result meets last with the next unused place. -/
def Program.Lays : Program Affine β → ℕ → (ℕ → β → Prop) → Prop
  | .done b, n, last => last n b
  | .fail, _, _ => True
  | .step c k, n, last => ∀ r, Placed c n r → (k r).Lays (n + masksOf c true) last
/-- The first s rounds take no kept mask. -/
def Program.Waits : ℕ → Program Affine β → Prop
  | s + 1, .step c k => masksOf c true = 0 ∧ ∀ r : List (Fp × Affine), r.length = c.length → (k r).Waits s
  | _, _ => True
/-- No round takes a kept mask. -/
def Program.Plain (p : Program Affine β) : Prop := ∀ s, p.Waits s
/-- The program has a round, or aborts. -/
def Program.Moves (p : Program Affine β) : Prop := ∀ b, p ≠ .done b
/-- The c values of x are the kept values from place n on, up to constants. -/
def Cells (n c : ℕ) (x : ℕ → Affine) : Prop := (∀ i < c, ∃ y : Fp, x i = cell true (n + i) + y • 1) ∧ ∀ i ≥ c, x i = 0

namespace Patch
/-- The sizes of the outputs of a key generation mod P. -/
def sizeMake : Output → ℕ | .key => 2944 | .quotient => 1536 | .testBits => 2 | .tieMask => 21 | .seedCoin => 12 | .macKeys => 2968 | .tagTest => 56 | _ => 0
/-- The sizes of the outputs of a batch mod P, with c MAC keys and masks. -/
def sizeBatch (c : ℕ) (told : ℕ → Option (ℕ → Fp)) : Output → ℕ
  | .keyMask => 2816 | .macKeys => c | .nonce τ => if (told τ).isSome then 2816 else 0 | .cross τ => if (told τ).isSome then 256 else 0
  | .noise τ => if (told τ).isSome then 121 else 0 | _ => 0
/-- The move keptMake moves the outputs of a key generation by total. -/
def LaidMake : Prop := ∀ (r : Row) (e : ℕ → Affine), (keygenProgram r (cell true) e).Lays 5665 fun _ out =>
  ∀ (total : OutputShares) (U : Dealt), (∀ x k, sizeMake x ≤ k → (total x k).1 = 0) → (∀ n < 13171, U true n = (keptMake total n).1) →
    ∀ x k, (out.shared x k).linear U = (total x k).1
/-- The move keptBatch, with the move of the MAC keys and masks after it, moves the outputs of a batch by total. -/
def LaidBatch : Prop := ∀ (r : Row) (e : ℕ → Affine) (K c : ℕ) (live : List ℕ), c = 4 + 1284 * K → 4 ≤ K → K ≤ 32 → live.Nodup → live.length = K → (∀ c ∈ live, c < 2 * K) →
  (batchProgram r (cell true) e K (live.getD · 0)).Lays (5632 * K + 2816) fun _ out =>
  ∀ (total : OutputShares) (U : Dealt), (∀ x k, sizeBatch c out.revealed x ≤ k → (total x k).1 = 0) →
    (∀ n < 6130 * K + 2816, U true n = (keptBatch K live total n).1) → (∀ n < c, U true (6130 * K + 2816 + n) = (total .macKeys n).1) →
    ∀ x k, (out.shared x k).linear U = (total x k).1
/-- The move of the plain values keeps the challenges and the last three values of the check. -/
def ChecksKept : Prop := ∀ (P : Plan) (y : Course) (u : ℕ → Fp) (U : Dealt), P.Sized → (∀ e ∈ Icc 1 P.k2, y.r₂ ≠ (e : Kp)) →
  (∀ c ∈ y.seen, Below P.top c.1.2 ∧ ∀ z ∈ c.1.1, Below P.top z.1 ∧ Below P.top z.2) → (∀ n < P.kept, U true n = u n) →
  (∀ n < P.signs + P.masks + 8 * P.quads, U false n = plainMove P y u n) →
  (∀ n < 3, P.coin U n = P.coin 0 n) ∧ lastThree P y U = lastThree P y 0
end Patch
end MoulinHelped.Adaptive
