-- Counterpart under static corruption: `MoulinHelped.Model.Fast`.
import MoulinHelped.Model.MacField
import MoulinHelped.Adaptive.Static.Model.Online
/-! # The deposit and the four-round online phase

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

After a batch is ready, each holder forms its share of products of MAC keys with the values that signing will read.
The share of a holder that is no dealer is its pad alone.
Helpers deposit their shares with the coordinator and may leave. The T signers then sign in four rounds, each a padded
sum. The sums are not tested in the open. A false w makes each signer's private verdict nonzero, and a false v or a
rejected attempt leaves z under a uniform mask. So a lie spoils attempts and reveals nothing, but it blames no one. -/
open Moulin MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
variable {G : Setup} (t : Task G) (i : Party G)

/-- The MAC keys and masks of attempt τ. -/
def macOf (τ : ℕ) (o : OutputShares) : Vals := skip (4 + 1284 * τ, 1536 + (8 + 8 * #t.signers) * τ) (o .macKeys)
/-- The part of the deposit that serves attempt τ. -/
def depositOf (τ : ℕ) (o : OutputShares) : Vals := skip (512 + 2788 * τ, (8 + 8 * #t.signers) * τ) (o .part)
/-- The inner product of 192 elements of the field of degree 8 over F_q, which authenticates w. -/
def inner (x y : Vals) : Vals := MacField.narrow (0, ∑ e ∈ range 192, (MacField.element x e).2 * (MacField.element y e).2)
/-- Each masking key of attempt τ times x. -/
def macTimes (τ : ℕ) (o : OutputShares) (x : K × MacField.Kq) : Vals := MacField.byCoef (320, #t.signers) fun e => MacField.element (macOf t τ o) (e + 1) * x
/-- The values of attempt τ that the MAC on v covers: the cross products, E + r and the cell bits. The autocorrelation of the key is covered once for the batch. -/
def authenticated (d : ℕ → Fp) (τ : ℕ) (o : OutputShares) (k : ℕ) : Fp := if k < 256 then (o (.cross τ) k).1 +
  ∑ b ∈ range 11, scaleOf t.row b * slot d b (255 - k) * slot (fun g => (o (.nonce τ) g).1) b k else (o (.noise τ) (k - 256)).1
/-- A share of A times the rounding mask of attempt τ. -/
def imaged (A : Common.Mat) (τ : ℕ) (o : OutputShares) : ℕ → Common.Fq := nth (imageOf A fun k => (o (.nonce τ) k).2)
/-- The products of the deposit for attempt τ: the MACs on the values behind v and on w, and the masking keys times the masks. -/
def attemptProducts (p : ReadyBatch) (o : OutputShares) (τ : ℕ) : Vals := cat (1508, 8) (ofP (fun k => (o .macKeys (k / 377)).1 * authenticated t p.maskedKey τ o (k % 377)) +
  inner (o .macKeys) (ofQ (imaged p.A τ o))) (macTimes t τ o (MacField.wide (macOf t τ o)))
/-- All products of the deposit. -/
def depositProducts (p : ReadyBatch) (o : OutputShares) : Vals := let n := 8 + 8 * #t.signers
  cat (512, 0) (ofP fun k => (o .macKeys (k / 128)).1 * (o .key (2816 + k % 128)).1)
    fun k => ((attemptProducts t p o (k / 2788) (k % 2788)).1, (attemptProducts t p o (k / n) (k % n)).2)
/-- A holder's padded additive share of these products. -/
def depositShare (p : ReadyBatch) (o : OutputShares) : Vals :=
  cut (512 + 2788 * t.attempts, (8 + 8 * #t.signers) * t.attempts) (weightIn t.dealers.toFinset i • depositProducts t p o + o .pad)

/-- A signer's additive shares: its part of the deposit, and each point times its Lagrange weight among the signers. -/
def additiveShares (o : OutputShares) : OutputShares := fun x => if x = .part then o x else weightIn t.signers i • o x
/-- A share of the product of the MAC key and a value that is 0 exactly when the returned v is true and its cell is accepted. -/
def testGap (c : Chal) (testVal : Fp) (τ : ℕ) (o : OutputShares) : K := let cc := Shared.Gauss.times c (conj c); let α := (MacField.wide (o .macKeys)).1
  let x (k : ℕ) : K := ofCoords fun a => (depositOf t τ o (377 * a + k)).1
  ∑ k ∈ range 256, (-12 * (256 : Fp)⁻¹ * slot (nth fun j => (c j : Fp)) 0 (255 - k)) • x k +
    ∑ k ∈ range 128, ((-12 * (if k = 0 then 1 else 2) * nth cc k : ℤ) : Fp) • (ofCoords fun a => (o .part (128 * a + k)).1) + x 256 -
    testVal • α + AdjoinRoot.root _ * (∑ j ∈ range 120 with Admitted t.row testVal j, x (257 + j) - α)
/-- The signer's share of z mod q, read as integers mod P. -/
def lifted (c : Chal) (τ : ℕ) (o : OutputShares) : Vals :=
  ofP (nth fun k : Fin (5 * 256) => (((o (.nonce τ) k).2 + Common.scale c (fun k => (o .key k).2) k).val : Fp))
/-- One round of the fast phase, with n values for each attempt of l. The signer sends 0 at the places of its own verdict. -/
def summed (l : List ℕ) (n : ℕ × ℕ) (x : OutputShares → ℕ → Vals) (step : Step) (own : ℕ → Prop := fun _ => False)
    (holds : Vals → Prop := fun _ => True) : PostCommit G Vals := let all := cut (n.1 * l.length, n.2 * l.length)
  let sum (o : OutputShares) := all fun k => (byAttempt l n.1 (fun τ g => (x o τ g).1) k, byAttempt l n.2 (fun τ g => (x o τ g).2) k)
  let shown (v : Vals) := all fun k => ((v k).1, if own k then 0 else (v k).2)
  (·.1.sum) <$> exchange { body := fun o => { sum := sum o }, step := step, holds := holds, shown := shown }
/-- The four rounds: w, then v with the MAC gap of w, then the masked gap of v with all verdicts, then z under a mask that
vanishes if v and its masked gap are true and the attempt is accepted, whatever w is. Otherwise the mask is uniform, unless the MAC key is 0 or guessed. A
signer whose verdict on w is not 0 sends zeros in this last round. -/
def fastSigning (p : ReadyBatch) (ts : List ℕ) (m : Common.Bytes) : PostCommit G Unit := do
  let mu ← ask (.spend p.key p.A m); let image (τ : ℕ) := if τ ∈ ts then (p.image τ).getD 0 else 0
  let w ← summed ts (0, 1536) (fun o τ => ofQ (imaged p.A τ o)) (.w p.A image)
  let pick ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + image τ k)
  let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none); let n := #t.signers
  require (live ≠ [])
  let x ← summed live (1, 8) (fun o τ => ofP (fun _ => testShare t p.maskedKey ((c τ).getD 0) τ o) +
    ofQ fun k => (depositOf t τ o k - inner (o .macKeys) (skip (0, 1536 * ts.idxOf τ) w) k - macOf t τ o k).2) (.testValue c)
  let testVal (τ : ℕ) := (live.idxOf? τ).map fun n => (x n).1
  let own (k : ℕ) := k < 8 * n * live.length ∧ k % n = (t.signers.sort (· ≤ ·)).idxOf i
  let y ← summed live (4, 8 * n) (fun o τ => MacField.narrow (testGap t ((c τ).getD 0) ((testVal τ).getD 0) τ o - (MacField.wide (macOf t τ o)).1, 0) +
    ofQ fun k => (depositOf t τ o (8 + k) + macTimes t τ o (MacField.element x (live.idxOf τ)) k).2) (.accept testVal) own
  let _ ← summed live (1280, 0) (fun o τ => lifted ((c τ).getD 0) τ o + skip (1508, 0) (depositOf t τ o) +
    macTimes t τ o (MacField.element y (live.idxOf τ))) (.release testVal) (holds := fun v => ∀ k, own k → (y k).2 + (v k).2 = 0)
  .fail
end MoulinHelped.Adaptive
