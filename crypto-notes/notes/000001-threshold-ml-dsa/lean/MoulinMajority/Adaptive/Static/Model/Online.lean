-- Counterpart under static corruption: `MoulinMajority.Model.Online`.
import MoulinMajority.Adaptive.Static.Model.Party
/-! # An honest party after the commit point: end of key generation, signing and resharing

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

From here on each value but z, which goes to the coordinator alone, and the padded sums of key generation and resharing, which later tests check, opens as
points that all parties authenticate to each other and that must lie on one
polynomial of degree f. At least f + 1 honest points fix that polynomial, so an honest party that goes on holds the
true value.

What differs from the protocol. A session in which no attempt has a challenge or none is accepted ends as a failed
step does. The disk, pairwise keys and the origin of a stored share are left to later layers. -/
open Shared.Gauss Moulin MoulinMajority.Check MoulinMajority.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
variable {G : Setup}

/-- A party's points after the commit point, by name. -/
abbrev OutputShares := Output → Vals
/-- The services that a step asks of the game: ExpandA, the weights that tie the two sharings of s1, μ at the start of a
session (which spends the attempts), the choice of offsets and challenges, storing a share, and reporting the public
key. -/
inductive Ask
  | matrix (rho : Key) | weights (sid : Common.Dig) (ω : Omega) | spend (key : KeyInfo) (A : Common.Mat) (m : Common.Bytes)
  | offsets (r : Row) (A : Common.Mat) (mu : Common.Bytes) (wt : ℕ → Option Digits) | store (key : KeyInfo) (share : OutputShares → Vals) | report (key : KeyInfo)
/-- The matrix, the weights, μ, or the choice for each attempt. -/
abbrev Ask.Ans : Ask → Type
  | matrix _ => Common.Mat | weights .. => Weights | spend .. => Common.Bytes | offsets .. => ℕ → Option Pick | _ => Unit
/-- Steps after the commit point. -/
abbrev PostCommit (G : Setup) := PartySteps G OutputShares Ask Ask.Ans
/-- Asks the game for a service. -/
def ask (x : Ask) : PostCommit G x.Ans := .ask x .done
variable (t : Task G) (i : Party G)

/-- Opens shared values: all parties publish their points, which must fit degree f. It gives the values at 0. -/
def openChecked (x : OutputShares → Vals) (step : Step := .other) : PostCommit G Vals := do
  pure ((← fitted t.parties t.f (← listing i t.parties t.parties x step)) 0)
/-- The values x in groups of f + 1, each group read as a polynomial and evaluated at e. -/
def codeword (f : ℕ) (x : Vals) (e : ℕ) : Vals := curve f (fun k g => x ((f + 1) * g + k)) e
/-- A batched opening of n values in two rounds. Each party sends party j its point of the codeword symbol for j, party j
reconstructs its symbol and publishes it, and the symbols must fit. It also opens the values more in the second round. -/
def openBatched (n : ℕ × ℕ) (x : OutputShares → Vals) (more : OutputShares → Vals := 0) (step : Step := .other) : PostCommit G (Vals × Vals) := do
  let (_, l) ← exchange { echo := t.parties, lists := true, spread := true, step := step, body := fun o =>
    { toCoordinator := cut n (x o), entry := fun j => if j ∈ t.parties then codeword t.f (cut n (x o)) (G.point j) else 0 } }
  let own ← fitted t.parties t.f l
  let g := (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1))
  let c ← fitted t.parties t.f (← listing i t.parties t.parties fun o => cat g (own 0) (more o))
  pure (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip g (c 0))
/-- Stores a share, echoes that it is stored among the parties s, and reports the public key. -/
def storing (s : Finset (Party G)) (key : KeyInfo) (share : OutputShares → Vals) : PostCommit G Unit := do
  ask (.store key share); let _ ← exchange { echo := s }; ask (.report key)

/-- s1 and the tie masks mod P, beside their masks mod q. -/
def movedValues (o : OutputShares) : Vals := fun k => ((cat (1280, 0) (o .key) (o .tieMask) k).1, (o .tieMask k).2)
/-- The 21 random combinations that tie the two sharings of s1. -/
def rowsOn (g : Weights) (x : Vals) : Vals :=
  cut (21, 21) fun l => ∑ k, (((g (.ofNat 21 l) k).val : ℤ) - 128) • x k + x (1280 + l)
/-- The points of A s1 + s2 plus a masking multiple of q, mod P. -/
def publicVectorShares (A : Common.Mat) (o : OutputShares) : Vals := let s := both fun k => (o .key k).1
  ofP (nth fun c : Fin (6 * 256) => ∑ j, Common.ringMul (fun k => ((A c.divNat j k).valMinAbs : Fp)) s.1 j c.modNat + s.2 c + Common.q * (o .quotient c).1)
/-- The end of key generation. s1 opens less wide integer masks, which moves it to shares mod q. Only then the seed ρ
opens, so A is fixed after s. Last, the public vector opens with the bits of the key test and the tie sums. -/
def keygenFinish (sid : Common.Dig) (no of : ℕ) : PostCommit G Unit := do
  let (r, _) ← exchange { body := fun o =>
    { sum := cut (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset i • movedValues o - o .wideMask) + o .pad) } }
  let dq (k : ℕ) : ℤ := (r.sum k).1.valMinAbs
  let ω : Omega := (fun v l => (v l).1) (← openChecked t i (· .seedCoin))
  let A ← ask (.matrix (rhoOf ω)); let g ← ask (.weights sid ω)
  let (Tz, y) ← openBatched t i (1536, 0) (publicVectorShares A) fun o => cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
  require ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (Tz c).1.val < 2 ^ 20 * Common.q)
  require (∀ l : Fin 21, ((((y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (dq ·) l : ℤ) : Common.Fq) =
    (y l).2 + (rowsOn g r.sum l).2)
  storing t.parties ⟨no, of, t.committee, rhoOf ω, reduced fun c => (Tz c).1⟩ fun o =>
    cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + dq k + (r.sum k).2)

/-- A batch that is ready to sign: the key, A, the key less its mask, and the public part of w for each attempt that no
session has spent. -/
structure ReadyBatch where (key : KeyInfo) (A : Common.Mat) (maskedKey : ℕ → Fp) (image : ℕ → Option (Common.Vec 6 Common.Fq))
/-- A x1 + x2. -/
def imageOf (A : Common.Mat) (x : ℕ → Common.Fq) : Common.Vec 6 Common.Fq := A.app (both x).1 + (both x).2
/-- After the commit point of a batch the key opens less the batch's mask, so that the product of nonce and key becomes
linear. -/
def openMaskedKey (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)) : PostCommit G ReadyBatch := do
  let (d, _) ← openBatched t i (2816, 0) fun o => o .key - o .keyMask
  let A ← ask (.matrix key.rho)
  pure ⟨key, A, fun k => (d k).1, fun τ => (told τ).map fun x => fun k => (word (1536 * τ + k)).2 + Common.image A (rounded t x 0) k⟩
/-- A party's point of the test value v = θ + E + r, which is linear in shared values once c is public. -/
def testShare (d : ℕ → Fp) (c : Chal) (τ : ℕ) (o : OutputShares) : Fp := let cc := times c (conj c)
  ∑ k ∈ range 256, -12 * (256 : Fp)⁻¹ * slot (nth fun j => (c j : Fp)) 0 (255 - k) * ((o (.cross τ) k).1 +
      ∑ b ∈ range 11, scaleOf t.row b * slot d b (255 - k) * slot (fun g => (o (.nonce τ) g).1) b k) +
    ∑ k ∈ range 128, (-12 * (if k = 0 then 1 else 2) * nth cc k : ℤ) * (o .key (2816 + k)).1 + (o (.noise τ) 0).1
/-- One vector of n values for each attempt of l, in a row. -/
def byAttempt {V : Type} [Zero V] (l : List ℕ) (n : ℕ) (x : ℕ → ℕ → V) (k : ℕ) : V := l[k / n]?.elim 0 (x · (k % n))
/-- A signing session on the attempts ts and the message m, in six rounds: an echo that each signer has spent the
attempts, two rounds that open w, the test value v, the accept bit b, and the shares of z for accepted attempts, which
go to the coordinator alone. -/
def signing (p : ReadyBatch) (ts : List ℕ) (m : Common.Bytes) : PostCommit G Unit := do
  let mu ← ask (.spend p.key p.A m); let image (τ : ℕ) := if τ ∈ ts then (p.image τ).getD 0 else 0
  let _ ← exchange { echo := t.parties }
  let (w, _) ← openBatched t i (0, 1536 * ts.length)
    (fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (o (.nonce τ) k).2))) 0 (.w p.A image)
  let pick ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + image τ k)
  let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  require (live ≠ [])
  let v ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ => testShare t p.maskedKey ((c τ).getD 0) τ o)) (.testValue c)
  let testVal (τ : ℕ) := (live.idxOf? τ).map fun n => (v n).1
  let accept ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ =>
    ∑ j ∈ range 120 with Admitted t.row ((testVal τ).getD 0) j, (o (.noise τ) (1 + j)).1)) (.accept testVal)
  let taken := live.filter fun τ => (accept (live.idxOf τ)).1 = 1
  require (taken ≠ [])
  let z (o : OutputShares) (τ : ℕ) : Common.Vec 5 Common.Fq := fun k => (o (.nonce τ) k).2 + Common.scale ((c τ).getD 0) (fun k => (o .key k).2) k
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (z o τ)) } } fun _ _ => .fail

/-- A resharing after its deal, at an old or a new party, toward committee ρ. The old parties open the key less masks that
the new parties hold. Both sides then publish a random combination under one coin from fields of degree 16 and 32,
which must fit and agree. -/
def resharing (key : KeyInfo) (ρ no : ℕ) : PostCommit G Unit := do
  let n := (2944, 1280); let held (o : OutputShares) := if i ∈ t.parties then cat n (o .key) (o .blind) else o .keyMask
  let (d, _) ← exchange { body := fun o =>
    { sum := if i ∈ t.parties then cut (2960, 1312) (weightIn t.parties i • held o + o .pad) else 0 } }
  let r := ResharingField.wide ((← fitted t.parties t.f (← listing i t.parties t.parties (· .checkCoin))) 0)
  let l ← listing i (t.parties ∪ t.receivers) (t.parties ∪ t.receivers) fun o => ResharingField.fitSum n r (held o)
  require (i ∈ t.receivers)
  let x ← fitted t.parties t.f l; let y ← fitted t.receivers (G.f ρ) l
  require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum n r d.sum))
  storing t.receivers { key with runNo := no, committee := ρ } fun o => cut n (o .keyMask + d.sum)
end MoulinMajority.Adaptive
