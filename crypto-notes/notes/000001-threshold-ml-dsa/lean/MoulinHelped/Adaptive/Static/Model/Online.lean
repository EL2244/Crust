-- Counterpart under static corruption: `MoulinHelped.Model.Online`.
import MoulinHelped.Adaptive.Static.Model.Party
/-! # An honest party after the commit point: share tags, end of key generation, signing and resharing

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

A stored share carries information-theoretic tags: for each block v_b of the shared key the parties also share t_k
v_b, under one shared tag key t_k. A resharing may run among T parties with no honest majority, so the new parties
test the tags before they store. The six-round signing session of majority Moulin stays available when all holders are
online. -/
open Shared.Gauss Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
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

/-- Element number k of a vector, in Kp and in Kq, the fields of degree 8 and 16. -/
def element (v : Vals) (k : ℕ) : Kp × Kq := wide (skip (8 * k, 16 * k) v)
/-- Elements of Kp and Kq laid out by coefficient. -/
def byCoef (n : ℕ × ℕ) (x : ℕ → Kp × Kq) : Vals :=
  cut (8 * n.1, 16 * n.2) fun k => (nth (Check.coords (x (k % n.1)).1) (k / n.1), nth (coordsq (x (k % n.2)).2) (k / n.2))
/-- Block b of a stored share. Block 0 is a blinding value. -/
def shareBlock (x : Vals) (b : ℕ) : Kp × Kq := if b = 0 then wide (skip (2944, 1280) x) else element (cut (2944, 1280) x) (b - 1)
/-- The share of the tag key. -/
def tagKey (x : Vals) : Kp × Kq := wide (skip (2952, 1296) x)
/-- The share of the tag of block b. -/
def tagAt (x : Vals) (b : ℕ) : Kp × Kq := wide fun c => ((x (2960 + 369 * c + b)).1, (x (1312 + 81 * c + b)).2)
/-- A random combination of 369 elements of Kp and 81 of Kq. -/
def combineBy (r : Kp × Kq) (y : ℕ → Kp × Kq) : Kp × Kq :=
  (∑ b ∈ range 369, r.1 ^ (b + 1) * (y b).1, ∑ b ∈ range 81, r.2 ^ (b + 1) * (y b).2)
/-- The two products of the tag test, less their masks. -/
def triples (o : OutputShares) : Vals := let e := element (o .tagTest); cat (8, 16) (narrow (e 0 * e 1 - e 2)) (narrow (e 3 * e 4 - e 5))
/-- The parties that are to store the share. -/
def Task.testers : Finset (Party G) := if t.receivers = ∅ then t.parties else t.receivers
/-- The tag test in four rounds: a challenge, the masked tag key and combined blocks, the masked gap between key times
blocks and tags, and a random multiple of that gap, which must be 0. -/
def tagTest (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more : Kp × Kq → OutputShares → Vals) : PostCommit G Unit := do
  let list (k : ℕ) (y : OutputShares → Vals) : PostCommit G Vals := do
    pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0)
  let e (o : OutputShares) := element (o .tagTest)
  let r := wide (← list 2 fun o => narrow (e o n))
  let l := element (← list 3 fun o => cat (8, 16) (narrow (tagKey (x o) - e o 0))
    (cat (8, 16) (narrow (combineBy r (shareBlock (x o)) - e o 1)) (more r o)))
  let y := wide (← list 4 fun o => narrow (l 0 * (l 1 + e o 1) + l 1 * e o 0 + (e o 2 + element s 0) - combineBy r (tagAt (x o)) - e o 4))
  let z ← list 5 fun o => narrow (y * e o 3 + (e o 5 + element s 1))
  require (wide z = 0)

/-- s1 and the tie masks mod P, beside their masks mod q. -/
def movedValues (o : OutputShares) : Vals := fun k => ((cat (1280, 0) (o .key) (o .tieMask) k).1, (o .tieMask k).2)
/-- The 21 random combinations that tie the two sharings of s1. -/
def rowsOn (g : Weights) (x : Vals) : Vals :=
  cut (21, 21) fun l => ∑ k, (((g (.ofNat 21 l) k).val : ℤ) - 128) • x k + x (1280 + l)
/-- The points of A s1 + s2 plus a masking multiple of q, mod P. -/
def publicVectorShares (A : Common.Mat) (o : OutputShares) : Vals := let s := both fun k => (o .key k).1
  ofP (nth fun c : Fin (6 * 256) => ∑ j, Common.ringMul (fun k => ((A c.divNat j k).valMinAbs : Fp)) s.1 j c.modNat + s.2 c + Common.q * (o .quotient c).1)
/-- The key with its masks. -/
def keyWithMasks (o : OutputShares) : Vals := cat (2944, 1280) (fun k => ((o .key k).1, (o .tieMask k).2)) (o .macKeys)
/-- The products that make the tags, less their masks. -/
def tagRelations (o : OutputShares) : Vals := let x := keyWithMasks o
  cat (2952, 1296) (byCoef (369, 81) fun b => shareBlock x b * tagKey x - tagAt x b) (triples o)
/-- The stored share with its tags, for the opened sum r. -/
def keyTagged (r : Vals) (o : OutputShares) : Vals := let low := cut (0, 1280) (ofQ fun k => (r k).1.valMinAbs + (r k).2)
  cut (5912, 2608) (keyWithMasks o + low + cat (2960, 1312) 0
    (skip (1301, 1301) r + byCoef (0, 81) fun b => shareBlock low b * tagKey (keyWithMasks o)))
/-- The end of key generation, as in majority Moulin, with the tags made in the first round and tested before the share is
stored. -/
def keygenFinish (sid : Common.Dig) (no of : ℕ) : PostCommit G Unit := do
  let L := weightIn t.dealers.toFinset i
  let x (o : OutputShares) := cat (1301, 1301) (((1, -1) : Twin) • (L • movedValues o - o .wideMask)) (L • tagRelations o)
  let (r, _) ← exchange { body := fun o => { sum := cut (4269, 2629) (x o + o .pad) } }
  let dq (k : ℕ) : ℤ := (r.sum k).1.valMinAbs
  let ω : Omega := (fun v l => (v l).1) (← openChecked t i (· .seedCoin))
  let A ← ask (.matrix (rhoOf ω)); let g ← ask (.weights sid ω)
  let (Tz, y) ← openBatched t i (1536, 0) (publicVectorShares A) fun o => cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
  require ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (Tz c).1.val < 2 ^ 20 * Common.q)
  require (∀ l : Fin 21, ((((y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (dq ·) l : ℤ) : Common.Fq) =
    (y l).2 + (rowsOn g r.sum l).2)
  tagTest t i of 6 (keyTagged r.sum) (skip (4253, 2597) r.sum) 0
  storing t.parties ⟨no, of, t.committee, rhoOf ω, reduced fun c => (Tz c).1⟩ (keyTagged r.sum)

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
/-- A signing session on the attempts ts and the message m, in six rounds: an echo that each holder has spent the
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

/-- A resharing after its deal. The old parties open the tagged share less masks that the new parties hold, and the new
parties run the tag test. -/
def resharing (key : KeyInfo) (ρ no : ℕ) : PostCommit G Unit := do
  let n := (5912, 2608); let first := ((t.receivers.sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset
  let x (o : OutputShares) := if i ∈ t.parties then cut n (weightIn t.parties i • o .key + o .pad)
    else cat n 0 (cut (16, 32) (weightIn first i • triples o + o .pad))
  let (d, _) ← exchange { body := fun o => { sum := x o } }
  require (i ∈ t.receivers)
  let held (o : OutputShares) := cut n (o .keyMask + d.sum)
  tagTest t i key.keyNo 7 held (skip n d.sum) fun r o => fitSum (5960, 2704) r (cat n (o .keyMask) (o .tagTest))
  storing t.receivers { key with runNo := no, committee := ρ } held
end MoulinHelped.Adaptive
