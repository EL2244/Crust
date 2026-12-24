import Graupel.Proof.Top.NumRanged
import Graupel.Statement.Liveness
/-! # Graupel: the values that honest signers send for one attempt, as functions -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E)

/-- The secrets that the dealer gives to party i, for the higher coefficients a and the keys K. -/
def dealt (T N : ℕ) (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) (i : Party) : Secrets :=
  ⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩
/-- The value of pad. -/
def padValue (p : Secrets) (S : Finset Party) (m : Masked) (x : Context) : m.Pad :=
  let v (j : Party) : m.Pad := if j ∈ S.erase p.id then F.prf (p.keys j) (.pad (min p.id j) (max p.id j) m x) else 0
  ∑ j, if p.id < j then v j else -v j
namespace Scene
variable (s : Scene E)
def ctv : Ciphertext := E.ctValue s.κ.table s.block s.a.position s.c
def ctz : Ciphertext := s.κ.table.ctResponse s.c
def ct (j : Fin 5) : Ciphertext := s.κ.table.timesLockSecret j <|
  if j = 4 then E.ctReject s.κ.table s.block s.a.position (rangeOf s.v') else minusValue s.ctv s.v'
/-- The value of the rejection test in the clear. -/
def value : Fin P4 := (rejectionTest (generate (seedOf s.κ.sk) s.α) s.a.position s.c s.κ.s s.κ.Γ).1
/-- The first part of signer j's share of the nonce. -/
def wide (j : Party) : Vec 5 Fq := modq fun i => smudge E .wide q
  (readNonce s.a.position (fun g => phaseShare (s.p j) s.S (E.ctNonce s.block g)) (i.castAdd _)) (s.coins F j .wideNoise s.rid 0 i)
/-- What signer j sends in W2. -/
def valueShare (j : Party) : ValueShare := let h := F.hash (.ciphertext s.ctv)
  smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare (s.p j) s.S s.ctv) 0) (s.coins F j .valueNoise s.view h 0) +
    padValue F (s.p j) s.S .value ⟨s.view, s.a, h⟩
/-- The digest that names the lock's pad and coins. -/
def lockHash : Digest := F.hash (.lock (F.hash (.ciphertext s.ctv)) fun j => F.hash (.half (s.ct j).2))
def unlock (j : Party) : Key := s.coins F j .unlock s.view' (s.lockHash F)
/-- What signer j sends in W3: the lock, and the share of z before its mask is added. -/
def lockShare (j : Party) : LockShare := let h := s.lockHash F
  fun π => if π.val < lockPlaces #s.S then smudge E .lock (2 ^ 11) (lockValues (s.p j) s.S s.B s.ct π)
    (s.coins F j .lockNoise s.view' h π) + encodeString s.S j (s.unlock F j) π + padValue F (s.p j) s.S .lock ⟨s.view', s.a, h⟩ π else 0
def responseShare (j : Party) : ResponseShare := let h := F.hash (.ciphertext s.ctz)
  fun i => (2 ^ 8 * ((s.kept j).y i).val : ℕ) + smudge E .flood (2 ^ 8 * q)
    (coefficients (phaseShare (s.p j) s.S s.ctz) (i.castLE (by decide))) (s.coins F j .responseNoise s.view' h i) +
    padValue F (s.p j) s.S .response ⟨s.view', s.a, h⟩ i
/-- The signers hold the dealer's secrets, and the kept values and w come from step B4. -/
structure Formed (T N : ℕ) : Prop where
  (secrets : ∃ a K, ∀ j ∈ s.S, s.p j = dealt F T N s.κ a K j) (many : T ≤ #s.S) (inside : ∀ j ∈ s.S, j.val < N)
  (wide : ∀ j ∈ s.S, (s.kept j).y = s.wide F j)
  (w : s.w = ∑ j ∈ s.S, round14 (s.κ.table.A.app (s.kept j).y + s.narrow F j + padValue F (s.p j) s.S .w ⟨s.rid, s.a, 0⟩))
/-- The phases of all ciphertexts hold their plaintexts, the block passes and the challenge is good. -/
structure Sound (T N : ℕ) (C : Finset Party) : Prop where
  (few : #C < T) (most : N ≤ 128) (exact : Proof.Two.Up.Setup.Exact (setup E T N C) s.κ.below) (passes : E.passes s.block)
  (good : GoodChallenge s.c) (alike : E.Alike)
end Scene
end Graupel.Live
