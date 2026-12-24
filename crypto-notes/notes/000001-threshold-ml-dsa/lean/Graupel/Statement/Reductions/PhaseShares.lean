import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.IdealGame
/-! # Graupel's reductions: what a party forms from its share

The file repeats, over a `Setup`, the values that a signer computes from its share of the opening key before it adds
noise: its additive share of a phase, and from it the shares of the nonce (`ofX`), of v (`ofL`), of c s1 (`ofZ`) and
of the lock (`ofLock`). They follow `phaseShare` and `lockValues` of the protocol. The layer `toSign` holds no share
of the key, and it evaluates these maps on 0 and on offsets that do not depend on the key. The last part states the
bounds on phases that the proof derives from the hypothesis on the evaluator and from the dealer's distributions. -/
noncomputable section
namespace Graupel.Proof.Two.Up
open Classical Finset Function Common Graupel.Proof.Up
open Graupel (Key)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Two.Sign (Engine)

/-- The `Setup` of Ciphertexts, over the interface `Engine` with the lock rows. -/
abbrev Setup (E : Engine) := Proof.Up.Setup E
variable {E : Engine} (S : Setup E)
namespace Setup
/-- The conditions on sizes and on `cut`. Used in the proof alone. -/
abbrev Fits : Prop := Proof.Up.Setup.Fits S
/-- A share of the opening key is an element of the ring. -/
abbrev Share := S.R
/-- The share of party `i`, from the secret `x` and the higher coefficients `a`. Used in the proof alone. -/
def share (x : S.Share) (a : Fin (S.t - 1) → S.Share) (i : Party) : S.Share := x + ∑ k, S.roster.pt i ^ (k.val + 1) • a k
/-- The element with the 960 values of a lock secret on the first 16 coefficients of each of the 60 blocks, and 0
elsewhere. Used in the proof alone. -/
def inRows (D : LockSecret) : S.R := S.coef.symm fun i => let n := 16 * (i.val / 256) + i.val % 256
  if h : i.val % 256 < 16 then D ⟨256 * (n / 240) + n % 240, by omega⟩ else 0
/-- Multiplies the phase by lock secret `k` with the table's rows for it, as `Table.timesLockSecret` does. Used in the
proof alone. -/
def switch (T : Table E) (k : Fin 5) (ct : S.Ct) : S.Ct :=
  let y := E.switch T.sub T.a' k (S.coef ct.1, S.coef ct.2); (S.coef.symm y.1, S.coef.symm y.2)
/-- The five ciphertexts of the lock, as party `j` forms them: the secrets 0 to 3 times `d`, which encrypts v - v', and
secret 4 times `b`, which encrypts 1 - b. -/
def switched (j : Party) (T : Table E) (d b : S.Ct) (k : Fin 5) : S.Ct := S.mul j T k (if k = 4 then b else d)

variable (P : Finset Party) (sh : Party → S.Share)
/-- The additive share of party `j` in the phase of `ct`, for the signer set `P` and the shares `sh`. The least signer
adds c0. -/
def phaseShare (ct : S.Ct) (j : Party) : S.R := ct.2 * (S.roster.lam P j • sh j) + if IsLeast (P : Set Party) j then ct.1 else 0
/-- The share of party `j` in the nonce at position `k` of the block `b`. -/
def ofX (b : S.Block) (k : Fin 7) (j : Party) := S.readOut k fun g => S.phaseShare P sh (S.xs b g) j
/-- Coefficient 0 of the party's share of the phase, which is its share of v. -/
def ofL (ct : S.Ct) (j : Party) (_ : Fin 1) : ZQ := S.coef (S.phaseShare P sh ct j) 0
/-- The first 1,280 coefficients of the party's share of the phase, which are its share of c s1. -/
def ofZ (ct : S.Ct) (j : Party) : Vec 5 ZQ := fun i => S.coef (S.phaseShare P sh ct j) (i.castLE (by decide))
/-- Place `π` of the product of a lock matrix, read on [-384, 384], with the four columns that `lockColumns` reads from
`x`. -/
def laneSum (a : LockMatrix) (x : S.R) (π : LockPlace) : ZQ :=
  lockDot (fun c i => ((a π.divNat c i).valMinAbs : ZQ)) (lockColumns (S.coef x)) π.modNat
/-- The share of party `j` in the lock at each place in use: the sum of P ^ k times the product for `c k` over k < 4, plus
the product for `c 4`. -/
def ofLock (a : Fin 5 → LockMatrix) (c : Fin 5 → S.Ct) (j : Party) (π : Fin (lockPlaces #P)) : ZQ :=
  let x : LockPlace := .ofNat _ π
  ∑ k : Fin 4, Graupel.P ^ k.val * S.laneSum (a k.castSucc) (S.phaseShare P sh (c k.castSucc) j) x +
    S.laneSum (a 4) (S.phaseShare P sh (c 4) j) x
end Setup

/-- The dealer's draws, with all secrets kept. Used in the proof alone. -/
def start (E : Engine) : Prog Sign.Top (Top.Ans E) (Keys E) := do
  let rho ← sample (unif Key); let seed ← sample (unif Key)
  let A ← call (Sum.inr (.a rho)); let a ← call (Sum.inr (.main seed)); let a' ← call (Sum.inr (.sub seed))
  let k ← sample (Sign.holder E rho A); let x ← sample E.main.secret; let x' ← sample E.sub.secret
  let b ← sample (E.main.body a x (E.pay x k.s k.γ)); let b' ← sample (E.sub.body a' x' (E.fed x k x'))
  pure ⟨⟨⟨rho, k.T, seed, b, b'⟩, A, a, a'⟩, k, x, x'⟩
namespace Setup
variable (κ : Keys E)
/-- The opening key as an element of the ring. Used in the proof alone. -/
def whole : S.Share := S.secret κ.x'
/-- The element is 0 at coefficient 0, and its product with any lock secret is 0 at the places that the lock reads. Used
in the proof alone. -/
def Junk (J : S.R) : Prop := S.coef J 0 = 0 ∧ ∀ D, lockColumns (S.coef (S.inRows D * J)) = 0
/-- The phase is a constant `v` plus junk plus an error `N`. Here `v` is within `cap` of `r`, `N` is within `low` at
coefficient 0, and its product with each lock secret is within 729 `low` at the places that the lock reads. Used in
the proof alone. -/
def Const (ct : S.Ct) (r cap low : ℝ) : Prop := ∃ (v : ZQ) (J N : S.R), S.phase κ ct = algebraMap _ _ v + J + N ∧ S.Junk J ∧
  Within (fun _ : Fin 1 => v) (fun _ => r) cap ∧ Within (fun _ : Fin 1 => S.coef N 0) 0 low ∧
  ∀ k, Within (lockColumns (S.coef (S.inRows (κ.k.D k) * N))) 0 (729 * low)
/-- On each block that passes, the phases hold the nonces and, at each party, v and 1 - b up to the stated errors. The product with a lock
secret and the encryption of c s1 have small errors, and the lock secrets are ternary with squared norm at most 729 on
their 960 places. Each party's products lie near the exact ones in phase. -/
structure Exact : Prop where
  cert : ∀ α k, S.passes (S.eval κ.table α) → let r := scaledNonce (E.nonce (E.generate (E.key κ.x) α) k)
    Within (S.readOut k fun g => S.phase κ (S.xs (S.eval κ.table α) g)) (Fin.append r.1 r.2 · / q) (2 ^ (-121.5 : ℝ))
  const : ∀ α k c j, S.passes (S.eval κ.table α) → GoodChallenge c → let v := E.gate (E.generate (E.key κ.x) α) k c κ.k.s κ.k.γ
    S.Const κ (S.ctL j κ.table (S.eval κ.table α) k c) (v.1.val / P4) (2 ^ (-101.49 : ℝ) - 1 / realQ) (2 ^ (-122.55 : ℝ)) ∧
    ∀ g, S.Const κ (S.ctB j κ.table (S.eval κ.table α) k g) ((if v.2 g then 0 else 1) / Graupel.P) (24 * 2 ^ (-123 : ℝ)) (2 ^ (-127.9 : ℝ))
  switch : ∀ k ct,
    Within (S.coef (S.phase κ (S.switch κ.table k ct) - S.inRows (κ.k.D k) * S.phase κ ct)) 0 (2 ^ (-110.09 : ℝ))
  row : ∀ c, GoodChallenge c → Within (fun i : Fin (5 * 256) => S.coef (S.phase κ (S.ctZ κ.table c)) (i.castLE (by decide)))
    (fun i => (scale c κ.k.s.1 i : ℤ) / q) ((49 * 42200 + 49 * 15 * √1280 / 2) / realQ)
  lanes : ∀ k, (∀ i, |κ.k.D k i| ≤ 1) ∧ ∑ i, κ.k.D k i ^ 2 ≤ 729 ∧ ∀ i, 240 ≤ i.val % 256 → κ.k.D k i = 0
  near : ∀ α k c l' j m, S.passes (S.eval κ.table α) → GoodChallenge c → let b := S.eval κ.table α
    let ct := if m = 4 then S.ctB j κ.table b k (rangeOf l') else S.ctD (S.ctL j κ.table b k c) l'
    Within (S.coef (S.phase κ (S.mul j κ.table m ct) - S.phase κ (S.switch κ.table m ct))) 0 (2 ^ (-107 : ℝ))
end Setup
end Graupel.Proof.Two.Up
