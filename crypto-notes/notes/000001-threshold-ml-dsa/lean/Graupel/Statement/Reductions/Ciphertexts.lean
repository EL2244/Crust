import Graupel.Proof.FloodSpec
import Graupel.Statement.Reductions.IdealSigner
import Graupel.Statement.Reductions.StoredShares
/-! # Graupel's reductions: the table, the evaluator and a committee

The file gives the data on which the layers above the ideal signer work: the public table, and a `Setup` that joins a
committee with the ring of the opening key and the evaluator's public code. The modules Instance and Thin fill it with
Graupel's ring and with the evaluator of the claim. In the code, the letter l stands for the value v, so `l'` is the
reported value v'. `T` in `Public` is the vector t, `D` holds the lock secrets g, `x` in `Keys` is the evaluation key
sk with the values of the three seed rows, and `x'` is the opening key ok. The rows `main` are those under sk, and the
rows `sub` are those under ok. -/
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Graupel (Key)
open Graupel (RealPair)
open Graupel.Proof.Sign (Engine Public Holder Top)
open Graupel (Streams)
open Graupel.Proof.Flood (added)
open Graupel.NoiseDraw (bits)

/-- The published values with the matrix A and the uniform halves of the rows: `a` under sk and `a'` under ok. -/
structure Table (E : Engine) extends Public E where (A : Mat) (a : E.main.R) (a' : E.sub.R)
/-- The public key: ρ, A and the high bits of t. -/
def Table.pk {E : Engine} (T : Table E) : PK := ⟨T.rho, T.A, high T.T⟩
/-- A committee with the threshold `t`, the parties below `n` and the corrupt parties `bad`, the ring `R` of the opening
key modulo Q with its coefficients `coef`, and the evaluator. `secret` reads ok as an element of `R`. `eval` makes a
block and `passes` tests it. `xs` gives the eight ciphertexts of the nonces and `readOut` reads a nonce from their
phases. `ctL j` and `ctB j` give the encryptions of v and of 1 - b and `mul j` the product with a lock secret, as party `j`
forms them. `ctZ` gives the encryption of c s1. `cut` scales a value modulo Q to a smaller modulus, as a real centre with
the integer that the sampler reads. -/
structure Setup (E : Engine) where
  (t n : ℕ) (bad : Finset Party) (R Block : Type) [ring : CommRing R] [alg : Algebra ZQ R] [finite : Fintype R]
  (coef : R ≃ₗ[ZQ] Vec 60 ZQ) (secret : E.sub.Sec → R) (eval : Table E → Streams → Block) (passes : Block → Prop)
  (xs : Block → Fin 8 → R × R) (readOut : Fin 7 → (Fin 8 → R) →ₗ[ZQ] Fin (5 * 256 + 6 * 256) → ZQ)
  (ctL : Party → Table E → Block → Fin 7 → Challenge → R × R) (ctB : Party → Table E → Block → Fin 7 → Fin 32 → R × R)
  (ctZ : Table E → Challenge → R × R) (cut : (d : NoiseDraw) → ℕ → ZQ → tableSampler.W d)
  (mul : Party → Table E → Fin 5 → R × R → R × R)
attribute [instance] Setup.ring Setup.alg Setup.finite
/-- The modulus in which each step of signing opens its values. The entry 1 for resharing is a filler that no layer reads,
since lists are opened modulo Q. -/
def modulus : SmudgeStep → ℕ | .nonce => q | .value => 2 ^ 8 * P4 | .lock => 2 ^ 11 | .response => 2 ^ 8 * q | .reshare => 1
/-- Splits 2,816 values into the 1,280 that face s1 and the 1,536 that face s2. -/
def halves {β : Type} (v : Fin (5 * 256 + 6 * 256) → β) : Vec 5 β × Vec 6 β :=
  (fun i => v (i.castAdd _), fun i => v (i.natAdd _))
/-- The coefficients 1,024 k to 1,024 k + 1,023 of `v`. Used in the proof alone. -/
def lane {β : Type} (k : Fin 5) (v : Vec 60 β) : Vec 4 β := fun i => v ⟨1024 * k + i, by omega⟩
variable {E : Engine} (S : Setup E)
namespace Setup
/-- The threshold is at most the size, which is at most 128, fewer than `t` parties are corrupt, coefficient 0 of the unit
is 1, and each centre of `cut` over its modulus is the value over Q, modulo 1. Used in the proof alone. -/
structure Fits : Prop where
  (room : S.t ≤ S.n ∧ S.n ≤ 128) (few : #S.bad < S.t) (unit : S.coef 1 0 = 1)
  (aims : ∀ d k x, EqModOne x ((S.cut d (modulus k) x).1.1 / modulus k))
/-- A ciphertext (c0, c1) under the opening key. -/
abbrev Ct := S.R × S.R
/-- The committee as a setting for Shamir sharing, in which party `j` has the point `j + 1`. -/
def roster : Offsets.Setting ZQ Unit 128 := ⟨fun i => (i.val + 1 : ℕ), fun _ => S.n, fun _ => S.t, fun _ => S.bad, .pure ()⟩
/-- The set `P` holds `t` or more parties, all of the committee. -/
def Takes (P : Finset Party) : Prop := S.roster.Takes 0 P
/-- The honest parties of `P`, in rising order. -/
def hon (P : Finset Party) : Fin #(P \ S.bad) → Party := (P \ S.bad).orderEmbOfFin rfl
/-- The least honest party of `P`, or 0 if there is none. -/
def lead (P : Finset Party) : Party := (P \ S.bad).min.getD 0
/-- The element with the values `d` on its first 5,120 coefficients and 0 on the others. Used in the proof alone. -/
def widen (d : Vec 20 ZQ) : S.R := S.coef.symm fun i => if h : i.val < 20 * 256 then d ⟨i, h⟩ else 0

/-- Subtracts the reported value v' over P ^ 4 from the phase, modulo 1, as `minusValue` does. -/
def ctD (ct : S.Ct) (l' : Fin P4) : S.Ct :=
  (ct.1 + ((2 * Q * ((P4 - l') % P4) + P4) / (2 * P4) : ℕ), ct.2)
/-- A party's noisy value at step `k`: the integer that `cut` gives for `x i`, plus the noise `d i`, rounded at the step's
grid. Used in the proof alone. -/
def noisy (k : SmudgeStep) {n : ℕ} (x : Fin n → ZQ) (d : Fin n → ℤ) (i : Fin n) : ℤ :=
  roundGrid (bits (k.draw i)) (S.cut (k.draw i) (modulus k) (x i)).1.2 (d i)
end Setup

/-- The table with all secrets: the signer's data `k`, the evaluation key `x` with the values of the seed rows, and the
opening key `x'`. Used in the proof alone. -/
structure Keys (E : Engine) where (table : Table E) (k : Holder) (x : E.main.Sec) (x' : E.sub.Sec)
namespace Setup
variable (κ : Keys E)
/-- The five lock secrets as one vector of 5,120 values. Used in the proof alone. -/
def flat : Vec 20 ZQ := fun i => κ.k.D ⟨i / 1024, by omega⟩ ⟨i % 1024, by omega⟩
/-- The phase c0 + c1 ok. Used in the proof alone. -/
def phase (ct : S.Ct) : S.R := ct.1 + ct.2 * S.secret κ.x'
/-- The phase is a constant within `cap` of `r` plus a small error. This is a variant of the bound of the same name
in PhaseShares, for another layout of the lock secrets. Used in the proof alone. -/
def Const (ct : S.Ct) (r cap : ℝ) : Prop := ∃ (v : ZQ) (N : S.R), S.phase κ ct = algebraMap _ _ v + N ∧
  Within (fun _ : Fin 1 => v) (fun _ => r) cap ∧ Within (fun _ : Fin 1 => S.coef N 0) 0 (2 ^ (-127.3 : ℝ) / 16) ∧
  ∀ k, Within (lane k (S.coef (S.widen (flat κ) * N))) 0 added
/-- A variant of the bounds on phases, with other constants and for the build of party 0. The bounds for this scheme are those of the same name
in PhaseShares. Used in the proof alone. -/
structure Exact : Prop where
  cert : ∀ α k, S.passes (S.eval κ.table α) → let r := scaledNonce (E.nonce (E.generate (E.key κ.x) α) k)
    Within (S.readOut k fun g => S.phase κ (S.xs (S.eval κ.table α) g)) (Fin.append r.1 r.2 · / q) (2 ^ (-121.5 : ℝ))
  const : ∀ α k c, S.passes (S.eval κ.table α) → GoodChallenge c → let v := E.gate (E.generate (E.key κ.x) α) k c κ.k.s κ.k.γ
    S.Const κ (S.ctL 0 κ.table (S.eval κ.table α) k c) (v.1.val / P4) (2 ^ (-101.99 : ℝ) - 1 / realQ) ∧
    ∀ g, S.Const κ (S.ctB 0 κ.table (S.eval κ.table α) k g) ((if v.2 g then 0 else 1) / Graupel.P) (3 * 2 ^ (-123 : ℝ))
  row : ∀ c, GoodChallenge c → Within (fun i : Fin (5 * 256) => S.coef (S.phase κ (S.ctZ κ.table c)) (i.castLE (by decide)))
    (fun i => (scale c κ.k.s.1 i : ℤ) / q) ((49 * 42200 + 49 * 15 * √1280 / 2) / realQ)
  lanes : ∀ k, (∀ i, |κ.k.D k i| ≤ 1) ∧ ∑ i, κ.k.D k i ^ 2 ≤ 729
end Setup
end Graupel.Proof.Up
