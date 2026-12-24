import Aggregate.Inner.Statement.Unpack
import Aggregate.Unregistered.Statement.Key.Wide
/-! # Unregistered keys: good tables

This module holds definitions on the digest of one inner proof, in the form for
unregistered keys. It defines the verification predicate on a given mu (section 3 of specs/unregistered-keys.md), the
unpacking of digits into a signature, the statement of an inner proof, and the conditions under which a table of slot
words is good (sections 3 to 5). -/
open Aggregate.Circuit.Ring Aggregate.Iop.Decode

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Iop.Decode

namespace Aggregate.Circuit.Unregistered.KOk

/-- The function `eA` agrees with ExpandA of FIPS 204 wherever the loop of RejNTTPoly ends. If `RejNTTPoly` on the seed
`seedOf ρ k p` returns the list `a`, then entry (`k`, `p`) of `eA ρ` has the coefficients of `a`. The predicate leaves
the other entries free. -/
def IsExpandA (eA : List Octet → Fin 6 → Fin 5 → Ring.V) : Prop :=
  ∀ ρ (k : Fin 6) (p : Fin 5) a n, RejNTTPoly (seedOf ρ k p) a n → ∀ u : Fin 256, eA ρ k p u = (a.getD u 0 : ℕ)

/-- The cut on ExpandA holds for the seed `ρ`. Each of the 30 calls of `RejNTTPoly` ends and rejects at most 24 draws
(section 3 of specs/unregistered-keys.md). -/
def Capped (ρ : List Octet) : Prop := ∀ k < 6, ∀ p < 5, ∃ a, ∃ n ≤ 24, RejNTTPoly (seedOf ρ k p) a n

/-- The predicate Vf^- on the key `pk`, a given `mu` and the signature `σ`, with `eA` in the place of ExpandA (section 3
of specs/unregistered-keys.md). It requires lengths of 1,952, 64 and 3,309 bytes, `Capped` on the key's
seed, a hint that decodes to `h`, a challenge `c` that SampleInBall returns within 264 bytes, and |z| < `γ1 - β` in
each coefficient. It also requires c~ = H(mu || w1Encode(UseHint(h, w)), 48), where `Ring.line9` computes w = A z - c
t1 2^13. -/
def VK (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (pk mu σ : List Octet) : Prop :=
  pk.length = 1952 ∧ mu.length = 64 ∧ σ.length = 3309 ∧ Capped (pkDecode pk).1 ∧
    ∃ h c, (sigDecode σ).2.2 = some h ∧ sibCap Shake.shake256 264 (sigDecode σ).1 = some c ∧
      (∀ i j, |(sigDecode σ).2.1 i j| < γ1 - β) ∧
      (sigDecode σ).1 = Shake.shake256 (bytesToBits (mu ++ w1Encode fun k n =>
        useHint (h k n) (line9 (eA (pkDecode pk).1) (sigDecode σ).2.1 c (pkDecode pk).2 k n))) 48

/-- The algorithm Unpack of section 3 of specs/extractable-digest.md, with `mu` as an input and with parts 0 to 10 of the
ring element `d` as the digits. It reads z from parts 0 to 9, and the hint and c from the bits of part 10, then
computes c~ and encodes the signature. It never fails: it tests neither the bounds on the digits nor the count of ones
in the hint. -/
def unpackK (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (pk mu : List Octet) (d : ℕ → ℤ) : List Octet :=
  let z : Fin 5 → Poly := fun m n => part d m n + 1024 * part d (5 + m) n - 524091
  let h : Hint := fun k n => (part d 10 n).toNat.testBit k
  let c : Poly := fun n => bit ((part d 10 n).toNat.testBit 6) - bit ((part d 10 n).toNat.testBit 7)
  let w := line9 (eA (pkDecode pk).1) z c (pkDecode pk).2
  sigEncode (Shake.shake256 (bytesToBits (mu ++ w1Encode fun k n => useHint (h k n) (w k n))) 48) z h

/-- The statement of one inner proof for unregistered keys. `a x` and `b x` hold the coefficients of the two ring elements
of the matrix of slot `x`, and `list` holds the entries (key, mu) in slot order, each standing for its record. `clear
k` holds the digest words of spare slot `k`. -/
structure KInner where
  a : ℕ → ℕ → ℤ
  b : ℕ → ℕ → ℤ
  list : List (List Octet × List Octet)
  clear : ℕ → ℕ → W

variable (l : KInner)

/-- The count of used slots: the 16 spare slots plus the length of the list. Slot 16 + i holds entry i. -/
def KInner.s : ℕ := 16 + l.list.length
/-- The key of slot `j`, for `j` at least 16: the first component of entry j - 16 of the list. It is the empty string if
the list has no such entry. -/
def KInner.pk (j : ℕ) : List Octet := (l.list.getD (j - 16) ([], [])).1
/-- The message hash mu of slot `j`, for `j` at least 16: the second component of entry j - 16 of the list. It is the
empty string if the list has no such entry. -/
def KInner.mu (j : ℕ) : List Octet := (l.list.getD (j - 16) ([], [])).2

/-- Coefficient `u` of row `c` of the pair table at slot `x` in half `π`, meant for the rows 37 to 68. A row c < 53 is
part c - 37 of `a x`, and a later row is part c - 53 of `b x`. The value is reduced modulo the half's prime `qHalf π`. -/
def KInner.rows (π x c u : ℕ) : ℤ := (if c < 53 then part (l.a x) (c - 37) u else part (l.b x) (c - 53) u) % qHalf π

/-- The statement as a `Leaf`, the form that the ranges and the decoder of the ring digest take. It has the rows `l.rows`,
the slots 16 to s - 1 as its set of signers, and the digest words `l.clear`. Its remaining field is the empty list
everywhere. -/
def KInner.view : InnerStmt := ⟨l.rows, Ico 16 l.s, fun _ => [], l.clear⟩

/-- The plane block of a slot with words `z`. It lies among the words of the signature circuit, which `sigWord` addresses
within the slot. -/
def blockL (z : ℕ → W) : ℕ → W := blk (z ∘ sigWord)

/-- The key rows of the ring check, read from the slot's own words `z`. Row c = 5 k + p below 30 holds the coefficients of
the inverse NTT of entry (k, p) of the expanded matrix, whose values `aCoef` reads. Row 30 + k holds -2^13 times the
coefficients of t1[k], which `t1Coef` reads. -/
def ownRows (z : ℕ → W) (c : ℕ) : ℕ → ℤ :=
  if c < 30 then coef (rep (intt fun u => (aCoef z (c / 5) (c % 5) u : ℕ)))
  else fun u => -2 ^ 13 * (t1Coef z (c - 30) u : ℤ)

/-- The six ring equations w = A z - c t1 2^13 modulo q hold for key rows `R` and a plane block `L`. There is a `w` such
that, for each k < 6 and u < 256, the value `yv L k u` of the planes equals 32 w_k[u] - 1 modulo q, and w_k[u] equals
coefficient u of the sum over m < 5 of R[5 k + m] z_m plus R[30 + k] c modulo q. Here z_m is `Z L m` less 524,091, c
is plane 250 plus (q - 1) times plane 251, and products are taken modulo X^256 + 1. -/
def SixRows (R : ℕ → ℕ → ℤ) (L : ℕ → W) : Prop :=
  ∃ w : ℕ → ℕ → ℤ, ∀ k < 6, ∀ u < 256, yv L k u ≡ 32 * w k u - 1 [ZMOD q] ∧
    ∑ m ∈ range 5, mulX 256 (R (5 * k + m)) (fun n => Z L m n - 524091) u +
      mulX 256 (R (30 + k)) (fun n => plane L 250 n + (q - 1) * plane L 251 n) u - w k u ≡ 0 [ZMOD q]

/-- A table `T`, which gives each slot its words, is good for the statement `l` under four conditions. For each slot from
16 to s - 1, `g1` says that the words pass `fullCirc` (the block circuit and the signature circuit) and meet the six
ring equations on the slot's own key rows, and `g4` says that they hold the slot's record at the addresses of Pub and
that the copies of Dst equal their sources. `g2` says that, modulo each half's prime, the sums over these slots of
matrix times digits equal the 16 parts of c1 and the 11 parts of c2 that the spare slots hold, and `g3` says that each
of the 16 spare slots shows its digest words. -/
structure KInner.Good (T : ℕ → ℕ → W) : Prop where
  g1 : ∀ j ∈ Ico 16 l.s, fullCirc.check (T j) ∧ SixRows (ownRows (T j)) (blockL (T j))
  g2 : ∀ π < 2, ∀ u < 256,
    (∀ k < 16, ∑ j ∈ Ico 16 l.s, ∑ i ∈ range 11, mulX 256 (turn (l.rows π j) 37 k i) (digit (blockL (T j)) i) u ≡
      Iop.Decode.c1 (blockL (T k)) u [ZMOD qHalf π]) ∧
    ∀ k < 11, ∑ j ∈ Ico 16 l.s, ∑ i ∈ range 11, mulX 256 (turn (l.rows π j) 53 k i) (digit (blockL (T j)) i) u ≡
      Iop.Decode.c2 (blockL (T k)) u [ZMOD qHalf π]
  g3 : ∀ k < 16, Shows (blockL (T k)) (l.clear k)
  g4 : ∀ j ∈ Ico 16 l.s, Holds (rowOf (l.pk j) (l.mu j)) (T j)

end Aggregate.Circuit.Unregistered.KOk
