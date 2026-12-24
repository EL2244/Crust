import Aggregate.Unregistered.Statement.Key.Fips
import Aggregate.Unregistered.Statement.Key.Sig
import Aggregate.Unregistered.Statement.Key.WideDefs
/-! # The meaning of a slot for unregistered keys

This module states what the words of one slot mean in the form for unregistered keys (sections 4 and 5 of specs/unregistered-keys.md). The function `z` gives
the words of the slot, and the check is that of a slot in use. `Holds` says
that the public words match the record and that each copy equals its source, and `aCoef` and `t1Coef` read
coefficients from bit planes as sides 2 and 3 of the link do. `WideSound` claims that a slot that passes the check and
satisfies `Holds` for a record holds the output of ExpandA within the cut, the vector t1 of the key, and signature
words that satisfy `SigMeans` and carry the record's message hash. -/

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ

/-- The condition that link 3 tests, for one slot with words `z` and record `row`. At each address `a` of `pubAt` (the set
Pub), the slot's word equals `pubWord row a`. For each pair in `copies`, the words at its two addresses are equal, so
each copy of the set Dst equals its source. -/
def Holds (row : ℕ → W) (z : ℕ → W) : Prop :=
  (∀ a ∈ pubAt, z (wordAt a) = pubWord row a) ∧ ∀ p ∈ copies, z (wordAt p.1) = z (wordAt p.2)

/-- The number below 2^n whose bit e, for each e < n, is bit `u` of the slot's word at the address `f e`. -/
def planes (z : ℕ → W) (n : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ e ∈ Finset.range n, ((z (wordAt (f e))).getLsbD u).toNat * 2 ^ e

/-- Coefficient `u` of entry (k, p) of the matrix A in the NTT domain, read from 23 bit planes of lane 31 as the link rows
LA read it. For p < 4, its bit e is bit u mod 64 of the word at block k + 8 p and step u div 64 + 4 e. Otherwise its
bit e is bit u mod 64 of the copy at block k + 8 (u div 64) and step 96 + e, which serves p = 4. -/
def aCoef (z : ℕ → W) (k p u : ℕ) : ℕ :=
  planes z 23 (fun e => if p < 4 then lane31 k p (u / 64 + 4 * e) else lane31 k (u / 64) (96 + e)) (u % 64)

/-- Coefficient `u` of polynomial `k` of t1, read from 10 bit planes as the link rows for t1 read it. Its bit e is bit u
mod 64 of the word at the address `t1At k (u / 64) e`. -/
def t1Coef (z : ℕ → W) (k u : ℕ) : ℕ := planes z 10 (t1At k (u / 64)) (u % 64)

/-- The claim covers every key `pk` of 1,952 bytes, every string `mu` of 64 bytes, and all slot words `z` that pass
`fullCirc.check` and satisfy `Holds` for the record `rowOf pk mu`. First, for each k < 6 and p < 5, the 256 values
`aCoef z k p` are the output of `RejNTTPoly` on the seed of entry (k, p) built from the key's rho, with at most 24
rejected draws. Second, each value `t1Coef z k u` equals coefficient `u` of polynomial `k` of the vector t1 that
`pkDecode` reads from the key. Third, the words of the signature circuit, `z ∘ sigWord`, satisfy `SigMeans`, and the
message hash `muIn` read from them equals `mu`. -/
def WideSound : Prop :=
  ∀ (pk mu : List Octet) (z : ℕ → W), pk.length = 1952 → mu.length = 64 → fullCirc.check z → Holds (rowOf pk mu) z →
    (∀ k < 6, ∀ p < 5, ∃ n ≤ 24, RejNTTPoly (seedOf (pkDecode pk).1 k p) ((List.range 256).map (aCoef z k p)) n) ∧
    (∀ (k : Fin 6) (u : Fin 256), (t1Coef z k u : ℤ) = (pkDecode pk).2 k u) ∧
    SigMeans (z ∘ sigWord) ∧ muIn (z ∘ sigWord) = mu

end Aggregate.Circuit.Unregistered
