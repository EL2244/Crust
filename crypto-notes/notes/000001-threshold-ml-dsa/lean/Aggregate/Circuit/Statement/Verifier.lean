import Aggregate.Circuit.Statement.Ntt
import Aggregate.Circuit.Statement.SampleInBall
/-! # SampleInBall with and without a cap, and the primitives of Verify_internal

This module defines SampleInBall (FIPS 204, Algorithm 29) on a capped stream (`sibCap`) and without a cap (`sibFips`).
It also defines `IsXof`, the two properties of SHAKE256 that the proofs use,
and collects the primitives of Verify_internal in `fips`,
with the hash and ExpandA left abstract.
For a hash that satisfies `IsXof`
it proves that `sibFips` returns the output of `sibCap`
at any cap for which `sibCap` succeeds.
For any hash it proves
that every coefficient of `sibFips`
is -1, 0 or 1. -/
open Aggregate.Circuit.Ball

namespace Aggregate.Circuit.Ring

open Aggregate.Circuit Aggregate.Circuit.Compact

attribute [local irreducible] ball

/-- `IsXof H` states the two properties of SHAKE256 that the proofs use. Field `len` says that `H s n` has exactly `n`
bytes. Field `pre` says that for `n ≤ m` the output of length `n` is the first `n` bytes of the output of length `m`. -/
structure IsXof (H : List Bool → ℕ → List Octet) : Prop where
  len : ∀ s n, (H s n).length = n
  pre : ∀ s n m, n ≤ m → H s n = (H s m).take n

/-- `sibCap H B ct` runs SampleInBall (FIPS 204, Algorithm 29) on the first `B` bytes of `H` applied to the bits of `ct`.
It returns `none` when these bytes do not suffice to finish the sampling. -/
def sibCap (H : List Bool → ℕ → List Octet) (B : ℕ) (ct : List Octet) : Option Poly :=
  sampleInBall (H (bytesToBits ct) B)

open Classical in
/-- `sibFips H ct` is SampleInBall with an unbounded XOF, as FIPS 204 writes it. It returns the output of `sibCap` at the
least byte count `B` for which `sibCap` succeeds, and the zero polynomial if no count suffices. -/
noncomputable def sibFips (H : List Bool → ℕ → List Octet) (ct : List Octet) : Poly :=
  if h : ∃ B, (sibCap H B ct).isSome = true then (sibCap H (Nat.find h) ct).get (Nat.find_spec h) else 0

/-- `fips H eA` collects the primitives of Verify_internal, with a matrix held as 6 x 5 polynomials in the NTT domain. The
hash `H` and the matrix expansion `eA` are arbitrary parameters. SampleInBall is the uncapped `sibFips H`, and `line9`
computes A z - c t1 2^13 as line 9 of Algorithm 8 of FIPS 204 does. -/
noncomputable def fips (H : List Bool → ℕ → List Octet) (eA : List Octet → Fin 6 → Fin 5 → V) : Prims :=
  ⟨Fin 6 → Fin 5 → V, H, eA, sibFips H, line9⟩

theorem sibFips_of_cap {H} (hH : IsXof H) {B ct c} (e : sibCap H B ct = some c) : sibFips H ct = c := by
  have h : ∃ B, (sibCap H B ct).isSome = true := ⟨B, by rw [e]; rfl⟩
  classical
  unfold sibFips
  rw [dif_pos h]
  have hle : Nat.find h ≤ B := Nat.find_min' h (by rw [e]; rfl)
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec h)
  have h2 := sampleInBall_append ((H (bytesToBits ct) B).drop (Nat.find h)) (show sampleInBall _ = some c' from hc')
  rw [hH.pre _ _ _ hle, List.take_append_drop] at h2
  have : c' = c := Option.some.inj (h2.symm.trans e)
  simp [hc', this]

theorem sibFips_ternary (H) (ct : List Octet) (n : Fin 256) :
    sibFips H ct n = -1 ∨ sibFips H ct n = 0 ∨ sibFips H ct n = 1 := by
  classical
  unfold sibFips
  split_ifs with h
  · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (Nat.find_spec h)
    have e : (sibCap H (Nat.find h) ct).get (Nat.find_spec h) = c' := by simp [hc']
    rw [e]
    have hm := sampleInBall_mem (s := H (bytesToBits ct) (Nat.find h)) (c := c') hc'
    rw [mem_ball] at hm
    exact hm.1 n
  · exact Or.inr (Or.inl rfl)

end Aggregate.Circuit.Ring
