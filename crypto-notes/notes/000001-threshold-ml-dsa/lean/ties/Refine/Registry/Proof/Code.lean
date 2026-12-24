import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Inner.Proof.Verifier.Mass
import Digest.Ring
import Refine.Registry.Proof.CodePoints

/-! # The code -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset aggregate_registry Aggregate.Iop Aggregate.Iop.Fidelity Rust
open Aggregate.Iop.Inner (prime gen regPoint powExp np)
open Aggregate

open Refine.Registry.Code

abbrev Poly := Array U32 256#usize
abbrev Column := alloc.vec.Vec U32

/-- The value c holds the points of coset k for the prime of half π, and the values at which the transform splits. -/
structure IsCoset (π : Fin 2) (k : ℕ) (c : code.Coset) : Prop where
  points_length : c.points.val.length = 8192
  points : ∀ y < 8192, c.points.val[y]!.val = (regPoint π (k, y)).val
  splits_length : c.splits.val.length = 8192
  splits : ∀ s < 13, ∀ j < 2 ^ s, c.splits.val[2 ^ s + j]!.val = (regPoint π (k, j * 2 ^ (13 - s)) ^ 2 ^ (12 - s)).val
/-- The column holds f at the points of coset k. -/
def Values (π : Fin 2) (k : ℕ) (c : Column) (f : ZMod (prime π) → ZMod (prime π)) : Prop :=
  c.val.length = 8192 ∧ ∀ y < 8192, c.val[y]!.val = (f (regPoint π (k, y))).val

theorem val_pow {p : ℕ} [NeZero p] (x : ZMod p) (e : ℕ) : (x ^ e).val = x.val ^ e % p := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_pow, ZMod.val_natCast]

theorem coset_spec (π : Fin 2) (Q : U64) (g : U32) (k : Usize) (hQ : Q.val = prime π) (hg : g.val = gen π) (hk : k.val < 512) :
    code.coset Q g k ⦃ c => IsCoset π k.val c ⦄ := by
  obtain ⟨b1, b2, -⟩ := prime_bounds π
  refine spec_mono (coset_gen Q g k (by omega) (by omega) (by omega)) fun c ⟨hp, hs⟩ => ?_
  obtain ⟨pl, pg⟩ := map_get hp
  have sl : c.splits.val.length = 8192 := by
    have := congrArg List.length hs; rw [List.length_map, splitsOf_length] at this; exact this
  refine ⟨pl, fun y hy => by rw [pg y hy, hQ, hg, regPoint_val], sl, fun s hs' j hj => ?_⟩
  have hi : 2 ^ s + j < 8192 := by
    have : 2 ^ s ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := congrArg (·[2 ^ s + j]!) hs
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, ← getElem!_pos _ _ (by omega),
    splitsOf_get _ _ 13 s hs' j hj] at this
  rw [this, val_pow, regPoint_val, hQ, hg]

theorem sum_by64 {R : Type} [AddCommMonoid R] (g : ℕ → R) (A : ℕ) :
    ∑ pos ∈ range (64 * A), g pos = ∑ a ∈ range A, ∑ l ∈ range 64, g (64 * a + l) := by
  induction A with
  | zero => simp
  | succ A ih => rw [show 64 * (A + 1) = 64 * A + 64 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun a => ∑ l ∈ range 64, g (64 * a + l)) A]

/-- The facts on the points of a coset that the generic lemmas take. -/
theorem coset_facts {π : Fin 2} {k : ℕ} {c : code.Coset} (hc : IsCoset π k c) :
    let P := fun y => (regPoint π (k, y)).val
    c.points.val.map (·.val) = (List.range 8192).map P ∧ c.splits.val.length = 8192 ∧
    (∀ s < 13, ∀ j < 2 ^ s, c.splits.val[2 ^ s + j]!.val = P (j * 2 ^ (13 - s)) ^ 2 ^ (12 - s) % prime π) ∧
    (∀ y < 8192, (P y : ZMod (prime π)) ^ 8192 = (P 0 : ZMod (prime π)) ^ 8192) ∧
    (∀ s < 13, ∀ y < 8192, (P y : ZMod (prime π)) ^ 2 ^ (12 - s) = (if y % 2 ^ (13 - s) < 2 ^ (12 - s) then 1 else -1) *
      (P (y / 2 ^ (13 - s) * 2 ^ (13 - s)) : ZMod (prime π)) ^ 2 ^ (12 - s)) := by
  intro P
  have : NeZero (prime π) := ⟨by have := (prime_bounds π).1; omega⟩
  have cast : ∀ y, (P y : ZMod (prime π)) = regPoint π (k, y) := fun y => ZMod.natCast_zmod_val _
  refine ⟨List.ext_getElem (by simp [hc.points_length]) fun y h1 h2 => ?_, hc.splits_length, fun s hs j hj => ?_,
    fun y _ => by rw [cast, cast, points_z], fun s hs y _ => by rw [cast, cast, points_split π k s y hs]⟩
  · have hy : y < 8192 := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← getElem!_pos _ _ (by simpa using h1), hc.points y hy]
  · rw [hc.splits s hs j hj, val_pow]

theorem push_columns_spec (π : Fin 2) (Q : U64) (hQ : Q.val = prime π) {k : ℕ} {c : code.Coset} (hc : IsCoset π k c)
    (out : alloc.vec.Vec Column) (ho : out.val.length ≤ 2 ^ 16) (rows : Slice Poly) (stride blocks : Usize) (n : ℕ)
    (hn : 7 ≤ n ∧ n ≤ 12) (hb : 8192 * blocks.val = 64 * 2 ^ n) (hs : stride.val ≤ 64) (hr : rows.val.length = 2 ^ n * stride.val) :
    code.push_columns Q out c rows stride blocks ⦃ r => ∃ new, r.val = out.val ++ new ∧ new.length = 4 * stride.val ∧
      ∀ i < 4 * stride.val, Values π k new[i]! fun z => ∑ a ∈ range (2 ^ n), ∑ l ∈ range 64,
        (rows.val[a * stride.val + i / 4]!.val[64 * (i % 4) + l]!.val : ZMod (prime π)) * z ^ (64 * a + l) ⦄ := by
  obtain ⟨b1, b2, -⟩ := prime_bounds π
  have : NeZero (prime π) := ⟨by omega⟩
  obtain ⟨fP, fSl, fSg, fz, fc⟩ := coset_facts hc
  have hb' : 1 ≤ blocks.val := by
    have : 64 * 2 ^ 7 ≤ 64 * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hn.1)
    omega
  refine spec_mono (push_columns_gen Q (by omega) (by omega) c _ fP fSl (by rw [hQ]; exact fSg) (by rw [hQ]; exact fz)
    (by rw [hQ]; exact fc) out ho rows stride blocks n hn.2 hb hb' hs hr) fun r ⟨new, e1, e2, e3⟩ => ⟨new, e1, e2, fun i hi => ?_⟩
  obtain ⟨c1, c2⟩ := e3 i hi
  refine ⟨c1, fun y hy => ?_⟩
  obtain ⟨d1, d2⟩ := c2 y hy
  rw [hQ] at d1 d2
  rw [← Nat.mod_eq_of_lt d1, ← ZMod.val_natCast, d2, hb, sum_by64]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l hl => ?_
  have hl := Finset.mem_range.1 hl
  rw [ZMod.natCast_zmod_val, coefAt, show (64 * a + l) / 64 = a by omega, show (64 * a + l) % 64 = l by omega]

theorem push_powers_spec (π : Fin 2) (Q : U64) (hQ : Q.val = prime π) {k : ℕ} {c : code.Coset} (hc : IsCoset π k c)
    (out : alloc.vec.Vec Column) (ho : out.val.length ≤ 2 ^ 16) (n : Usize) (hn : n.val ≤ 12) :
    code.push_powers Q out c n ⦃ r => ∃ new, r.val = out.val ++ new ∧ new.length = np n.val ∧
      ∀ j < np n.val, Values π k new[j]! fun z => z ^ powExp n.val j ⦄ := by
  obtain ⟨b1, b2, -⟩ := prime_bounds π
  have : NeZero (prime π) := ⟨by omega⟩
  obtain ⟨fP, -, -, -, -⟩ := coset_facts hc
  refine spec_mono (push_powers_gen Q (by omega) (by omega) c _ fP out ho n hn) fun r ⟨new, e1, e2⟩ => ?_
  have hl := e2.length_eq
  rw [powList_eq, List.length_map, List.length_range] at hl
  refine ⟨new, e1, hl.symm, fun j hj => ?_⟩
  obtain ⟨-, e3⟩ := List.forall₂_iff_get.1 e2
  have hj1 : j < (powList n.val).length := by rw [powList_eq]; simpa using hj
  have := e3 j hj1 (by omega)
  simp only [List.get_eq_getElem] at this
  rw [← getElem!_pos new j (by omega)] at this
  have pe : (powList n.val)[j] = powExp n.val j := by simp [powList_eq]
  rw [pe] at this
  obtain ⟨p1, p2⟩ := this
  refine ⟨p1, fun y hy => ?_⟩
  rw [p2 y hy, hQ, val_pow]

end Refine.Registry
