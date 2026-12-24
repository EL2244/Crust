import Refine.MoulinLines.Proof.Good
import Refine.MoulinLines.Proof.Calls
/-! # The sizes of a profile whose fields fit the model -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

/-- The count of class c in the mixed direction, and entry r of row c of a table of runs. -/
def countAt (D : profile.Profile) (c : ℕ) : ℕ := D.counts.val[c]!.val
def entryAt {ty : UScalarTy} (t : Std.Array (Std.Array (UScalar ty) 6#usize) 3#usize) (c r : ℕ) : ℕ := t.val[c]!.val[r]!.val
/-- The first level after n runs of class c, and the weight that these runs give to level k. -/
def startAt (D : profile.Profile) (c : ℕ) : ℕ → ℕ
  | 0 => 4
  | n + 1 => startAt D c n + entryAt D.lengths c n
def pickAt (D : profile.Profile) (c k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => if startAt D c n ≤ k ∧ k < startAt D c (n + 1) then entryAt D.weights c n else pickAt D c k n
/-- The fields of D give the numbers of M. -/
structure Fits (D : profile.Profile) (M : Profile) (first : Fin 3 → M.Line) : Prop where
  prime : D.prime.val = M.q
  levels : D.levels.val = M.length
  directions : D.directions.val = MoulinLines.directions M
  attempts : D.attempts.val = M.attempts
  one : (first 1).val = M.q ^ 2 * D.mixed.val + countAt D 0
  two : (first 2).val = first 1 + countAt D 1
  skip : M.skip.1 = first 2 + countAt D 2
  rest : M.skip.1 + M.skip.2 = M.q ^ 2 * D.mixed.val + M.q ^ 2
  stop : ∀ c < 3, startAt D c 6 = M.length
  picks : ∀ c < 3, ∀ k < M.length, pickAt D c k 6 = levelWeight M first c k

namespace Fits
variable {D : profile.Profile} {M : Profile} {first : Fin 3 → M.Line} (F : Fits D M first) (G : Good M first)
include F G
open layout signs

omit F in
theorem bounds : M.q ^ 2 < 2 ^ 16 ∧ pointCount M < 2 ^ 23 ∧ rowBytes M < 2 ^ 6 ∧ M.length * M.q < 2 ^ 15 ∧
    directionBytes M < 2 ^ 21 ∧ publicBytes M < 2 ^ 27 := by
  have h1 : M.q ^ 2 < 2 ^ 16 := by rw [sq]; exact (Nat.mul_lt_mul'' G.q G.q).trans_eq rfl
  have h2 : rowBytes M < 2 ^ 6 := by have := G.q; unfold rowBytes; omega
  have h3 : M.length * M.q < 2 ^ 15 := (Nat.mul_lt_mul'' G.length.2 G.q).trans_eq rfl
  have h4 : directionBytes M < 2 ^ 21 := (Nat.mul_lt_mul'' h3 h2).trans_eq rfl
  exact ⟨h1, (Nat.mul_lt_mul'' G.length.2 h1).trans_eq rfl, h2, h3, h4, (Nat.mul_lt_mul'' G.directions h4).trans_eq rfl⟩
omit F G in
theorem times_spec (x y : Usize) {a b : ℕ} (hx : x.val = a) (hy : y.val = b) (h : a * b < 2 ^ 32) :
    x * y ⦃ r => r.val = a * b ⦄ := by
  subst hx hy
  exact Usize.mul_spec (by scalar_tac)
omit F G in
theorem count_spec (c : Usize) (hc : c.val < 3) : D.counts.index_usize c ⦃ r => r.val = countAt D c.val ⦄ :=
  spec_mono (Array.index_usize_spec _ c (by simpa using hc)) fun r h => by
    rw [h, countAt, getElem!_pos D.counts.val c.val (by simpa using hc)]

theorem plane_spec : Profile.plane D ⦃ r => r.val = M.q ^ 2 ⦄ := by
  have := (bounds G).1
  rw [sq] at this ⊢
  exact times_spec _ _ F.prime F.prime (by omega)
theorem points_spec : Profile.points D ⦃ r => r.val = pointCount M ⦄ := by
  unfold Profile.points
  step with plane_spec F G as ⟨i, hi⟩
  exact times_spec _ _ F.levels hi ((bounds G).2.1.trans (by norm_num))
theorem dropped_spec : Profile.dropped D ⦃ r => r.val = M.skip.2 ⦄ := by
  have := F.one; have := F.two; have := F.skip; have := F.rest
  unfold Profile.dropped
  step with plane_spec F G as ⟨i, hi⟩
  step with count_spec as ⟨c0, h0⟩
  step as ⟨i2, h2⟩
  step with count_spec as ⟨c1, h1⟩
  step as ⟨i4, h4⟩
  step with count_spec as ⟨c2, h5⟩
  step as ⟨r, hr⟩
  omega
theorem lines_spec : layout.Profile.lines D ⦃ r => r.val = M.lines ⦄ := by
  have := G.all; have := Nat.mul_lt_mul'' G.directions (bounds G).1
  unfold layout.Profile.lines
  step with plane_spec F G as ⟨i, hi⟩
  step with times_spec _ _ F.directions hi (by omega) as ⟨i1, h1⟩
  step with dropped_spec F G as ⟨i2, h2⟩
  step as ⟨r, hr⟩
  omega
theorem coordinates_spec : Profile.coordinates D ⦃ r => r.val = 2816 * M.attempts ⦄ := by
  have := M.fits; have := G.order.2.2
  rw [mul_comm]
  exact times_spec _ _ F.attempts (by unfold moulin_core.dist.COORDINATES; rfl) (by omega)
theorem second_spec : Profile.second D ⦃ r => r.val = pointCount M + M.lines ⦄ := by
  have := (bounds G).2.1; have := G.order.2.2
  unfold Profile.second
  step with points_spec F G as ⟨i, hi⟩
  step with lines_spec F G as ⟨i1, h1⟩
  step as ⟨r, hr⟩
  omega
theorem outer_spec : Profile.outer D ⦃ r => r.val = outerAt M ⦄ := by
  have := (bounds G).2.1; have := G.order.2.2
  unfold Profile.outer outerAt
  step with points_spec F G as ⟨i, hi⟩
  step with lines_spec F G as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨r, hr⟩
  omega
theorem signs_spec : Profile.signs D ⦃ r => r.val = outerAt M + 2816 * M.attempts ⦄ := by
  have := (bounds G).2.1; have := G.order.2.2; have := M.fits
  have : outerAt M = pointCount M + 2 * M.lines := rfl
  unfold Profile.signs
  step with outer_spec F G as ⟨i, hi⟩
  step with coordinates_spec F G as ⟨i1, h1⟩
  step as ⟨r, hr⟩
  omega
theorem row_bytes_spec : Profile.row_bytes D ⦃ r => r.val = rowBytes M ⦄ := by
  have := G.q; have := F.prime
  unfold Profile.row_bytes rowBytes
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  omega
theorem direction_bytes_spec : Profile.direction_bytes D ⦃ r => r.val = directionBytes M ⦄ := by
  unfold Profile.direction_bytes
  step with times_spec _ _ F.levels F.prime ((bounds G).2.2.2.1.trans (by norm_num)) as ⟨i, hi⟩
  step with row_bytes_spec F G as ⟨i1, h1⟩
  exact times_spec _ _ hi h1 ((bounds G).2.2.2.2.1.trans (by norm_num))
theorem public_bytes_spec : Profile.public_bytes D ⦃ r => r.val = publicBytes M ⦄ := by
  unfold Profile.public_bytes
  step with direction_bytes_spec F G as ⟨i, hi⟩
  exact times_spec _ _ F.directions hi ((bounds G).2.2.2.2.2.trans (by norm_num))
theorem row_spec (a k b : Usize) (ha : a.val < MoulinLines.directions M) (hk : k.val < M.length) (hb : b.val < M.q) :
    Profile.row D a k b ⦃ r => r.val = rowAt M a.val k.val b.val ⦄ := by
  have h1 := Nat.mul_lt_mul'' (bounds G).2.2.2.2.1 (ha.trans G.directions)
  have h2 := (Digit.lt hk hb).trans (Nat.mul_lt_mul'' G.q G.length.2)
  have h3 := Nat.mul_lt_mul'' (bounds G).2.2.1 h2
  unfold Profile.row rowAt
  step with direction_bytes_spec F G as ⟨i, hi⟩
  step with times_spec _ a hi rfl (by omega) as ⟨i1, e1⟩
  step with row_bytes_spec F G as ⟨i2, e2⟩
  step with times_spec _ k F.prime rfl (by omega) as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step with times_spec _ i4 e2 (e4.trans (by rw [e3])) (by omega) as ⟨i5, e5⟩
  step as ⟨r, hr⟩
  omega
end Fits
end Refine.MoulinLines
