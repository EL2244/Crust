import Refine.MoulinLines.Proof.Base
/-! # Calls that return, read forward and backward -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

theorem eq_of {α : Type} {x : Result α} {a : α} (h : x ⦃ r => r = a ⦄) : x = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h
  exact e
theorem of_bind {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x <;> simp_all
theorem of_assert {β : Type} {p : Prop} [Decidable p] {f : Unit → Result β} {r : β} (h : (massert p >>= f) = ok r) :
    p ∧ f () = ok r := by
  by_cases c : p <;> simp_all [massert]
theorem of_spec {α : Type} {x : Result α} {a : α} {p : α → Prop} (h : x ⦃ p ⦄) (e : x = ok a) : p a := (spec_ok _).1 (e ▸ h)
theorem mul_val {ty} {x y z : UScalar ty} (e : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  rw [show x.mul y = ok z from e] at this
  simp_all
theorem map_eq {α β : Type} {f : α → β} {x : Result α} {b : β} (h : x ⦃ a => f a = b ⦄) : f <$> x = ok b := by
  obtain ⟨a, rfl, rfl⟩ := spec_imp_exists h
  exact map_pure f a
theorem of_map {α β : Type} {f : α → β} {x : Result α} {b : β} (h : f <$> x = ok b) : x ⦃ a => f a = b ⦄ := by
  rw [map_eq_pure_bind] at h
  obtain ⟨a, rfl, e⟩ := of_bind h
  exact (spec_ok _).2 (by simpa [pure] using e)

/-- The fields and the sizes of a profile, one by one. -/
structure Sized (D : profile.Profile) (M : Profile) : Prop where
  prime : D.prime.val = M.q
  levels : D.levels.val = M.length
  directions : D.directions.val = MoulinLines.directions M
  plane : layout.Profile.plane D ⦃ r => r.val = M.q ^ 2 ⦄
  points : layout.Profile.points D ⦃ r => r.val = pointCount M ⦄
  lines : layout.Profile.lines D ⦃ r => r.val = M.lines ⦄
  second : layout.Profile.second D ⦃ r => r.val = pointCount M + M.lines ⦄
  outer : layout.Profile.outer D ⦃ r => r.val = outerAt M ⦄
  row_bytes : signs.Profile.row_bytes D ⦃ r => r.val = rowBytes M ⦄
  direction_bytes : signs.Profile.direction_bytes D ⦃ r => r.val = directionBytes M ⦄
  public_bytes : signs.Profile.public_bytes D ⦃ r => r.val = publicBytes M ⦄
theorem Layout.sized {D M first N} (L : Layout D M first N) : Sized D M := by
  have hs := L.sizes
  have hn := L.numbers.1
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq] at hs hn
  obtain ⟨h1, h2, -, h4, -, h6, h7, -, h9, h10, h11, -⟩ := hs
  exact ⟨hn.1, hn.2.1, hn.2.2.1, of_map h1, of_map h2, of_map h4, of_map h6, of_map h7, of_map h9, of_map h10, of_map h11⟩
end Refine.MoulinLines
