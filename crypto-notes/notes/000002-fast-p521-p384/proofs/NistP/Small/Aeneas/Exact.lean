import NistP.Small.End
/-! # Routines that keep their contract exist -/
namespace NistP.Small
open NistP.SmallBase

/-- v is the affine multiple that a call of the routine asks for. -/
def Asks (C : Curve) (name : String) (l : List (List ℕ)) (v : C.F × C.F) : Prop :=
  let n (i : ℕ) := (l.getD i []).headD 0
  ∃ P : C.Point, (if name = "times" ∨ name = "open times" then Rep.jac P (n 2 : C.F) (n 3) (n 4) else P = C.G) ∧ IsAff ((n 1 : C.S) • P) v.1 v.2

@[reducible] noncomputable def exact (C : Curve) : Routines :=
  ⟨fun name l => let v := Classical.epsilon (Asks C name l); [[v.1.val], [v.2.val], [1]]⟩

theorem exact_gives (C : Curve) (r : Expect.Whole) : @Expect.Whole.Gives (exact C) r C := fun k pt P k0 k1 hP => by
  have nz : P ≠ 0 := by split at hP; exacts [let ⟨_, _, a, _⟩ := hP.2; a.ne_zero, hP ▸ C.G_ne_zero]
  obtain ⟨x, y, a⟩ := exists_isAff (P := (k : C.S) • P) (smul_ne_zero ((Curve.natCast_S_ne_zero_iff k1).2 k0) nz)
  obtain ⟨pnt, jac⟩ := r
  have e (v) : Asks C (Expect.Whole.label ⟨pnt, jac⟩) ([ones] :: [k] :: if pnt then [[pt 0], [pt 1], [pt 2]] else []) v ↔
      ∃ Q : C.Point, (if pnt then Rep.jac Q (pt 0 : C.F) (pt 1) (pt 2) else Q = C.G) ∧ IsAff ((k : C.S) • Q) v.1 v.2 := by cases pnt <;> simp [Asks, Expect.Whole.label]
  obtain ⟨Q, q, b⟩ := (e _).1 (Classical.epsilon_spec ⟨(x, y), (e _).2 ⟨P, by cases pnt <;> simp_all, a⟩⟩)
  obtain rfl : Q = P := by
    cases pnt
    · exact Eq.trans q (Eq.symm hP)
    · obtain ⟨_, _, c, z, e, f⟩ := q; obtain ⟨-, _, _, c', -, e', f'⟩ := hP
      exact c.point_eq (by rwa [mul_right_cancel₀ (pow_ne_zero 2 z) (e.symm.trans e'), mul_right_cancel₀ (pow_ne_zero 3 z) (f.symm.trans f')])
  show ∃ (t : ℕ → ℕ) (u : ℕ → C.F), (∀ j < 3, List.getD [[_], [_], [1]] j [] = _ ∧ _) ∧ _
  generalize Classical.epsilon (Asks C _ _) = v at b ⊢
  have := C.p_prime.one_lt; have := ZMod.val_lt v.1; have := ZMod.val_lt v.2
  refine ⟨fun | 0 => v.1.val | 1 => v.2.val | _ => 1, fun | 0 => v.1 | 1 => v.2 | _ => 1, fun j hj => ?_, _, _, b, one_ne_zero, by simp⟩
  interval_cases j <;> exact ⟨rfl, by simp only; omega, by simp⟩

theorem exact_opens (C : Curve) : @Opens (exact C) C := fun u u0 u1 => by
  have same (a b : String) (l) (h : (a = "times" ∨ a = "open times") ↔ (b = "times" ∨ b = "open times")) : (exact C).fn a l = (exact C).fn b l := by
    have : Asks C a l = Asks C b l := by funext v; simp only [Asks, h]
    simp only [Routines.fn, this]
  refine ⟨?_, fun x y Q hx hy q => ?_⟩
  · obtain ⟨t, v, a, x, y, b, c, d⟩ := exact_gives C ⟨false, true⟩ u (fun _ => 0) C.G u0 u1 rfl
    exact ⟨t, fun j hj => ⟨by rw [same "open base" "base" _ (by simp)]; exact (a j hj).1, (a j hj).2.1⟩, x, y, b, by rw [(a 0 (by decide)).2.2, (a 1 (by decide)).2.2, (a 2 (by decide)).2.2]; exact ⟨c, d⟩⟩
  · obtain ⟨t, v, a, x', y', b, c, d⟩ := exact_gives C ⟨true, true⟩ u (fun | 0 => x | 1 => y | _ => 1) Q u0 u1
      ⟨fun i hi => by have := C.p_prime.one_lt; interval_cases i <;> assumption, _, _, q, by simp, by simp, by simp⟩
    exact ⟨t, fun j hj => ⟨by rw [same "open times" "times" _ (by simp)]; exact (a j hj).1, (a j hj).2.1⟩, x', y', b, by rw [(a 0 (by decide)).2.2, (a 1 (by decide)).2.2, (a 2 (by decide)).2.2]; exact ⟨c, d⟩⟩

end NistP.Small
