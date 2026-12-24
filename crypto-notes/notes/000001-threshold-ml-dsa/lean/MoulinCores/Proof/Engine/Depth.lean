import MoulinCores.Statement.Engine.Programs

/-! # The last round that the check waits for, and the last round of all -/
namespace MoulinCores.Run.Depth
open Common SeedEngine SeedEngine.Setting Frame Classical
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} (L : F.Layout C C')

theorem tail_le : o.tail ≤ o.depth := by unfold Order.tail; split_ifs <;> omega
theorem depth_eq : (o.program' L).depth = o.depth - if L.beside then o.tail else 0 := rfl
theorem span_eq : (o.program' L).span = o.depth := by
  have := tail_le (o := o)
  show (o.depth - if L.beside then o.tail else 0) + (if L.beside then o.tail else 0) = _
  split_ifs <;> omega
theorem depth_le : (o.program' L).depth ≤ o.depth := Nat.sub_le ..
theorem le_depth : o.depth - o.tail ≤ (o.program' L).depth := by rw [depth_eq]; split_ifs <;> omega
theorem plain (h : o.program = .attempts) : o.depth - o.tail = max (if o.Fresh then 5 else 0) (o.ready + F.core.carry.depth) := by
  simp only [Order.tail, Order.depth, h, if_true]; omega
theorem other (h : o.program ≠ .attempts) : (o.program' L).depth = o.depth := by
  rw [depth_eq, Order.tail, if_neg h, ite_self]; rfl
theorem flat (h : F.tagged = false ∨ L.beside = false) : (o.program' L).tail = 0 := by
  show (if L.beside then o.tail else 0) = 0
  rcases h with h | h
  · unfold Order.tail Order.depth
    split_ifs with _ e
    exacts [by simp [e, h], by simp [e, h], rfl, rfl]
  · simp [h]
theorem unloose {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} (h : P.Shape X) {x} (n : ¬ P.Loose x) : P.round x ≤ P.depth :=
  not_lt.1 fun z => n (h.late x z (h.places x).2)
theorem five {a b} (h : o.New a b) : 5 ≤ (o.program' L).depth :=
  le_trans (by rw [plain h.1.1, if_pos ⟨a, b, h⟩]; exact le_max_left ..) (le_depth L)
theorem ready (h : o.program = .attempts) : o.ready + F.core.carry.depth ≤ (o.program' L).depth :=
  le_trans (by rw [plain h]; exact le_max_right ..) (le_depth L)
theorem sends (h : o.program = .attempts) : o.sends ≤ (o.program' L).depth :=
  ((le_max_right _ _).trans (Nat.le_add_right ..)).trans (ready L h)

end MoulinCores.Run.Depth
