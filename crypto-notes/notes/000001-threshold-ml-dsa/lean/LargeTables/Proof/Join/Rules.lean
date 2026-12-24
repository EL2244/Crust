import LargeTables.Proof.Join.Rules.Keys
import LargeTables.Proof.Rings.Same

/-! # All four programs meet the rules of the engine -/
noncomputable section
namespace LargeTables.Run
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
variable {p : Profile} {F : Frame p}

theorem Over.sane_sketch' (ok : F.Ok) {o : F.Order} {s : F.Sketch} (hs : F.sketch o = some s) (L : F.Layout) : (s.program L).Sane := by
  cases o with
  | attempts kid n => obtain ⟨-, rfl⟩ := Rules.made_ite hs; exact Rules.sane_attempts ok kid n L
  | kits kid n => obtain ⟨-, rfl⟩ := Rules.made_ite hs; exact Rules.sane_kits ok n L
  | first => cases hs; exact Rules.sane_first ok L
  | second g o => cases hs; exact Rules.sane_second ok g o L
theorem Rules.load_le {o : F.Order} {s : F.Sketch} (hs : F.sketch o = some s) (L : F.Layout) : (s.program L).load ≤ F.load := by
  have a : (0 : ℝ) ≤ 1 / residues F.res.Λ := by positivity
  have b : (0 : ℝ) ≤ 1 / residues F.short.Λ := by positivity
  have c := le_max_left (1 / residues F.short.Λ : ℝ) (1 / residues F.long.Λ)
  have d := le_max_right (1 / residues F.short.Λ : ℝ) (1 / residues F.long.Λ)
  cases o with
  | attempts kid n =>
    obtain ⟨-, rfl⟩ := Rules.made_ite hs
    show ∑ ρ ∈ ({.bit, .short, .res} : Finset Rg), _ ≤ _
    rw [sum_insert (by simp), sum_pair (by simp), Frame.load]; linarith!
  | kits kid n =>
    obtain ⟨-, rfl⟩ := Rules.made_ite hs
    show ∑ ρ ∈ ({.bit, .long} : Finset Rg), _ ≤ _
    rw [sum_pair (by simp), Frame.load]; linarith!
  | first =>
    cases hs
    show ∑ ρ ∈ ({.bit, .long, .res} : Finset Rg), _ ≤ _
    rw [sum_insert (by simp), sum_pair (by simp), Frame.load]; linarith!
  | second g o =>
    cases hs
    show ∑ ρ ∈ ({.bit, .res} : Finset Rg), _ ≤ _
    rw [sum_pair (by simp), Frame.load]; linarith!

/-- The rows at same read wires with equal slots that have the rows of their domain. -/
theorem Rules.backed (ok : F.Ok) {o : F.Order} {s : F.Sketch} (hs : F.sketch o = some s) (L : F.Layout) (ρ : Rg) (e : F.setting.Further ρ) :
    (s.program L).Backed e := by
  have nil (h : (s.program L).further ρ e = []) : (s.program L).Backed e :=
    ⟨fun t ht => by simp [h] at ht, fun w => by rw [Program.rowValue_further, h]; exact Ideal.zero_mem _⟩
  have sane := Over.sane_sketch' ok hs L
  cases ρ <;> try exact e.elim
  obtain ⟨x, a⟩ := e
  by_cases c : s.same x ∧ a ≠ pos .long (F.base, F.first)
  swap
  · refine nil ?_
    simp only [Sketch.program, Sketch.further]
    split
    exacts [if_neg c, rfl]
  obtain rfl : s = F.firstBatch := by
    cases o with
    | attempts kid n => obtain ⟨-, rfl⟩ := Rules.made_ite hs; exact c.1.elim
    | kits kid n => obtain ⟨-, rfl⟩ := Rules.made_ite hs; exact c.1.elim
    | first => exact (Option.some.inj hs).symm
    | second g o => cases hs; exact c.1.elim
  have pl : (F.shape .long .plain).Plain := ⟨(ok.shapes .long .plain).1, (ok.shapes .long .plain).2⟩
  have one' : (F.firstBatch.program L).Even (ρ := Rg.long) one := ⟨⟨1, (map_one _).symm⟩, nofun⟩
  have eq (y) : (F.firstBatch.program L).Even (ρ := Rg.long) (wire (F := F) (ρ := .long) (.equal y) (-4)) :=
    ⟨⟨((-4 : ℤ) : _), (map_intCast ..).symm⟩, List.forall_mem_singleton.2 ⟨⟨1, (map_one _).symm⟩, Nat.succ_ne_zero _, pl⟩⟩
  have gr (k) : (F.firstBatch.program L).Even (ρ := Rg.long) (wire (F := F) (ρ := .long) (.gramEq k)) :=
    ⟨⟨((0 : ℤ) : _), (map_intCast ..).symm⟩, List.forall_mem_singleton.2 ⟨⟨1, (map_one _).symm⟩, Nat.succ_ne_zero _, pl⟩⟩
  have main {h r l out} (made : F.firstBatch.made .long x = some (h, .sums r (once l), out))
      (even : ∀ t ∈ l, ∃ x y, t.2.2 = .prod x y ∧ (F.firstBatch.program L).Even x ∧ (F.firstBatch.program L).Even y) :
      (F.firstBatch.program L).Backed (ρ := Rg.long) (x, a) := by
    have hv : (F.firstBatch.program L).value Rg.long (x, pos .long (F.base, F.first)) =
        some ⟨x, pos .long (F.base, F.first), F.unit .long (pos .long (F.base, F.first)) h, .values l⟩ := by simp [Sketch.program, made, once]
    have he : (F.firstBatch.program L).further Rg.long (x, a) =
        (-1, pos .long (F.base, F.first), .prod ⟨[(1, x)], 0⟩ ⟨[], 1⟩) :: l.map fun t => (t.1, a, t.2.2) := by
      simp only [Sketch.program, Sketch.further, made]
      exact (if_pos c).trans (by simp [once, pos])
    refine ⟨fun t ht => ?_, Program.same_mem hv rfl even he⟩
    obtain ⟨k, -, -, -, rd, -⟩ := sane.values _ _ _ hv
    have le : (F.firstBatch.program L).round (ρ := Rg.long) x ≤ (F.firstBatch.program L).depth := by
      have := (sane.wires Rg.long x).2.2; rw [k] at this; exact this.2
    rw [he] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact List.forall_mem_singleton.2 ⟨k ▸ nofun, Nat.lt_succ_of_le le, empty_subset _⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨_, _, e, -⟩ := even u hu
      have := rd u hu
      simp only [e] at this ⊢
      exact fun t ht => ⟨(this t ht).1, (this t ht).2.1.trans_le (le.trans (Nat.le_succ _)), empty_subset _⟩
  cases x <;> try exact c.1.elim
  · refine main rfl fun t ht => ?_
    simp only [Frame.star, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨_, _, rfl, eq _, eq _⟩
  · exact main rfl (List.forall_mem_singleton.2 ⟨_, _, rfl, gr _, one'⟩)
  · exact main rfl fun t ht => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht; exact ⟨_, _, rfl, gr _, gr _⟩

theorem programsGood : ProgramsGood := by
  intro p F X C' ok hX x y hy
  rcases x with x | x
  · obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨h1, h2⟩ := hX _ P hP
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hP
    have := Over.sane_sketch' ok hs (X x.1)
    exact ⟨⟨this.depth, this.wires, this.values, this.covers, this.lifts, h2, Rules.backed ok hs _⟩, h1, Rules.load_le hs _⟩
  · cases hy

end LargeTables.Run
