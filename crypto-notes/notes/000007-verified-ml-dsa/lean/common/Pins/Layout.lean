import Pins.LayoutDef
import Runs.Shows
/-! The conditions on a call leave the rest of the state free. -/
namespace MlDsa.Pins
open Lang Processor Isa.Core

theorem load_same {m m' : Mem} {n a} (h : ∀ k < n, m' (.ofNat 64 (a + k)) = m (.ofNat 64 (a + k))) : load m' a n = load m a n :=
  Control.readNat_same n _ fun k x => by rw [← BitVec.ofNat_add]; exact h k x
theorem ready_same {c : Call} {s s' ins} (h : c.Ready s ins) (e : c.Same s s') : c.Ready s' ins := by
  obtain ⟨e0, e3, e4⟩ := e
  have m : ∀ r ∈ (c.top, c.over) :: c.rights.read, ∀ k < r.2, s'.mem (.ofNat 64 (r.1 + k)) = s.mem (.ofNat 64 (r.1 + k)) := fun r x k y =>
    e4 _ (List.any_eq_true.2 ⟨r, x, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
  have b : ∀ r ∈ (c.top, c.over) :: c.rights.read, bytes s'.mem r.1 r.2 = bytes s.mem r.1 r.2 := fun r x =>
    List.map_congr_left fun k y => by rw [m r x k (List.mem_range.1 y)]
  have w : ∀ r ∈ c.rights.read, ∀ n, 8 * n ≤ r.2 → (List.range n).map (fun k => load s'.mem (r.1 + 8 * k) 8) =
      (List.range n).map fun k => load s.mem (r.1 + 8 * k) 8 := fun r x n z => List.map_congr_left fun k y => load_same fun j u => by
    have := List.mem_range.1 y
    rw [Nat.add_assoc]; exact m r (List.mem_cons_of_mem _ x) _ (by omega)
  refine ⟨e0 ▸ h.start, h.lens, ⟨(b (_, _) (List.mem_cons_of_mem _ List.mem_cons_self)).trans h.image.1, h.image.2⟩,
    (w (c.P.io, 24) (by simp [Call.rights]) 3 (Nat.le_refl _)).trans h.io,
    (List.map_congr_left fun r x => b r (by simp [Call.rights, x])).trans h.arrays,
    ⟨(List.map_congr_left fun r x => congrArg BitVec.toNat (e3 r (List.mem_append_right _ x))).trans h.regs.1,
      fun r x => (e3 r x).trans (h.regs.2 r x)⟩,
    ⟨h.stack.1, h.stack.2.1, (w (c.top + c.over, 8 * (c.args.length - c.T.args.length)) (by simp [Call.rights]) _ (Nat.le_refl _)).trans h.stack.2.2⟩,
    ?_, h.ranges, h.outside⟩
  rw [← h.back]
  cases p : c.T.link with
  | none => exact load_same fun k x => m (c.top, c.over) (by simp) k (by simpa [Call.over, p] using x)
  | some l => exact congrArg BitVec.toNat (e3 l (by simp [p]))

theorem layouts : ∀ {ε : Type} (B : Binary ε) code (H : Shell ε) start junk, H.Ok B code →
    (∀ e ins, (H.call B code e ins).Same (H.start e ins) (start e ins)) → Shell.Ok B code ⟨H.place, start, junk⟩ :=
  fun _ _ _ _ _ h k e ins a b => have r := ready_same (h e ins a b) (k e ins); { r with }
end MlDsa.Pins
