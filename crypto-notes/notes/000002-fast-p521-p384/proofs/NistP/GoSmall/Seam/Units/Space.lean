import NistP.GoSmall.Seam.Units.Core
import NistP.GoSmall.Seam.Met
import NistP.GoSmall.Trace.Link.Planes
import NistP.GoSmall.Trace.Link.Pairs
import NistP.GoSmall.Trace.Link.Trios
/-! # The space of a field for vector code -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link

def flatType : T := .ptr (.array 12 (.array 1032 (.int 64 false)))
def trioType : T := .ptr (.struct "trioSpace" (.cons (.array 186 (.int 64 false)) (.cons .void (.cons (.array 4 (.int 16 false)) (.cons (.array 4 (.int 64 false)) (.cons (.array 9 (.array 680 (.int 64 false))) .nil))))))

def inSpace (V : Vector) (i : ℕ) : Prop := i < V.aside ∨ V.first ≤ i ∧ i < V.size

/-- The object has the cells of the space where the units count them, and can be laid out with words and data behind it. -/
structure Spaced (V : Vector) (σ : ℕ → ℕ) (g : Given) : Prop where
  cells : ∃ l, l ≠ [] ∧ g = { content := .cells l, size := some (8 * V.size) }
  at' : ∀ i, inSpace V i → ∃ q ∈ g.runs, ∃ t < q.2.2, σ i = q.2.1 + t ∧ q.1 + 8 * t = 8 * i
  placed : ∀ gs : List Given, (∀ g' ∈ gs, (g'.unit = 8 ∨ g'.unit = 2) ∧ (g'.pointer → g'.data)) → ∃ N M pos base, Placed (g :: gs) N M pos base ∧ M ≤ 2 ^ 45 ∧
    (V.aside = 186 → base 0 + 186 < M ∧ ∀ i < N, pos i ≠ base 0 + 186)

theorem vast_cells {k : Call} (v : ¬ vast k) {a n} (m : .cells a n ∈ k.args) : a + n < 2 ^ 32 := by
  by_contra c
  exact v (List.any_eq_true.2 ⟨_, m, by simp; omega⟩)

theorem flat_space {V : Vector} {k : Call} {σ r} (a : V.aside = 0) (f : V.first = 0) (z : V.size = 12 * 1032) (st : V.stride = 1032) (v : ¬ vast k) (gr : grouped k) (e : V.space k.args = some (σ, r)) :
    ∃ g w, give true k flatType flatType k.args = some (g, r) ∧ Spaced V σ g ∧ k.args = .items 12 :: (List.range 12).map (fun j => .cells (w + 1032 * j) 1032) ++ r := by
  have x : ∃ w, k.args = .items 12 :: (List.range 12).map (fun j => .cells (w + 1032 * j) 1032) ++ r ∧ σ = (w + ·) := by
    simp only [Vector.space, a, f, z, st, if_true] at e
    split at e
    · rename_i c
      split at e; swap; · cases e
      split at e; swap; · cases e
      subst_vars; simp [grouped, c] at gr
    · split at e; swap; · cases e
      rename_i n w m q c
      split at e <;> cases e
      rename_i y
      refine ⟨w, ?_, funext fun i => by simp⟩
      rw [← List.take_append_drop 13 k.args, c]; congr 1
  obtain ⟨w, x, rfl⟩ := x
  have top := vast_cells v (a := w + 1032 * 11) (n := 1032) (by rw [x]; simp; exact .inl ⟨11, by omega, rfl⟩)
  refine ⟨{ content := .cells ((List.range 12).map fun j => (j * 8256, w + 1032 * j, 1032)), size := some (8 * V.size) }, w, by rw [x, z]; rfl, ⟨⟨_, by simp, rfl⟩, fun i hi => ?_, fun gs d => ?_⟩, x⟩
  · simp only [inSpace, a, f, z] at hi
    exact ⟨_, List.mem_map.2 ⟨i / 1032, List.mem_range.2 (by omega), rfl⟩, i % 1032, Nat.mod_lt _ (by omega), by dsimp only; omega, by dsimp only; omega⟩
  · have q := placed_flat (N := w + 12 * 1032) (gs := { content := .cells ((List.range 12).map fun j => (j * 8256, w + 1032 * j, 1032)), size := some (8 * V.size) } :: gs)
      (List.forall_mem_cons.2 ⟨by simp, fun g m => by have := (d g m).1; omega⟩) (List.forall_mem_cons.2 ⟨fun _ _ => ⟨w, by simp [z]; omega, ?_, fun c c1 c2 => ?_⟩, fun g m p n => absurd ((d g m).2 p) n⟩)
    · obtain ⟨base, p⟩ := q; exact ⟨_, _, _, _, p, by omega, by omega⟩
    · simp only [Given.runs, List.forall_mem_map, List.mem_range]; omega
    · simp only [z, Option.getD_some] at c2
      exact ⟨_, List.mem_map.2 ⟨(c - w) / 1032, List.mem_range.2 (by omega), rfl⟩, by dsimp only; omega, by dsimp only; omega⟩

theorem trio_space {V : Vector} {k : Call} {σ r} (a : V.aside = 186) (f : V.first = 192) (z : V.size = 192 + 9 * 680) (st : V.stride = 680) (v : ¬ vast k) (gr : grouped k) (e : V.space k.args = some (σ, r)) :
    ∃ g u w, give true k trioType trioType k.args = some (g, r) ∧ Spaced V σ g ∧ k.args = .cells u 186 :: .items 9 :: (List.range 9).map (fun j => .cells (w + 680 * j) 680) ++ r := by
  have x : ∃ u w, k.args = .cells u 186 :: .items 9 :: (List.range 9).map (fun j => .cells (w + 680 * j) 680) ++ r ∧ σ = fun i => if i < 192 then u + i else w + (i - 192) := by
    simp only [Vector.space, a, f, z, st] at e
    split at e; swap; · simp at e
    rename_i u n q c
    split at e; swap; · cases e
    split at e; swap; · cases e
    rename_i w _ _
    split at e <;> cases e
    rename_i y
    subst n
    exact ⟨u, w, by rw [c]; exact congrArg _ ((List.take_append_drop 10 _).symm.trans (by congr 1)), rfl⟩
  obtain ⟨u, w, x, rfl⟩ := x
  have top := vast_cells v (a := w + 680 * 8) (n := 680) (by rw [x]; simp; exact .inl ⟨8, by omega, rfl⟩)
  have low : u + 186 ≤ w := by simpa [grouped, x, List.range_succ] using gr
  refine ⟨{ content := .cells ((0, u, 186) :: (List.range 9).map fun j => (1536 + j * 5440, w + 680 * j, 680)), size := some (8 * V.size) }, u, w, by rw [x, z]; rfl, ⟨⟨_, by simp, rfl⟩, fun i hi => ?_, fun gs d => ?_⟩, x⟩
  · simp only [inSpace, a, f, z] at hi
    rcases hi with hi | hi
    · exact ⟨_, .head _, i, hi, if_pos (by omega), by simp⟩
    · exact ⟨_, .tail _ (List.mem_map.2 ⟨(i - 192) / 680, List.mem_range.2 (by omega), rfl⟩), (i - 192) % 680, Nat.mod_lt _ (by omega), by rw [if_neg (by omega)]; dsimp only; omega, by dsimp only; omega⟩
  · obtain ⟨pos, base, p, b0, free⟩ := placed_first (N := w + 9 * 680) (gs := gs) (g := { content := .cells ((0, u, 186) :: (List.range 9).map fun j => (1536 + j * 5440, w + 680 * j, 680)), size := some (8 * V.size) })
      (List.forall_mem_cons.2 ⟨by simp, fun g m => by have := (d g m).1; omega⟩) (by simp [Given.runs, z, List.range_succ]; omega) (by simp [Given.runs, List.range_succ]; omega) fun g m p n => absurd ((d g m).2 p) n
    refine ⟨_, _, _, _, p, by simp [z]; omega, fun _ => ⟨by simp [b0, z], b0 ▸ free 186 (by simp [Given.runs, List.range_succ])⟩⟩

end NistP.GoSmall.Seam
