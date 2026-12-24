import NistP.GoSmall.Seam.Both
/-! # Elements in words -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem give_put {k : Call} {t n m r} (a : k.name ∈ ["element384.put", "element521.put"]) (l : m ≤ n) : give false k (.ptr (.array m (.int 64 false))) (.slice (.int 64 false)) (.cells t n :: r) = some (cellsAt t m, r) :=
  (if_pos (.inr ⟨a, show m * 8 ≤ 8 * n by omega⟩)).trans (by simp [cellsAt, T.bytes, Nat.mul_comm])

theorem cross_put {x t n step f} (hs : step = 1 ∨ step = 4) : Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "put", [.cell x, .cells t n, .int (.ofNat step)], f, 0⟩
    ⟨.put step, [.cells (Link.span x F.words), .cells (Link.span t (step * (F.words - 1) + 1))], [Link.span t (step * (F.words - 1) + 1)], 0, []⟩ := by
  have act := texts_act (arm := arm) h (.put step)
  have w : 0 < F.words := by have := words_pos h; omega
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => s!"put{F.name}_{step}") none (p := {}) (fun _ => [cellsAt x F.words, cellsAt t (step * (F.words - 1) + 1)]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [cellsAt]) (by simp [cellsAt, Given.runs]), by simp [cellsAt, Given.length]⟩) fun R Q sh known a ι ν s e _ _ => ?_
  have fit : step * (F.words - 1) < n ∧ (x + F.words ≤ t ∨ t + n ≤ x) := by replace e : F.act known _ = _ := e; both h <;> act_at e <;> exact e.1.2
  refine ⟨?_, by simp [Sized, cellsAt, Given.data], ?_⟩
  · have g1 (r) : give false ⟨"element" ++ F.name ++ "." ++ "put", [.cell x, .cells t n, .int (.ofNat step)], f, 0⟩ (.ptr (.array F.words (.int 64 false))) (.ptr (.array F.words (.int 64 false))) (.cell x :: r) = some (cellsAt x F.words, r) := by
      both h <;> kernel_rfl
    have g2 (r) := give_put (k := ⟨"element" ++ F.name ++ "." ++ "put", [.cell x, .cells t n, .int (.ofNat step)], f, 0⟩) (t := t) (r := r) (by both h <;> simp [forms384, forms521]) (Nat.succ_le_of_lt fit.1)
    simp only [Int.ofNat_eq_natCast] at g1 g2
    have go (d) (f1 : (pkg arm).funcs.find? (·.name == s!"put{F.name}_{step}") = some d) (f2 : (d.body != .none) = true)
        (f3 : site (pkg arm) d none ("element" ++ F.name ++ "." ++ "put") = some ⟨[.ptr (.array F.words (.int 64 false)), .ptr (.array (step * (F.words - 1) + 1) (.int 64 false))], [.param 0 (.ptr (.array F.words (.int 64 false))), .param 1 (.slice (.int 64 false)), .num step], none, false, false⟩) :=
      Bound.split (curve := F.name) (p := {}) (k := ⟨"element" ++ F.name ++ "." ++ "put", [.cell x, .cells t n, .int (.ofNat step)], f, 0⟩) (g := [(0, cellsAt x F.words), (1, cellsAt t (step * (F.words - 1) + 1))]) d f1 f2 f3 ⟨rfl, rfl⟩
        (by simp [hand, g1, g2, fixed, List.zipIdx_cons]) rfl rfl rfl rfl rfl rfl rfl
    refine go (((pkg arm).funcs.find? (·.name == s!"put{F.name}_{step}")).getD ⟨"", [], [], [], false, .none⟩) ?_ ?_ ?_ <;> both h <;> rcases hs with rfl | rfl <;> cases arm <;> kernel_rfl
  refine ⟨_, _, fun _ => (Link.span x F.words).map s.mem ++ (Link.span t (step * (F.words - 1) + 1)).map s.mem, fun o => o 1, Link.span t (step * (F.words - 1) + 1), by simp [cellsAt],
    fun X _ _ => ⟨_, by simp [fn, key], rfl, .on (act (.elements, fn s!"put{F.name}_{step}" [.i F.words, .x (step * (F.words - 1) + 1)], fun _ => True) (by simp [texts, hs])) X, by matched', fun z => by simp [fn, inputs, width, input_cells, List.zipIdx_cons],
    fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun u _ o v r c => ⟨[], ?_, fun a _ => by simpa using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, Given.named, List.zipIdx_cons]⟩⟩
  simp only [] at r
  rw [c.cells 1 _ t _ rfl rfl rfl rfl] at r
  simpa [Rel.holds, In.read] using r

end NistP.GoSmall.Seam
