import NistP.GoSmall.Seam.Cross
/-! # woven -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool} {P0 : Edge.Program} (prog : ∃ v c, P0 = (pkg arm).program v c) {k : Trace.Call} {p : Prim} (prim : F.prims.lookup k.name = some p)
include prog prim

/-- The twelve rows of the space in a `pairs`. -/
def rows (w : ℕ) : List (ℕ × ℕ × ℕ) := (List.range 12).map fun j => (8256 * j, w + 1032 * j, 1032)
def spaceAt (w : ℕ) : Given := { content := .cells (rows w), size := some (8 * (12 * 1032 + 401)) }
def wovenAt (a n f : ℕ) : Given := { content := .cells [(0, a, n)], size := some (8 * n), back := some (f, .table) }

omit prog prim in
theorem input_space (mem env z w) : ((spaceAt w).input mem env z (12 * 1032 + 401)).take (12 * 1032) = (List.range (12 * 1032)).map fun i => mem (w + i) := by
  simp only [Given.input, spaceAt, ← List.map_take, List.take_range, show min (12 * 1032) (12 * 1032 + 401) = 12 * 1032 from rfl]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.1 ht
  split
  · rename_i r e
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
    have := List.find?_some e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    congr 1; omega
  · rename_i e
    have := List.find?_eq_none.1 e _ (List.mem_map.2 ⟨t / 1032, List.mem_range.2 (by omega), rfl⟩)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    omega

theorem weave_by {name st w a n x y o} {σ : ℕ → ℕ} (act : ActsOn P0 (wovenSum F.name (F.vec.planes, x, y, o)) (fun _ => True) (Weaves F.vec x y o)) (nm : (wovenSum F.name (F.vec.planes, x, y, o)).name = key name st [])
    (hn : n = 2 * F.vec.planes * o.length) (n0 : 0 < n) (size : F.vec.size = 12 * 1032) (hσ : ∀ i, σ i = w + i) (ap : a + n ≤ w ∨ w + 12 * 1032 ≤ a) (c : k.count = 1)
    (bd : Bound F.name (pkg arm) name st p k [spaceAt w, wovenAt a n k.first] none) :
    Crosses h lanes (target arm b) k ⟨.weave x y o, [.cells ((List.range F.vec.size).map σ)], [], n, Link.span a n⟩ := by
  have row {q} (hq : q ∈ rows w) : ∃ j < 12, q = (8256 * j, w + 1032 * j, 1032) := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq; exact ⟨j, List.mem_range.1 hj, rfl⟩
  refine crosses_via (pkg_mem arm b) prog (pkg_serving ..) (fun _ => name) st (fun _ => [spaceAt w, wovenAt a n k.first]) none prim
    (fun _ _ => ⟨?_, by simp [spaceAt, wovenAt, Given.length]⟩) fun R Q sh known _ ι ν s _ _ _ => ⟨bd, by simp [Sized, spaceAt, wovenAt, Given.data], ?_⟩
  · obtain ⟨pos, base, pl, -⟩ := placed_first (g := spaceAt w) (gs := [wovenAt a n k.first]) (N := w + 12 * 1032 + a + n) (by simp [spaceAt, wovenAt])
      (fun q hq => by obtain ⟨j, hj, rfl⟩ := row hq; simp only [spaceAt, Option.getD_some]; omega)
      (List.pairwise_map.2 (List.pairwise_lt_range.imp fun _ => by simp only; omega))
      (fun g hg _ _ => by
        obtain rfl := List.mem_singleton.1 hg
        refine ⟨⟨a, Given.flat_one rfl rfl (by omega)⟩, fun q hq r hr => ?_⟩
        obtain ⟨j, hj, rfl⟩ := row hq
        obtain rfl := List.mem_singleton.1 hr
        simp only; omega)
    exact ⟨_, _, _, _, pl⟩
  refine ⟨_, _, fun z => (spaceAt w).input s.mem s.env (z 0) (12 * 1032 + 401), fun o => o 1, Link.span a n, by simp [spaceAt, wovenAt], fun X _ _ => ⟨_, nm, rfl, .on act X, ⟨rfl, by simp [spaceAt, wovenAt], ?_, ?_⟩,
    fun z => by simp only [wovenSum, List.zipIdx_cons, List.zipIdx_nil, List.zip_cons_cons, List.zip_nil_right, inputs, if_true, Bool.false_eq_true, if_false, List.append_nil, width, List.getD_cons_zero, Nat.mul_div_cancel_left _ (show 0 < 8 by decide)],
    fun o => by simp [wovenSum, outputs, List.zipIdx_cons], by simp [wovenSum, changed, wovenAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun t z u _ r e => ⟨[u 1], ⟨((spaceAt w).input s.mem s.env (z 0) (12 * 1032 + 401)).drop (12 * 1032), ?_⟩, fun a j _ => e.rest a j, c.symm, fun j hj => ?_, fun i hi => ?_⟩⟩
  · simp only [wovenSum, List.zipIdx_cons, List.zipIdx_nil, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, ← hn]
    refine ⟨⟨rfl, _, rfl, rfl, by decide, by decide, by decide, by decide, rfl, (Nat.zero_add _).le, nofun, nofun, fun _ => ⟨rfl, rfl, fun q hq => ?_⟩⟩,
      ⟨rfl, _, rfl, rfl, by simp only; omega, (by decide : 0 < 8), le_rfl, by simp, rfl, by simp [wovenAt, Given.bytes], fun _ => ⟨rfl, rfl, rfl, a, n, rfl, rfl⟩, fun _ => .inl rfl, nofun⟩, nofun⟩
    obtain ⟨j, -, rfl⟩ := row hq; simp only; omega
  · simp only [wovenSum, List.zipIdx_cons, List.zipIdx_nil, List.zip_cons_cons, List.zip_nil_right, List.pairwise_pair]
    refine fun _ _ _ _ _ _ => .inl (.inl (.inr ⟨a, n, rfl, rfl, .inr ⟨List.cons_ne_nil _ _, fun q hq => ?_⟩⟩))
    obtain ⟨j, hj, rfl⟩ := row hq; simp only; omega
  · have : ([In.cells ((List.range F.vec.size).map σ)].map (·.read s.mem s.env)).flatten = ((spaceAt w).input s.mem s.env (z 0) (12 * 1032 + 401)).take (12 * 1032) := by
      rw [input_space, size]; simp [In.read, hσ]
    simp only [this, List.take_append_drop]
    simpa using r
  · obtain rfl : j = 0 := by simpa using hj
    exact ⟨by simpa [wovenAt, Given.bytes] using e.length 1 _ rfl, by simp [e.env, spaceAt, wovenAt, Given.named, Rel.data, List.zipIdx_cons]⟩
  · simp [e.env, spaceAt, wovenAt, Given.named, List.zipIdx_cons, List.lookup, show (i == k.first) = false by simp [c] at hi ⊢; omega]

end NistP.GoSmall.Seam
