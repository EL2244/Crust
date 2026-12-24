import NistP.GoSmall.Seam.Both
/-! # Elements in words -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem cross_scan {z t off len i f} (l4 : len % (4 * F.words) = 0) (m : len / F.words ∈ Elements.secretSizes F.name) :
    Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "scan", [.cell z, .tab t off len, .dat i], f, 0⟩ ⟨.scan (len / F.words), [.table t off len, .word (.dat i)], [Link.span z F.words], 0, []⟩ := by
  have act := texts_act (arm := arm) h (.scan (len / F.words))
  have w : 0 < F.words := by have := words_pos h; omega
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero l4
  rw [show 4 * F.words * q = 4 * q * F.words by ring] at *
  rw [Nat.mul_div_cancel _ w] at *
  have q0 : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | x; (both h <;> simp [forms384, forms521, Elements.secretSizes] at m); exact x
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => s!"scan{F.name}_{4 * q}") none (p := {}) (fun _ => [cellsAt z F.words, tableAt t off, wordOf 64 (.dat i)]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, tableAt, wordOf]) (by simp [cellsAt, tableAt, wordOf, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, tableAt, wordOf, Given.length]⟩) fun R Q sh known a ι ν s e _ pre =>
      ⟨.of (n := f + 0) ?_ rfl, by simp [Sized, cellsAt, tableAt, wordOf, Given.data, Given.pointer, Given.bytes, Given.length], ?_⟩
  · generalize 4 * q = n at m
    both h <;> simp only [forms384, forms521, Elements.secretSizes, List.mem_cons, List.not_mem_nil, or_false] at m <;> casesm* _ ∨ _ <;> subst m <;> cases arm <;> kernel_rfl
  have len : off + 4 * q * F.words ≤ (s.env t).asTable.length := by
    simp only [Rel.pre, List.map, In.read, List.flatten_cons, List.flatten_nil, List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil, show (4 * q + 3) / 4 * 4 = 4 * q by omega] at pre
    have := Nat.mul_pos (show 0 < 4 * q by omega) w
    omega
  have := Nat.mul_pos (show 0 < 4 * q by omega) w
  refine ⟨_, _, fun _ => ((s.env t).asTable.drop off).take (4 * q * F.words) ++ [.ofNat 64 (value s.env (.dat i)).number], fun o => o 0, Link.span z F.words, by simp [cellsAt, tableAt, wordOf],
    fun X _ _ => ⟨_, by simp [fn, key], rfl, .on (act (.elements, fn s!"scan{F.name}_{4 * q}" [.o F.words, .i (4 * q * F.words), .w], fun _ => True) (by simp [texts, m])) X,
      by have := word_lt s.env (.dat i); simp only [wordOf, tableAt] at this ⊢; matched', fun z => ?_,
    fun o => by simp [fn, outputs, List.zipIdx_cons], by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => trivial,
    fun u _ o v r c => ⟨[], ?_, fun a _ => by simpa using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, tableAt, wordOf, Given.named, List.zipIdx_cons]⟩⟩
  · simp [fn, inputs, width, input_table, List.zipIdx_cons]; simp [Given.input, wordOf, Given.word, ofNat_mod]
  · simp only [] at r
    rw [c.cells 0 _ z F.words rfl rfl rfl rfl] at r
    simpa [Rel.holds, In.read] using r

end NistP.GoSmall.Seam
