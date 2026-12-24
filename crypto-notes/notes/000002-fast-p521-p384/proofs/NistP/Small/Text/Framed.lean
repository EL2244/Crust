import NistP.Small.Text.Composed
/-! # What the shim builds in, against what the calls of the assembly are shown to do -/
namespace NistP.Small.Text
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option Elab.async false

/-- The cells that the shim leaves as they were -/
def shimKept (free : List ℕ) (r : Run) : List ℕ := r.keeps ++ if r.secret then [] else 119 :: (r.consts.map (·.1)).filter (!free.contains ·)

/-- Only the programs on secrets have an output, and the shim keeps no cell across them; no run is given, asked for or yields the last word of the memory; PACE is a constant. -/
def framed (D : Dump) : Bool := D.numbers.all fun i => let r := D.runOf i
  (r.out == 0 || r.secret && i < 100) && (!(r.secret && i < 100) || r.keeps.isEmpty) && (r.secret || i < 100) &&
    (r.memIn ++ r.memOut ++ r.consts.map (·.1)).all (· < memoryWords - 1) && (r.consts.map (·.1)).contains 119

/-- STATUS: in all fields over the assembly, a run with an output is one for which Performs demands ValidOver, so that the output may lie on the inputs. -/
theorem all_framed : ∀ D ∈ [Dumps.ifma384, Dumps.ifma521, Dumps.ifma128384, Dumps.ifma128521, Dumps.mulx384, Dumps.mulx521, Dumps.avx2384, Dumps.avx2521, Dumps.neon384, Dumps.neon521, Dumps.sve384, Dumps.sve521, Dumps.words384], framed D = true :=
  fun D h => List.all_eq_true.1 (show List.all _ framed by kernel_decide) D h

theorem over_of {D : Dump} (c : framed D) {env p A} {g : Call} {i f} (hi : i ∈ D.numbers) (e : g.secret = (D.runOf i).secret) (o : (D.runOf i).out ≠ 0) (h : Performs env p A g i f) :
    ∃ c, ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c := by
  have := List.all_eq_true.1 c i hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨c, v | v, a, b, -⟩ := h
  · exact ⟨c, v, a, b⟩
  · exact absurd (e ▸ this.1.1.1.1.resolve_left o) v.2

/-- STATUS: the cells that the shim keeps are among those that the call is shown to keep (Call.returns, Call.unwritten). -/
theorem kept_x86 (f) (r : Run) (p : (r.consts.map (·.1)).contains 119) : let g := X86.call X86.machine (X86.field f) r
    ∀ k ∈ shimKept (if (X86.field f).ifma then [109, 129] else [109, 119, 129]) r, k ∈ g.keeps ++ g.consts.map (·.1) := by
  simp only [shimKept, X86.call, List.contains_iff_mem, List.mem_map] at p ⊢
  obtain ⟨e, he, e9⟩ := p
  cases (X86.field f).ifma <;> cases r.secret <;> simp <;> grind

/-- STATUS: the same on AArch64. -/
theorem kept_a64 (F) (r : Run) : let g := A64.call A64.machine F r
    ∀ k ∈ shimKept [109, 119] r, k ∈ g.keeps ++ g.consts.map (·.1) := by
  simp only [shimKept, A64.call, A64.unasked]
  cases r.secret <;> cases r.asksChoice <;> simp <;> grind

end NistP.Small.Text
