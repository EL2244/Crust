import NistP.GoSmall.Seam.Both
/-! # Elements in words -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Trace.Link.Tie Edge.Sym
variable {F : Forms} {C : Curve} (h : Pair C F) {lanes arm b : Bool}

theorem cross_pick {x y t len d f} (l2 : len % (2 * F.words) = 0) (m : len / (2 * F.words) ∈ Elements.publicSizes F.name) (hd : d matches .dat _ | .const _ | .int (.ofNat _)) (sd : Link.small d) :
    Crosses h lanes (target arm b) ⟨"element" ++ F.name ++ "." ++ "pick", [.cell x, .cell y, .tab t 0 len, d], f, 0⟩ ⟨.pick (len / (2 * F.words)), [.table t 0 len, .word d], [Link.span x F.words, Link.span y F.words], 0, []⟩ := by
  have act := texts_act (arm := arm) h (.pick (len / (2 * F.words)))
  have w : 0 < F.words := by have := words_pos h; omega
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero l2
  rw [Nat.mul_div_cancel_left _ (by omega)] at *
  rw [show 2 * F.words * q = 2 * q * F.words by ring] at *
  have q0 : 0 < q ∧ q ≤ 512 := by both h <;> simp only [forms384, forms521, Elements.publicSizes, List.mem_cons, List.not_mem_nil, or_false] at m <;> omega
  refine crosses_via (pkg_mem arm b) (text_prog arm .elements) (pkg_serving ..) (fun _ => s!"pick{F.name}_{q}") none (p := {}) (fun _ => [cellsAt x F.words, cellsAt y F.words, tableAt t 0, wordOf 16 d]) none (by both h <;> kernel_rfl)
    (fun _ _ => ⟨placed_runs (by simp [cellsAt, tableAt, wordOf]) (by simp [cellsAt, tableAt, wordOf, Given.runs, Given.data, Given.pointer]), by simp [cellsAt, tableAt, wordOf, Given.length]⟩) fun R Q sh known a ι ν s e _ pre =>
      ⟨.of (n := f + 0) ?_ rfl, by simp [Sized, cellsAt, tableAt, wordOf, Given.data, Given.pointer, Given.bytes, Given.length], ?_⟩
  · both h <;> simp only [forms384, forms521, Elements.publicSizes, List.mem_cons, List.not_mem_nil, or_false] at m <;> casesm* _ ∨ _ <;> subst m <;> cases arm <;> cases d <;> first | cases hd; done | kernel_rfl
  have fit : x + F.words ≤ y ∨ y + F.words ≤ x := by replace e : F.act known _ = _ := e; both h <;> act_at e <;> exact e.1
  have pre' : Digit F.words q (((s.env t).asTable.drop 0).take (2 * q * F.words) ++ [.ofNat 64 (value s.env d).number]) := by simpa [Rel.pre, In.read] using pre
  have len : 2 * q * F.words ≤ (s.env t).asTable.length := by
    have := pre'.1
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil, show 2 * F.words * q = 2 * q * F.words by ring] at this
    omega
  have digit : BitVec.ofNat 64 ((wordOf 16 d).word s.env) = .ofNat 64 (value s.env d).number := by
    have := pre'.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; exact .inl (by rw [show 2 * F.words * q = 2 * q * F.words by ring]))] at this
    rw [show 2 * F.words * q - _ = 0 by simp only [List.length_take, List.length_drop, show 2 * F.words * q = 2 * q * F.words by ring]; omega] at this
    simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.toNat_ofNat] at this
    refine BitVec.eq_of_toNat_eq ?_
    rcases d with (_ | _) | _ | _ | _ | _ | _ | _ <;> first | cases hd; done | (simp only [wordOf, Given.word, value, Data.number, BitVec.toNat_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast] at this ⊢; omega)
  have := Nat.mul_pos (show 0 < 2 * q by omega) w
  have lt : (wordOf 16 d).word s.env < 2 ^ 64 := (Nat.mod_lt _ (by decide)).trans (by decide)
  refine ⟨_, _, fun _ => ((s.env t).asTable.drop 0).take (2 * q * F.words) ++ [.ofNat 64 (value s.env d).number], fun o => o 0 ++ o 1, Link.span x F.words ++ Link.span y F.words, by simp [cellsAt, tableAt, wordOf],
    fun X _ _ => ⟨_, by simp [fn, key], rfl, .on (act (.elements, fn s!"pick{F.name}_{q}" [.o F.words, .o F.words, .i (2 * q * F.words), .w], Digit F.words q) (by simp [texts, m])) X,
      by simp only [wordOf, tableAt] at lt ⊢; generalize 2 * q * F.words = n at *; generalize F.words = m at *; refine ⟨rfl, by simp [cellsAt], ?_, ?_⟩ <;> simp [One, Two, Sep, Through, fn, cellsAt, Given.pointer, Given.data, Given.runs, Given.bytes, Given.elements, List.zipIdx_cons, -Prod.forall] <;> omega, fun z => ?_,
    fun o => by simp [fn, outputs, List.zipIdx_cons], fun _ => by simp [fn, changed, cellsAt, Given.runs, List.zipIdx_cons]⟩, fun _ => pre',
    fun u _ o v r c => ⟨[], ?_, fun a _ => by simpa using c.rest a, rfl, nofun, fun i _ => by simp [c.env, cellsAt, tableAt, wordOf, Given.named, List.zipIdx_cons]⟩⟩
  · simp [fn, inputs, width, input_table, List.zipIdx_cons, ← digit]; simp [Given.input, wordOf]
  · simp only [] at r
    rw [c.cells 0 _ x F.words rfl rfl rfl rfl, c.cells 1 _ y F.words rfl rfl rfl rfl] at r
    simpa [Rel.holds, In.read] using r

end NistP.GoSmall.Seam
