import NistP.Small.Across.Names
import NistP.Small.Check.Taint
/-! # The premises of AnswersFrom, ForgetsFrom, PreparesFrom and MakesFrom on the first memory hold together -/
namespace NistP.Small.Across
variable [Paces]
open Isa NistP.Edge NistP.Edge.Sym

/-- STATUS: witness: for a program whose constants name no function of bad, and any words of the right number, some clean memory and arguments hold them. -/
theorem lies_clean {bad : String → Bool} (P : Program) (d0 : P.data.all (·.2.all fun | .val _ (.fn f) => !bad f | _ => true)) {u : Sum} {a b : ℕ} (ho : u.objs = [⟨8, 8 * a, false⟩, ⟨8, 8 * b, true⟩]) (hp : u.params = [.arr 0 true false, .arr 1 false true]) (x : List W) (l : x.length = a) :
    ∃ m args, Clean bad m ∧ P.Loaded m ∧ Sym.Ins m u.objs u.params args x ∧ (u.params.zip args).Pairwise (PairOk u) := by
  let n := P.data.length
  let A : Block := ⟨(cellsFor x).toArray, true, 8, none⟩
  let B : Block := ⟨.replicate (8 * b) .unset, true, 8, none⟩
  let m := Taint.laidOut P [A, B]
  have e0 : m[n]? = some A := by simp [m, n, Taint.laidOut]
  have e1 : m[n + 1]? = some B := by simp [m, n, Taint.laidOut]
  refine ⟨m, [.ptr ⟨n, 0, 8 * a, 0⟩, .ptr ⟨n + 1, 0, 8 * b, 0⟩], ?_, fun g d e => ?_, ?_, ?_⟩
  · intro k o v i e g hv
    subst hv
    have : ∃ z ∈ P.data.map (fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)) ++ [A, B], Cell.part (.fn g) i ∈ z.cells := by
      simp only [Mem.cell, m, Taint.laidOut, List.getElem?_toArray] at e
      generalize hz : (_ : List Block)[k]? = z at e
      rcases z with _ | z
      · cases e
      · refine ⟨z, List.mem_of_getElem? hz, ?_⟩
        simp only [Option.bind_some] at e
        generalize hc : z.cells[o]? = c at e
        rcases c with _ | c
        · cases e
        · exact e ▸ Array.mem_of_getElem? hc
    obtain ⟨z, hz, hc⟩ := this
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ⟨d, hd, rfl⟩ | rfl | rfl
    · obtain ⟨t, ht, hc⟩ := List.mem_flatMap.1 (List.mem_toArray.1 hc)
      have := List.all_eq_true.1 (List.all_eq_true.1 d0 d hd) t ht
      rcases t with ⟨n, v⟩ | n
      · rcases v with _ | _ | f | _ <;> simp only [Init.cells, encode] at hc <;> (try split at hc) <;> simp_all
      · simp [Init.cells] at hc
    · simp [A, cellsFor, bytes] at hc
    · simp [B] at hc
  · have lt := (List.getElem?_eq_some_iff.1 e).1
    simp only [m, Taint.laidOut, List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using lt), List.getElem?_map, e]; rfl
  · rw [ho, hp]
    refine ⟨_, _, x, [], rfl, rfl, ?_, nofun, nofun, by simp [Sym.width, l], fun i w e => ⟨w.isLt, fun t ht => ?_⟩, by simp, _, _, [], [], rfl, rfl, ?_, fun _ => ?_, fun _ => rfl, rfl, nofun, rfl, rfl⟩
    · simp [Mem.ok, e0, A, cellsFor_length, l, Block.aligned]
    · rw [← cellsFor_get x i w e t ht]
      simp [Mem.cell, e0, A, List.getD_eq_getElem?_getD]
    · simp [Mem.ok, e1, B, Block.aligned]
    · simp [Mem.opened, e1, B]
  · rw [hp]
    refine .cons (fun z hz => ?_) (.cons nofun .nil)
    obtain rfl := List.mem_singleton.1 hz
    rintro i r w j r' w' p q h h' ⟨⟩ ⟨⟩ - -
    exact ⟨nofun, fun _ _ _ => by simp [Ptr.apart]⟩

end NistP.Small.Across
