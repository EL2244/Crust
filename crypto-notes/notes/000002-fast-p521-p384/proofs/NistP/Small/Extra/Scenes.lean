import NistP.Small.Extra.Crossed
/-! # The premises on the objects of fastp_decompress can be met -/
namespace NistP.Small.Extra
open Isa (W)
open NistP.Edge NistP.Edge.Sym Across

def held (l : List W) : Block := ⟨((l.map (·.toNat)).flatMap fun w => bytes (le 8 w)).toArray, true, 8, none⟩
def spelt' (b : Bytes) : Block := ⟨(bytes b).toArray, true, 1, none⟩
def plainData (P : Program) : Bool := P.data.all fun d => d.2.all fun | .val _ (.fn g) => !own g | _ => true
def filled (more : ℕ) : List Lay → List ℕ
  | [] => .replicate (curveWords + more) 0
  | e :: r => let t := filled more r; t.take e.place ++ (e.words ++ t.drop (e.place + e.words.length))
def agree (more : ℕ) (l : List Lay) : Bool := let t := filled more l; t.length == curveWords + more && l.all fun e => e.words.isPrefixOf (t.drop e.place)

theorem laid_met {more l} (h : agree more l = true) : ∃ xc xe : List W, xc.length = curveWords ∧ xe.length = more ∧ Laid l xc xe := by
  simp only [agree, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isPrefixOf_iff_prefix] at h
  refine ⟨((filled more l).map (.ofNat 64)).take curveWords, ((filled more l).map (.ofNat 64)).drop curveWords, by simp [h.1], by simp [h.1], fun e he j hj => ?_⟩
  obtain ⟨r, q⟩ := h.2 e he
  have : (filled more l)[e.place + j]? = e.words[j]? := by rw [← List.getElem?_drop, ← q, List.getElem?_append_left hj]
  rw [List.take_append_drop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, show curveWords * (e.x - 1) + e.at' + j = e.place + j from rfl, this, List.getElem?_eq_getElem hj]; rfl

theorem held_stored {m : Mem} {b l} (h : m[b]? = some (held l)) : Stored m ⟨b, 0, 8 * l.length, 0⟩ l.length l := by
  obtain ⟨n, c⟩ := words_cell (l.map (·.toNat))
  rw [List.length_map] at n c
  refine ⟨by simp [Mem.room, Mem.ok, h, held, Block.aligned, n], rfl, fun i w e => ⟨w.isLt, fun k hk => ?_⟩⟩
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have := c (8 * i + k) (by omega)
  rw [show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega] at this
  simp only [Mem.cell, h, held, Option.bind_some, List.getElem?_toArray, Nat.zero_add, this]
  simp [List.getD_eq_getElem?_getD, li]

theorem spelt_lies {m : Mem} {k b} (h : m[k]? = some (spelt' b)) : m.room ⟨k, 0, b.length, 0⟩ b.length 1 = true ∧ Lies m ⟨k, 0, b.length, 0⟩ b :=
  ⟨by simp [Mem.room, Mem.ok, h, spelt', Block.aligned, bytes, Nat.mod_one], fun i l => by simp [Mem.cell, h, spelt', bytes, l]⟩

/-- STATUS: witness: for all words of curve and extra, all inputs and all sizes of the output there are such objects. -/
theorem scene_met {P : Program} (p : plainData P = true) (xc xe : List W) (hc : xc.length = curveWords) (n : ℕ) (input : Bytes) :
    ∃ m c e w o i, Clean own m ∧ Scene P m c e w o i xc xe n input := by
  let d := P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)
  let l := [held xc, held xe, held (.replicate workWords 0), spelt' (.replicate n 0), spelt' input]
  have at' (j) : (d ++ l).toArray[d.length + j]? = l[j]? := by simp [List.getElem?_append_right]
  have sc := held_stored (at' 0); have se := held_stored (at' 1); have sw := held_stored (at' 2); have so := spelt_lies (at' 3); have si := spelt_lies (at' 4)
  rw [hc] at sc; rw [List.length_replicate] at sw so
  refine ⟨(d ++ l).toArray, _, _, _, _, _, fun b o v i e g q => ?_, fun g x e => ?_, sc, se, ⟨rfl, by simp, _, sw⟩, ⟨so.1, _, by simp, so.2⟩, ⟨((Mem.room_iff ..).1 si.1).1, si.2⟩, by simp [Ptr.apart]⟩
  · subst q
    simp only [Mem.cell, Option.getD_eq_iff, Option.bind_eq_some_iff, reduceCtorEq, and_false, or_false, List.getElem?_toArray] at e
    obtain ⟨B, hB, e⟩ := e
    have e := Array.mem_of_getElem? e
    rcases List.mem_append.1 (List.mem_of_getElem? hB) with a | a
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 a
      simp only [List.mem_toArray, List.mem_flatMap] at e
      obtain ⟨y, hy, e⟩ := e
      have := List.all_eq_true.1 (List.all_eq_true.1 p x hx) y hy
      rcases y with ⟨k, v⟩ | k
      · cases v <;> simp only [Init.cells, encode] at e <;> (try split at e) <;> simp_all
      · simp [Init.cells] at e
    · simp only [l, List.mem_cons, List.not_mem_nil, or_false] at a
      rcases a with rfl | rfl | rfl | rfl | rfl <;> simp [held, spelt', bytes] at e
  · have := (List.getElem?_eq_some_iff.1 e).1
    rw [List.getElem?_toArray, List.getElem?_append_left (by simpa [d] using this), List.getElem?_map, e]; rfl

theorem met {P : Program} {more l} (h : (plainData P && agree more l) = true) (n : ℕ) (input : Bytes) :
    ∃ m c e w o i xc xe, Clean own m ∧ xe.length = more ∧ Laid l xc xe ∧ Scene P m c e w o i xc xe n input :=
  let ⟨p, a⟩ := Bool.and_eq_true_iff.1 h
  let ⟨xc, xe, a, b, c⟩ := laid_met a
  let ⟨m, _, _, _, _, _, k, s⟩ := scene_met p xc xe a n input
  ⟨m, _, _, _, _, _, xc, xe, k, b, c, s⟩

end NistP.Small.Extra
