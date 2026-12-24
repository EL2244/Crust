import Proof.Join.ActsBases
/-! # The state at a call satisfies the precondition of the contract -/
namespace PQ.Join
open Isa Isa.Core Isa.X86
open Top hiding Place Area
open NistP.Edge (Ptr Cell encode decode)

theorem size_ins (g : Sig) (nD : Nat) : (g.ins nD).length = g.size := by
  simp only [Sig.size, Sig.ins, List.length_flatMap]
  refine congrArg _ (List.map_congr_left fun ⟨a, i⟩ _ => ?_)
  cases a <;> simp [Span.cells, List.length_flatMap]

theorem addr_eq {β : Nat → W} {b n : Nat} (h : β b = .ofNat 64 n) (o : Nat) : addr β b o = .ofNat 64 (n + o) := by
  rw [addr, h, BitVec.ofNat_add]

theorem parts_of {m : NistP.Edge.Mem} {q : Ptr} {j : Nat} (h : (pointerAt m q j).blk < m.size) {i : Nat} (hi : i < 8) :
    m.cell q.blk (q.off + 8 * j + i) = .part (.ptr (pointerAt m q j)) i := by
  unfold pointerAt at h ⊢
  split at h
  · rename_i t e
    have : m.read (plus q (8 * j)) 8 = (List.range 8).map (.part (.ptr t)) := by
      unfold decode at e
      split at e
      · split at e <;> cases e; simp [*]
      · simp at e
    simpa [NistP.Edge.Mem.read, hi, plus] using congrArg (·[i]?) this
  · exact (Nat.lt_irrefl _ h).elim

theorem holds_part {ρ : Frame} {m M b o v i} (h : ρ.Holds m M) (e : m.cell b o = .part v i) : M (.ofNat 64 (ρ.block b + o)) = byteOf [ρ.word v] i := by
  have := h b o; rwa [e] at this

/-- The item is where the frame puts it. -/
def Item.Tied (ρ : Frame) (β : Nat → W) (s : State) : Item → Prop
  | .reg l v => ∃ n < 2 ^ 64, v = .int n ∧ s.reg l = .ofNat 64 n
  | .span b q _ => β b = .ofNat 64 (ρ.block q.blk + q.off)

theorem fill_bytes {ρ : Frame} {β s m} {t : Item} (h : t.Tied ρ β s) (k : ρ.Holds m s.mem) {b} (f : Fill (t.cells m) b) :
    Fill (t.cells m) (t.bytes β s) := by
  cases t with
  | reg l v =>
    obtain ⟨n, lt, rfl, e⟩ := h
    simp only [Item.cells, Item.bytes, encode_word, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    exact ⟨by simp [cells], fun i hi => .inl (by simp [cells, hi])⟩
  | span c q x =>
    refine ⟨by simp [Item.cells, Item.bytes, spanCells, NistP.Edge.Mem.read], fun i hi => ?_⟩
    have lt : i < x.2 - x.1 := by simpa [Item.bytes] using hi
    have l : b.length = x.2 - x.1 := by simpa [Item.cells, spanCells, NistP.Edge.Mem.read] using f.1.symm
    have f := f.2 i (l ▸ lt)
    have k := k q.blk (q.off + x.1 + i)
    simp only [Item.cells, spanCells, read_get lt, plus, Option.some.injEq] at f ⊢
    refine f.imp_left fun f => ?_
    rw [f] at k ⊢
    simp only [Item.bytes, List.getElem_map, List.getElem_range, addr_eq h, Nat.add_assoc] at k ⊢
    rw [k]

namespace Scene
variable {ρ g k p m entry args s L} (h : Scene ρ g k p m entry args s L)
include h

local notation "nD" => p.data.length
local notation "β" => bases ρ g k p.data.length (events L)
local notation "rs" => Contract.all (Sig.contract g p.data.length entry) p

theorem good_span {r q x} (l : Listed g nD r) (b : nD < r.base) (lo : r.lo ≤ x.1) (ins : Inside r.hi x) : (Item.span r.base q x).Good rs := by
  obtain ⟨h1, h2, h3, h4⟩ := ins
  refine ⟨h3, h1, fun o _ _ => ⟨r, List.mem_append_right _ (l.mem b (by omega)), rfl, by omega, by omega⟩, h4.imp_right fun h4 r' hr o has => ?_⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨j, d, e, rfl⟩ := Sym.dataRegions_mem hr
    have := (List.getElem?_eq_some_iff.1 e).1; have := has.1; simp only at this; omega
  · cases l.one h.wise (listed hr) b has.1.symm; exact h4 ▸ has.2.2

theorem items {t} (ht : t ∈ inputs g nD m args) : t.1.Good rs ∧ t.1.Tied ρ β s := by
  obtain ⟨⟨⟨a, v⟩, i⟩, e, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨e, hv⟩ := List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 e)
  obtain ⟨v', A, x, -, z⟩ := h.fit.kind i a e
  cases hv.symm.trans x
  cases a <;> cases v <;> simp only [Param.areas, reduceCtorEq, List.not_mem_nil, List.mem_singleton, List.mem_append, List.mem_map, List.mem_range,
    Option.ite_none_right_eq_some] at ht z
  · subst ht; exact ⟨trivial, _, z.1, rfl, h.calls.args i _ hv⟩
  · obtain ⟨x, hx, rfl⟩ := ht
    obtain ⟨q, -, hq, -, -, c⟩ := h.pointer e (.inl ⟨_, _, _, _, rfl, rfl⟩)
    cases hv.symm.trans hq
    exact ⟨h.good_span (.buffer e) (by simp; omega) (Nat.zero_le _) (h.wise.buffer e x (by simp [hx])), c⟩
  rcases ht with ⟨x, hx, rfl⟩ | ⟨j, hj, rfl⟩
  · obtain ⟨q, -, hq, -, -, c⟩ := h.pointer e (.inr ⟨⟨_, _, _, _, _, rfl⟩, rfl⟩)
    cases hv.symm.trans hq
    exact ⟨h.good_span (.list e) (by simp; omega) (Nat.zero_le _) ((h.wise.pointers e).2.2.2.1 x hx), c⟩
  · obtain ⟨_, -, -, c⟩ := h.behind e hv hj
    exact ⟨h.good_span (.behind e hj) (by simp; omega) (Nat.le_refl _) (h.wise.pointers e).2.2.2.2, c⟩

local notation "ins" => List.map (fun t : Item × Bool => Item.bytes β s (Prod.fst t)) (inputs g nD m args)
local notation "x₀" => packed ins ++ (List.map (State.reg s) (Sig.saved g) ++ [Frame.ret ρ])

theorem fills {b} (f : Fills (g.inCells m args) b) : Fills (g.inCells m args) ins := by
  rw [← (h.fit.ins nD).2.2.2] at f ⊢
  refine ⟨by simp, fun i hi => ?_⟩
  have lt : i < (inputs g nD m args).length := by simpa using hi
  have f := f.2 i (by rw [← f.1]; simpa using lt)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some, List.getElem_map] at f ⊢
  exact fill_bytes (h.items (List.getElem_mem lt)).2 h.calls.holds f

theorem places_eq : ((inputs g nD m args).map (·.1)).flatMap Item.places = (g.ins nD).map (·.1) := by
  rw [← (h.fit.ins nD).1]; simp [List.flatMap_map, List.map_flatMap, Function.comp_def]

theorem good : ∀ t ∈ (inputs g nD m args).map (·.1), t.Good rs := fun _ ht => let ⟨_, a, b⟩ := List.mem_map.1 ht; b ▸ (h.items a).1

theorem size_eq : (packed ins).length = g.size := by
  have := size_packed (st := s) («β» := β) h.good
  rwa [h.places_eq, List.length_map, size_ins, List.map_map] at this

theorem saved_at {i : Nat} {l} (e : g.saved[i]? = some l) : (x₀).getD (g.size + i) 0 = s.reg l := by
  have := (List.getElem?_eq_some_iff.1 e).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h.size_eq]; omega), h.size_eq, List.getElem?_append_left (by simpa using this)]
  simp [e]

theorem ret_at : (x₀).getD (g.size + g.saved.length) 0 = ρ.ret := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h.size_eq]; omega), h.size_eq, List.getElem?_append_right (by simp)]
  simp

theorem cut_words : cut g.inSizes (g.words x₀) = ins := by
  have : g.words x₀ = packed ins ++ [] := by
    rw [Sig.words, ← h.size_eq, List.append_nil]
    exact List.ext_getElem (by simp) fun i _ h => by simp [List.getElem?_append_left h, List.getElem?_eq_getElem h]
  rw [this, ← (h.fit.ins nD).2.1]
  simpa only [List.map_map, Function.comp_def, length_bytes] using cut_packed ins []

theorem public_words : (g.contract nD entry).pub.map ((x₀).getD · 0) = packed (((ins).zip g.inPublic |>.filter (·.2)).map (·.1)) := by
  have := public_packed (a := []) (r := g.saved.map s.reg ++ [ρ.ret]) (st := s) («β» := β) fun t ht => (h.items ht).1
  rw [(h.fit.ins nD).1] at this
  rw [← (h.fit.ins nD).2.2.1, List.zip_map', List.filter_map, List.map_map]
  exact this

theorem pre : (g.contract nD entry).Pre ρ.env p β x₀ s := by
  have bs := h.base_stack.1
  refine ⟨h.calls.rip, fun j d e o lt => ?_, fun e he => ?_⟩
  · rw [addr, base_data (List.getElem?_eq_some_iff.1 e).1]; exact (h.calls.data j d e).2 o lt
  simp only [Sig.contract, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
  rcases he with ((((rfl | he) | he) | ⟨⟨⟨pl, b⟩, i⟩, he, rfl⟩) | he) | rfl
  · exact h.calls.sp.1.trans (by rw [bs, BitVec.sub_add_cancel])
  · simp only [Sig.control, List.mem_ite_nil_right, List.mem_singleton, Bool.and_eq_true, Bool.not_eq_true'] at he
    obtain ⟨⟨a, -⟩, rfl⟩ := he; exact h.calls.mxcsr a
  · obtain ⟨⟨a, i⟩, e, he⟩ := List.mem_flatMap.1 he
    have e : g.params[i]? = some a := List.mem_zipIdx_iff_getElem?.1 e
    cases a <;> simp only [List.not_mem_nil, List.mem_cons, List.mem_map, List.mem_range, or_false] at he
    · obtain ⟨v, A, x, -, z⟩ := h.fit.kind i _ e
      cases v <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some] at z
      subst he; exact z.1 ▸ h.calls.args i _ x
    · obtain ⟨q, -, hq, -, -, c⟩ := h.pointer e (.inl ⟨_, _, _, _, rfl, rfl⟩)
      subst he; exact (h.calls.args i _ hq).trans (by rw [c]; simp [Frame.word])
    obtain ⟨q, -, hq, -, -, c⟩ := h.pointer e (.inr ⟨⟨_, _, _, _, _, rfl⟩, rfl⟩)
    rcases he with rfl | ⟨j, hj, rfl⟩
    · exact (h.calls.args i _ hq).trans (by rw [c]; simp [Frame.word])
    · obtain ⟨A, a, b, d⟩ := h.behind e hq hj
      obtain ⟨-, z, k1, -⟩ := h.area a b
      refine ⟨_, rfl, fun r _ t lt _ => ?_⟩
      have := holds_part h.calls.holds (parts_of (q := plus q _) (Array.getElem?_eq_some_iff.1 k1).1 lt)
      have w := (h.wise.pointers e).2.1
      rw [addr_eq c, d, show ∀ w : W, w + 0 = w from BitVec.add_zero]
      refine Eq.trans (congrArg (fun n => s.mem (.ofNat 64 n)) ?_) this; simp only [plus]; omega
  · have := at_packed (st := s) («β» := β) (r := g.saved.map s.reg ++ [ρ.ret]) h.good i pl
      (by rw [h.places_eq, List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 he]; rfl)
    rw [List.map_map] at this
    cases pl with
    | reg l => exact this.symm
    | cell b k => exact ⟨_, rfl, this⟩
  · obtain ⟨⟨l, i⟩, e, rfl⟩ := List.mem_map.1 he
    exact (h.saved_at (List.mem_zipIdx_iff_getElem?.1 e)).symm
  · have lk := h.calls.link
    unfold Sig.link
    cases a : g.a64 <;> simp only [a, ite_true, Bool.false_eq_true, ite_false] at lk ⊢
    · refine ⟨_, h.ret_at.symm, fun r _ j lt _ => ?_⟩
      have := h.wise.stack.2
      rw [← lk, ← Abi.word_byte _ _ 8 0 j lt (by omega), addr, bs, show 8 * (g.stack / 8) + j = g.stack + (8 * 0 + j) by omega,
        BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    · exact lk.trans h.ret_at.symm

end Scene
end PQ.Join
