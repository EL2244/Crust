import Proof.Join.ActsPre
/-! # The state after the return, read as a memory of C -/
namespace PQ.Join
open Isa Isa.Core Isa.X86
open Top hiding Place Area
open NistP.Edge (Ptr Cell encode)

open Classical in
/-- The memory `m` with the bytes of the machine at the locations `S`. -/
noncomputable def patch (ρ : Frame) (m : NistP.Edge.Mem) (S : Nat → Nat → Prop) (M : Mem) : NistP.Edge.Mem :=
  m.mapIdx fun b x => { x with cells := x.cells.mapIdx fun o c => if S b o then .byte ⟨M (.ofNat 64 (ρ.block b + o))⟩ else c }

theorem form_patch (ρ m S M b) : form (patch ρ m S M) b = form m b := by
  simp only [form, patch, Array.getElem?_mapIdx]; cases m[b]? <;> simp

open Classical in
theorem cell_patch (ρ m S M b o) : (patch ρ m S M).cell b o =
    if S b o ∧ o < m.extent b then .byte ⟨M (.ofNat 64 (ρ.block b + o))⟩ else m.cell b o := by
  rcases e : m[b]? with _ | x
  · simp [NistP.Edge.Mem.cell, NistP.Edge.Mem.extent, patch, e]
  · by_cases o < x.cells.size <;> by_cases S b o <;> simp [NistP.Edge.Mem.cell, NistP.Edge.Mem.extent, patch, *]

theorem post_cell {g : Sig} {nD entry b k v} (h : (Place.cell b k, v) ∈ (g.contract nD entry).post) : b = nD ∨ ∃ (i : Nat) (n a l o j pub x : _),
    g.params[i]? = some (.buffer n a l o j pub) ∧ x ∈ o ++ j ∧ b = nD + 1 + i ∧ x.1 / 8 ≤ k ∧ k < (x.2 + 7) / 8 := by
  have span {x : Span} {c} (h : Place.cell b k ∈ x.cells c) : b = c ∧ x.1 / 8 ≤ k ∧ k < (x.2 + 7) / 8 := by
    simp only [Span.cells, List.mem_map, List.mem_range'_1, Place.cell.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h; omega
  simp only [Sig.contract, Sig.rest, Sig.control, Sig.kept, Sig.junk, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq, reduceCtorEq, false_and,
    and_false, exists_false, false_or, or_false, List.mem_ite_nil_right, List.not_mem_nil, List.mem_flatMap] at h
  rcases h with ⟨⟨_, _⟩, h, rfl, -⟩ | ⟨_, h | ⟨⟨a, i⟩, e, h⟩, rfl, -⟩
  · have h := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h)
    simp only [Sig.outs, List.mem_append, List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq, and_false, or_false] at h
    obtain ⟨⟨a, i⟩, e, h⟩ := h
    cases a <;> simp only [List.not_mem_nil, List.mem_flatMap] at h
    obtain ⟨x, hx, h⟩ := h
    exact .inr ⟨i, _, _, _, _, _, _, x, List.mem_zipIdx_iff_getElem?.1 e, List.mem_append_left _ hx, span h⟩
  · exact .inl (span h).1
  · cases a <;> simp only [List.not_mem_nil, List.mem_flatMap] at h
    obtain ⟨x, hx, h⟩ := h
    exact .inr ⟨i, _, _, _, _, _, _, x, List.mem_zipIdx_iff_getElem?.1 e, List.mem_append_right _ hx, span h⟩

theorem post_fixed {g : Sig} {nD entry l v} (h : (Place.reg l, v) ∈ (g.contract nD entry).post) : l ∉ g.fixed := fun f => by
  have : l ≠ g.value ∧ l ≠ g.sp ∧ l ∉ g.saved ∧ g.control = g.control.filter (·.1 != .reg l) := by
    clear h; revert l; unfold Sig.fixed Sig.value Sig.sp Sig.saved Sig.control
    cases g.a64 <;> cases g.mx <;> decide
  simp only [Sig.contract, Sig.rest, Sig.kept, Sig.junk, List.mem_append, List.mem_cons, List.mem_map, Prod.mk.injEq, Place.reg.injEq, this.2.1,
    false_and, false_or, List.mem_filter] at h
  rcases h with ⟨⟨_, _⟩, h, rfl, -⟩ | (((h | ⟨⟨_, _⟩, h, rfl, -⟩) | ⟨_, h, rfl, -⟩) | ⟨_, h, rfl, -⟩)
  · have h := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h)
    simp only [Sig.outs, List.mem_append, List.mem_flatMap, List.mem_ite_nil_right, List.mem_singleton, Place.reg.injEq, this.1, and_false, or_false] at h
    obtain ⟨⟨a, i⟩, -, h⟩ := h
    cases a <;> simp [Span.cells] at h
  · rw [this.2.2.2] at h; simp at h
  · exact this.2.2.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h))
  · simp [f] at h
  · simp only [Span.cells, List.mem_map, reduceCtorEq, and_false, exists_false, false_or, List.mem_flatMap] at h
    obtain ⟨⟨a, i⟩, -, h⟩ := h
    cases a <;> simp [Span.cells] at h

namespace Scene
variable {ρ g k p m entry args s L} (h : Scene ρ g k p m entry args s L)
include h

local notation "nD" => p.data.length
local notation "β" => bases ρ g k p.data.length (events L)
local notation "c₀" => Sig.contract g p.data.length entry

theorem writes {i : Nat} {n a l o j pub q x t} (e : g.params[i]? = some (.buffer n a l o j pub)) (hq : args[i]? = some (.ptr q)) (hx : x ∈ o ++ j)
    (lo : x.1 ≤ t) (hi : t < x.2) : g.Writes args q.blk (q.off + t) ∧ q.off + t < m.extent q.blk := by
  obtain ⟨q', A, hq', a1, a2, -⟩ := h.pointer e (.inl ⟨_, _, _, _, rfl, rfl⟩)
  cases hq.symm.trans hq'
  obtain ⟨-, z, k1, k2, -⟩ := h.area a1 a2
  have := (h.wise.buffer e x (by rw [List.append_assoc]; exact List.mem_append_right _ hx)).2.1
  refine ⟨⟨_, _, _, _, _, _, q, x, List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨e, hq⟩), hx, rfl, by omega, by omega⟩, ?_⟩
  simp only [NistP.Edge.Mem.extent] at k1 k2 ⊢; rw [k1]; simp only [Option.map_some, Option.getD_some]; omega

variable {x y s'} (post : (g.contract p.data.length entry).Post ρ.env p (bases ρ g k p.data.length (events L)) x y s s')
include post

theorem same {b o} (lt : o < m.extent b) (no : ¬g.Writes args b o) : s'.mem (.ofNat 64 (ρ.block b + o)) = s.mem (.ofNat 64 (ρ.block b + o)) := by
  refine (post.mem _).resolve_right fun ⟨r, hr, w, t, has, e, v, hv⟩ => no ?_
  obtain ⟨z, hz⟩ : ∃ z, m[b]? = some z := by cases c : m[b]? <;> simp [NistP.Edge.Mem.extent, c] at lt ⊢
  have sp : ρ.spot g.a64 p m (.block b) = some (ρ.block b, z.cells.size, z.writable) := by simp [Frame.spot, hz]
  have := h.calls.low _ _ sp
  simp only [NistP.Edge.Mem.extent, hz, Option.map_some, Option.getD_some] at lt
  obtain ⟨u, a, e1, e2, e3, -, e4, e5⟩ := h.seat (List.mem_append_right _ hr)
  have := h.calls.low _ _ e1
  have e := congrArg BitVec.toNat e
  have := has.2
  rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
  have e : ρ.block b + o = (β r.base).toNat + t := by simp only at *; omega
  obtain rfl : u = .block b := Classical.byContradiction fun ne => by have := h.calls.apart _ _ _ _ ne e1 sp (e4 w); simp only at *; omega
  rcases e5 with c | ⟨c | c, -⟩ | ⟨i, j, A, z, x1, x2, c, x3, x4, -⟩ <;> try cases c
  rcases post_cell hv with c | ⟨i', n, al, l, o', j', pub, x, e', hx, c, k1, k2⟩
  · split at x3 <;> omega
  have := h.wise.lt e'
  have := h.wise.lt (a := g.params[i]'(h.fit.count ▸ (List.getElem?_eq_some_iff.1 x1).1)) (List.getElem?_eq_getElem _)
  obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = i' := by split at x3 <;> omega
  obtain ⟨q, A', hq, a1, a2, -⟩ := h.pointer e' (.inl ⟨_, _, _, _, rfl, rfl⟩)
  cases x1.symm.trans a1; cases x2.symm.trans a2
  cases (listed hr).one h.wise (.buffer e') (by omega) c
  have := h.wise.buffer e' x (by rw [List.append_assoc]; exact List.mem_append_right _ hx)
  obtain rfl : o = q.off + t := by simp only at *; omega
  exact (h.writes e' hq hx (by unfold Inside at this; omega) (by unfold Inside at this; simp only at *; omega)).1

theorem holds : ρ.Holds (patch ρ m (g.Writes args) s'.mem) s'.mem := fun b o => by
  rw [cell_patch]
  by_cases c : g.Writes args b o ∧ o < m.extent b
  · rw [ite_eq_left c]
  rw [ite_eq_right c]
  have k := h.calls.holds b o
  by_cases lt : o < m.extent b
  · rwa [h.same post lt fun w => c ⟨w, lt⟩]
  · have : m.cell b o = .unset := by
      simp only [NistP.Edge.Mem.cell, NistP.Edge.Mem.extent] at lt ⊢
      cases e : m[b]? <;> simp [e] at lt ⊢
      simp [lt]
    rw [this]; trivial

theorem results : g.outCells (patch ρ m (g.Writes args) s'.mem) args (if g.status then .int (s'.reg g.value).toNat else .unset) =
    (cut g.outSizes y).map cells := by
  obtain ⟨o1, o2, o3⟩ := h.fit.outs nD (if g.status then .int (s'.reg g.value).toNat else .unset) (patch ρ m (g.Writes args) s'.mem)
  have each : ∀ t ∈ outputs g nD args (if g.status then .int (s'.reg g.value).toNat else .unset),
      t.Good ((c₀).all p) ∧ t.cells (patch ρ m (g.Writes args) s'.mem) = cells (t.bytes β s') := fun t ht => by
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨⟨⟨a, v⟩, i⟩, e, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, hv⟩ := List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 e)
      cases a <;> cases v <;> simp only [List.not_mem_nil, List.mem_map] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      obtain ⟨q, -, hq, -, -, c⟩ := h.pointer e (.inl ⟨_, _, _, _, rfl, rfl⟩)
      cases hv.symm.trans hq
      refine ⟨h.good_span (.buffer e) (by simp; omega) (Nat.zero_le _) (h.wise.buffer e x (by simp [hx])), ?_⟩
      simp only [Item.cells, Item.bytes, spanCells, NistP.Edge.Mem.read, cells, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have := List.mem_range.1 ht
      simp only [plus, Function.comp]
      rw [Nat.add_assoc, cell_patch, ite_eq_left (h.writes e hv (List.mem_append_left _ hx) (by omega) (by omega)), ← Nat.add_assoc _ _ (_ + t), ← addr_eq c]
    · simp only [List.mem_ite_nil_right, List.mem_singleton] at ht
      obtain ⟨st, rfl⟩ := ht
      exact ⟨trivial, by simp only [Item.cells, Item.bytes, st, ite_true, encode_word]⟩
  rw [← o3, ← o2, cut_of_at (st := s') («β» := β) (fun t ht => (each t ht).1) fun i pl e => ?_, List.map_map]
  · exact List.map_congr_left fun t ht => (each t ht).2
  · have := post.places (pl, .out i) (List.mem_append_left _ (List.mem_map.2 ⟨(pl, i), List.mem_zipIdx_iff_getElem?.2 (o1 ▸ e), rfl⟩))
    cases pl with
    | reg l => exact this.symm
    | cell b k => obtain ⟨_, rfl, this⟩ := this; exact this

theorem pointer_back : s'.reg g.sp = if g.a64 then ρ.sp else ρ.sp + 8 := by
  have := post.places (.reg g.sp, _) (List.mem_append_right _ (List.mem_cons_self ..))
  refine Eq.trans this ?_
  rw [h.base_stack.1]
  split
  · exact BitVec.sub_add_cancel ..
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]; rfl

omit post in
theorem safe {e} (k : Event.Safe β ((c₀).all p) e) : e.size = 0 ∨ ∃ w a, ρ.spot g.a64 p m w = some a ∧ a.1 ≤ e.addr.toNat ∧
    e.addr.toNat + e.size ≤ a.1 + a.2.1 ∧ (e.isStore = true → a.2.2 = true) := by
  refine k.imp_right fun ⟨r, hr, o, k1, k2, k3, k4⟩ => ?_
  obtain ⟨w, a, e1, e2, e3, -, e4, -⟩ := h.seat hr
  have := h.calls.low _ _ e1
  have : e.addr.toNat = (β r.base).toNat + o := by rw [k3, addr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨w, a, e1, by omega, by omega, fun st => e4 (k4 st)⟩

end Scene
end PQ.Join
