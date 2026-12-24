import Small.LowS
/-! Memory: blocks of the heap against bytes. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {bl : List Blk} {ρ : Places} {m m' : Lang.St} {s s' s'' : Ir.St} {n n' lim fp a v : Nat} {r : Region} {w : W}

theorem Mem.ends (hG : G.Ok) (h : Mem G bl m s lim) : ∀ r ∈ s.read ++ s.write, r.1 + r.2 + 2 ^ 33 ≤ 2 ^ 64 := by
  intro r hr
  have := hG.size.1
  rcases List.mem_append.1 hr with k | k
  · have := (hG.read r (h.read ▸ k)).1; omega
  · have := (h.safe r k).2.2; omega
theorem Mem.tab (hG : G.Ok) (h : Mem G bl m s lim) {T : Table} (hT : G.tab T) : TabAt G.C G.E.base s T := by
  intro off ho
  obtain ⟨a, b⟩ := hT off ho
  rw [List.append_nil] at a
  refine ⟨inside_left (h.read ▸ a), fun i hi => Eq.trans (load_same fun j p q => h.fixed j (inside_sub a (Nat.le_trans (Nat.le_add_right ..) p) ?_)) (b i hi)⟩
  have := (Holds.entry ⟨inside_left a, b⟩ hi (s := ⟨fun _ => 0, G.m0, G.R, [], 0⟩)).1
  omega
theorem Mem.same (h : Mem G bl m s lim) (k : Same n s s') : Mem G bl m s' lim := by
  exact ⟨k.mem ▸ h.size, k.read ▸ h.read, h.span, k.write ▸ h.safe, k.mem ▸ h.fixed, h.len,
    fun j b hb => ⟨(h.blk j b hb).1, (h.blk j b hb).2.1.same k, k.write ▸ (h.blk j b hb).2.2⟩, h.apart⟩
theorem Mem.vars (h : Mem G bl m s lim) (hm : m'.arrs = m.arrs) : Mem G bl m' s lim := by
  have e : ∀ j, m'.arr j = m.arr j := fun j => by simp only [St.arr, hm]
  exact ⟨h.size, h.read, h.span, h.safe, h.fixed, hm ▸ h.len, fun j b hb => by rw [e]; exact h.blk j b hb, h.apart⟩
theorem Mem.size_eq (h : Mem G bl m s lim) (h' : Mem G bl m' s' lim) (b : Nat) : (m'.arr b).size = (m.arr b).size := by
  cases e : bl[b]? with
  | some k => rw [(h.blk b k e).1, (h'.blk b k e).1]
  | none =>
    have l := List.getElem?_eq_none_iff.1 e
    have z : ∀ {m : Lang.St}, m.arrs.size ≤ b → (m.arr b).size = 0 := fun l => Nat.eq_zero_of_not_pos fun p => by have := lt_of_size p; omega
    rw [z (m := m) (h.len ▸ l), z (m := m') (h'.len ▸ l)]
theorem Framed.refl : Framed G bl fp s s := fun _ _ _ => rfl
theorem Framed.trans (h : Framed G bl fp s s') (h' : Framed G bl fp s' s'') : Framed G bl fp s s'' :=
  fun a p q => (h' a p q).trans (h a p q)
theorem Framed.of_mem (h : s'.mem = s.mem) : Framed G bl fp s s' := fun _ _ _ => by rw [h]
/-- A region that lies at a has its entries there. -/
theorem Mem.holds (h : Mem G bl m s lim) {wr : Bool} (hl : Lies bl r w wr a) : (m.read r).size = r.len ∧ Holds s a w (m.read r) ∧
    (wr = true → inside s.write a (r.len * nb w) = true) := by
  obtain ⟨b, hb, rfl, rfl, le, hw⟩ := hl
  obtain ⟨sz, ho, wi⟩ := h.blk _ b hb
  have e : (m.read r).size = r.len := size_slice (by omega)
  have le' : r.off <<< sh b.w + r.len * nb b.w ≤ b.size * nb b.w := by rw [shl_sh, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ le
  refine ⟨e, ⟨?_, fun i hi => ?_⟩, fun p => inside_sub (wi (hw p)) (Nat.le_add_right ..) (by omega)⟩
  · rw [e]; exact inside_sub ho.1 (Nat.le_add_right ..) (by rw [sz]; omega)
  · rw [e] at hi
    rw [Lang.St.read, rd_slice_lt hi, ← ho.2 _ (by omega), shl_sh, shl_sh, shl_sh, Nat.add_mul, Nat.add_assoc]
theorem Lies.sub {wr : Bool} (hl : Lies bl (ρ.at r.a) w wr a) (hr : r.off + r.len ≤ (ρ.at r.a).len) :
    Lies bl (ρ.ptr r) w wr (a + r.off <<< sh w) := by
  obtain ⟨b, hb, e, rfl, le, hw⟩ := hl
  exact ⟨b, hb, e, by simp only [Places.ptr, shl_sh, Nat.add_mul, Nat.add_assoc], by simp only [Places.ptr]; omega, hw⟩
theorem Lies.weaken {wr wr' : Bool} (hl : Lies bl r w wr a) (h : wr' = true → wr = true) : Lies bl r w wr' a := by
  obtain ⟨b, hb, e, e', le, hw⟩ := hl
  exact ⟨b, hb, e, e', le, fun p => hw (h p)⟩
/-- Memory changes within the range (a, k), which may be written; the heap changes in block j at most. -/
theorem Mem.change {M : Array Nat} {k j : Nat} (h : Mem G bl m s lim) (hi : inside s.write a k = true) (hs : M.size = s.mem.size)
    (ho : ∀ i, i < a ∨ a + k ≤ i → rd M i = rd s.mem i) (hn : m'.arrs.size = m.arrs.size)
    (hb : ∀ i b, bl[i]? = some b → i ≠ j → m'.arr i = m.arr i ∧ Processor.apart b.range (a, k))
    (hj : ∀ b, bl[j]? = some b → (m'.arr j).size = b.size ∧ ∀ i < b.size, load M (b.a + i <<< sh b.w) (nb b.w) = rd (m'.arr j) i) :
    Mem G bl m' { s with mem := M } lim := by
  refine ⟨hs.trans h.size, h.read, h.span, h.safe, fun i p => ?_, hn ▸ h.len, fun i b e => ?_, h.apart⟩
  · rw [← h.fixed i p]
    by_cases z : k = 0
    · exact congrArg (· % 256) (ho i (by omega))
    · have := inside_apart hi p (fun r hr => (h.safe r hr).1) (by omega) (by omega)
      exact congrArg (· % 256) (ho i (by omega))
  · obtain ⟨sz, hh, wi⟩ := h.blk i b e
    by_cases z : i = j
    · subst z
      obtain ⟨x1, x2⟩ := hj b e
      exact ⟨x1, ⟨by rw [x1, ← sz]; exact hh.1, fun q hq => x2 q (x1 ▸ hq)⟩, wi⟩
    · obtain ⟨x1, x2⟩ := hb i b e z
      rw [x1]
      refine ⟨sz, ⟨hh.1, fun q hq => Eq.trans (load_same fun u p1 p2 => congrArg (· % 256) (ho u ?_)) (hh.2 q hq)⟩, wi⟩
      have := (hh.entry hq).1
      have := nb_pos b.w
      simp only [Processor.apart, Blk.range, ← sz, shl_sh] at *
      omega
theorem Framed.of_block {M : Array Nat} {k : Nat} {b : Blk} (hb : b ∈ bl) (hw : b.wr = true) (h1 : b.a ≤ a) (h2 : a + k ≤ b.a + b.size * nb b.w)
    (ho : ∀ i, i < a ∨ a + k ≤ i → rd M i = rd s.mem i) : Framed G bl fp s { s with mem := M } := fun i p _ =>
  ho i (by have := p b hb hw; omega)
/-- A store into entry j of a region that may be written. -/
theorem Mem.put (hG : G.Ok) (h : Mem G bl m s lim) (hl : Lies bl r w true a) {j : Nat} (hj : j < r.len) (hv : v < w.lim) :
    inside s.write (a + j <<< sh w) (nb w) = true ∧
    Mem G bl (m.change r.a (wr · (r.off + j) v)) { s with mem := store s.mem (a + j <<< sh w) v (nb w) } lim ∧
    Framed G bl fp s { s with mem := store s.mem (a + j <<< sh w) v (nb w) } := by
  obtain ⟨b, hb, rfl, rfl, le, hw⟩ := hl
  obtain ⟨sz, ho, wi⟩ := h.blk _ b hb
  have wi := wi (hw rfl)
  have en := (ho.entry (j := r.off + j) (by omega)).1
  have ad : b.a + r.off <<< sh b.w + j <<< sh b.w = b.a + (r.off + j) <<< sh b.w := by simp only [shl_sh, Nat.add_mul, Nat.add_assoc]
  rw [sz] at en
  rw [ad]
  have hi := inside_sub wi (b := b.a + (r.off + j) <<< sh b.w) (k := nb b.w) (Nat.le_add_right ..) (by omega)
  have top := inside_le hi fun q hq => (h.safe q hq).2.2
  refine ⟨hi, h.change (j := r.a) hi size_store (fun _ p => rd_store_out p) (by simp [St.change]) (fun i b' e z => ⟨?_, ?_⟩) fun b' e => ?_,
    .of_block (List.mem_of_getElem? hb) (hw rfl) (Nat.le_add_right ..) (by omega) fun _ p => rd_store_out p⟩
  · rw [arr_change, if_neg fun p => z p.1.symm]
  · have := h.apart _ _ _ _ hb e (Ne.symm z) (hw rfl)
    have := nb_pos b.w
    simp only [Processor.apart, Blk.range, shl_sh] at *
    omega
  · obtain rfl : b = b' := Option.some.inj (hb.symm.trans e)
    rw [arr_change_self (by omega), size_wr]
    refine ⟨sz, fun i hi' => ?_⟩
    rw [rd_wr]
    split
    · rename_i p
      rw [p.1, load_store (by rw [h.size]; exact top), nb_bits, Nat.mod_eq_of_lt hv]
    · rename_i p
      rw [load_store_out, ho.2 i (by omega)]
      have ne : i ≠ r.off + j := fun q => p ⟨q, by omega⟩
      simp only [shl_sh]
      rcases Nat.lt_or_gt_of_ne ne with q | q
      · have := Nat.mul_le_mul_right (nb b.w) (Nat.succ_le_of_lt q); rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right (nb b.w) (Nat.succ_le_of_lt q); rw [Nat.succ_mul] at this; omega
/-- A store of 8 bytes that may be written and hold no block. -/
theorem Mem.scratch (hG : G.Ok) (h : Mem G bl m s lim) (hi : inside s.write a 16 = true) (hb : ∀ b ∈ bl, Processor.apart b.range (a, 16)) :
    Mem G bl m { s with mem := store s.mem a v 8 } lim ∧ load (store s.mem a v 8) a 8 = v % 2 ^ 64 := by
  have top := inside_le hi fun q hq => (h.safe q hq).2.2
  refine ⟨h.change (k := 8) (j := bl.length) (inside_sub hi (Nat.le_refl _) (by omega)) size_store (fun _ p => rd_store_out p) rfl
    (fun i b e _ => ⟨rfl, ?_⟩) fun b e => by simp at e, load_store (by rw [h.size]; omega)⟩
  have := hb b (List.mem_of_getElem? e)
  simp only [Processor.apart, Blk.range] at this ⊢
  omega
/-- The output of a hash function. -/
theorem Mem.splice (hG : G.Ok) (h : Mem G bl m s lim) (hl : Lies bl r .u8 true a) {y : Bytes} (hy : y.length = r.len) (hb : ∀ b ∈ y, b < 256) :
    Mem G bl (m.write r y.toArray) { s with mem := splice s.mem a y.toArray } lim ∧
    Framed G bl fp s { s with mem := splice s.mem a y.toArray } := by
  obtain ⟨b, hk, e, rfl, le, hw⟩ := hl
  obtain ⟨sz, ho, wi⟩ := h.blk _ b hk
  have wi := wi (hw rfl)
  have one : nb b.w = 1 := by rw [e]; rfl
  have zero : ∀ i : Nat, i <<< sh b.w = i := fun i => by rw [e]; rfl
  have zero' : ∀ i : Nat, i <<< sh .u8 = i := fun i => rfl
  rw [one, Nat.mul_one] at wi
  rw [zero']
  have hi := inside_sub wi (b := b.a + r.off) (k := r.len) (by omega) (by omega)
  have top := inside_le hi fun q hq => (h.safe q hq).2.2
  have out : ∀ i, i < b.a + r.off ∨ b.a + r.off + r.len ≤ i → rd (splice s.mem (b.a + r.off) y.toArray) i = rd s.mem i :=
    fun i p => rd_splice_out (by simpa [hy] using p)
  refine ⟨h.change (j := r.a) hi size_splice out (by simp [Lang.St.write, St.change]) (fun i b' e' z => ⟨?_, ?_⟩) fun b' e' => ?_,
    .of_block (List.mem_of_getElem? hk) (hw rfl) (by omega) (by rw [one]; omega) out⟩
  · rw [Lang.St.write, arr_change, if_neg fun p => z p.1.symm]
  · have := h.apart _ _ _ _ hk e' (Ne.symm z) (hw rfl)
    simp only [Processor.apart, Blk.range, one] at this ⊢
    omega
  · obtain rfl : b = b' := Option.some.inj (hk.symm.trans e')
    refine ⟨(size_write ..).trans sz, fun i hi' => ?_⟩
    have old := ho.2 i (by omega)
    rw [one, zero, load_one] at old ⊢
    rw [rd_write, rd_splice]
    simp only [List.size_toArray, hy, true_and]
    by_cases p : r.off ≤ i ∧ i < r.off + r.len
    · rw [if_pos (by have := h.size; omega), if_pos (by omega), show b.a + i - (b.a + r.off) = i - r.off by omega]
      exact Nat.mod_eq_of_lt (Bnd.toArray (by decide) hb _)
    · rw [if_neg (by omega), if_neg (by omega), old]
theorem Holds.bytes {A : Array Nat} (h : Holds s a .u8 A) : bytesOf s a A.size = some A.toList := by
  have a1 : inside (s.read ++ s.write) a A.size = true := by simpa [nb, sh] using h.1
  rw [bytesOf, if_pos a1, toList_eq_map rfl]
  exact congrArg some (List.map_congr_left fun i hi => load_one.symm.trans (h.2 i (List.mem_range.1 hi)))
/-- Regions of bytes without a common entry, one of which may be written, lie apart. -/
theorem Mem.sep (h : Mem G bl m s lim) {q : Region} {b : Nat} {wr : Bool} (hl : Lies bl r .u8 true a) (hq : Lies bl q .u8 wr b)
    (hs : ∀ c i, r.has c i → ¬q.has c i) : Processor.apart (b, q.len) (a, r.len) := by
  obtain ⟨b1, h1, e1, rfl, l1, w1⟩ := hl
  obtain ⟨b2, h2, e2, rfl, l2, -⟩ := hq
  have zero : ∀ i : Nat, i <<< sh .u8 = i := fun i => rfl
  simp only [zero, Processor.apart]
  by_cases z : r.a = q.a
  · obtain rfl : b1 = b2 := Option.some.inj (h1.symm.trans (z ▸ h2))
    exact Decidable.byContradiction fun p => hs r.a (max r.off q.off) ⟨rfl, by omega, by omega⟩ ⟨z.symm, by omega, by omega⟩
  · have := h.apart _ _ _ _ h1 h2 z (w1 rfl)
    simp only [Processor.apart, Blk.range, e1, e2, show nb .u8 = 1 from rfl] at this
    omega

end Small
