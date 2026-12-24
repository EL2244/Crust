import Proof.Routine.Acts
import Proof.Sample.Link
import Isa.Sym.MemSound
/-! # From the contract of a signature to bytes of memory -/
namespace PQ.Sig
open Isa Isa.Core X86 Sym
open Spec.Keccak (little)
variable {g : Sig} {env : Env} {p : Program} {e : Nat} {β : Nat → W} {x : List W} {s s' : State}

theorem cells_length (b : Nat) (t : Span) : (Span.cells b t).length = (t.2 + 7) / 8 - t.1 / 8 := by simp [Span.cells]

theorem cells_at (b : Nat) (t : Span) {j : Nat} (h : j < (t.2 + 7) / 8 - t.1 / 8) : (Span.cells b t)[j]? = some (.cell b (t.1 / 8 + j)) := by
  simp [Span.cells, h]

theorem ins_length (nD : Nat) : (g.ins nD).length = g.size := by
  simp only [size, ins, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨a, i⟩ := a
  cases a <;> simp [List.length_flatMap, cells_length]

theorem pre_in (P : (g.contract p.data.length e).Pre env p β x s) {k pl b} (h : (g.ins p.data.length)[k]? = some (pl, b)) :
    Place.Is env β ((g.contract p.data.length e).all p) x [] s (pl, .inp k) :=
  P.places _ (by
    simp only [contract, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inl (.inl (.inr ⟨((pl, b), k), List.mem_zipIdx_iff_getElem?.2 h, rfl⟩))))

theorem pub_in {nD k pl} (h : (g.ins nD)[k]? = some (pl, true)) : k ∈ (g.contract nD e).pub :=
  (List.mem_map.2 ⟨((pl, true), k), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 h, rfl⟩, rfl⟩)

theorem pub_get {l : List Nat} {k} (h : k ∈ l) (f : Nat → W) : (l.map f).getD (l.idxOf k) 0 = f k := by
  have := List.idxOf_lt_length_of_mem h
  simp [List.getD_eq_getElem?_getD, this]

theorem pre_pointer (P : (g.contract p.data.length e).Pre env p β x s) {a} (h : a ∈ g.pointers p.data.length) :
    Place.Is env β ((g.contract p.data.length e).all p) x [] s a :=
  P.places _ (by simp [contract, h])

theorem pre_sp (P : (g.contract p.data.length e).Pre env p β x s) : s.reg g.sp = addr β p.data.length g.stack :=
  P.places _ (List.mem_cons_self ..)

theorem pre_mx (P : (g.contract p.data.length e).Pre env p β x s) (a : g.a64 = false) (m : g.mx = true) : s.reg Loc.mxcsr = 0x1fbf :=
  P.places (.reg Loc.mxcsr, .c 0x1fbf) (by simp [contract, control, a, m])

theorem words_get {k : Nat} (h : k < g.size) : (g.words x).getD k 0 = x.getD k 0 := by
  simp [words, List.getD_eq_getElem?_getD, h]

theorem byteOf_drop (y : List W) (k j : Nat) : byteOf (y.drop k) j = byteOf [y.getD (k + j / 8) 0] (j % 8) := by
  simp [byteOf, List.getD_eq_getElem?_getD, show j % 8 / 8 = 0 by omega]

/-- Cells that hold words, as bytes. -/
theorem bytes_of_cells {rs : List Region} {m : Mem} {b o n k hi : Nat} {w : Bool} {y : List W} (hr : (⟨b, 0, hi, w⟩ : Region) ∈ rs)
    (h8 : o % 8 = 0) (hn : o + n ≤ hi) (h : ∀ j, j < (n + 7) / 8 → CellIs β rs m b (o / 8 + j) (y.getD (k + j) 0)) :
    m.bytes (addr β b o) n = bytesOf (y.drop k) n := by
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [addr_add, byteOf_drop, ← h (j / 8) (by omega) _ hr (j % 8) (by omega) ⟨rfl, Nat.zero_le _, by simp only []; omega⟩]
  congr 2; omega

/-- A span of inputs, whose first word has the number `k`. -/
theorem in_span (P : (g.contract p.data.length e).Pre env p β x s) {b o n k hi w pub A C}
    (hr : (⟨b, 0, hi, w⟩ : Region) ∈ g.regions p.data.length) (h8 : o % 8 = 0) (hn : o + n ≤ hi)
    (h : g.ins p.data.length = A ++ ((Span.cells b (o, o + n)).map (·, pub) ++ C)) (hk : A.length = k) :
    s.mem.bytes (addr β b o) n = bytesOf ((g.words x).drop k) n := by
  refine bytes_of_cells (rs := (g.contract p.data.length e).all p) (List.mem_append_right _ hr) h8 hn fun j hj => ?_
  have lt : j < (o + n + 7) / 8 - o / 8 := by omega
  have at_ : (g.ins p.data.length)[k + j]? = some (.cell b (o / 8 + j), pub) := by
    rw [h, ← hk, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [cells_length] using lt), List.getElem?_map, cells_at b (o, o + n) lt]; rfl
  obtain ⟨v, hv, c⟩ := pre_in P at_
  rw [words_get (ins_length (g := g) p.data.length ▸ (List.getElem?_eq_some_iff.1 at_).1), ← show v = _ from hv]
  exact c

theorem little_number : ∀ l : List Byte, little l = Sample.number l
  | [] => rfl
  | a :: r => by rw [Sample.number, ← little_number r]; rfl

theorem number_bit : ∀ (l : List Byte) (i : Nat), (Sample.number l).testBit i = (l.getD (i / 8) 0).getLsbD (i % 8)
  | [], i => by simp [Sample.number]
  | a :: r, i => by
    rw [Sample.number, Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ a.isLt]
    split
    · rename_i c; simp [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, BitVec.testBit_toNat]
    · rw [number_bit r, show i / 8 = (i - 8) / 8 + 1 by omega, show i % 8 = (i - 8) % 8 by omega]; rfl

theorem little_word (y : List W) : little (bytesOf y 8) = (y.getD 0 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [little_number, number_bit, BitVec.testBit_toNat]
  by_cases c : i < 64
  · have : i / 8 < 8 := by omega
    simp only [bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some, byteOf_bit]
    simp [show i % 8 < 8 by omega, show i / 8 / 8 = 0 by omega, show 8 * (i / 8 % 8) + i % 8 = i by omega]
  · rw [BitVec.getLsbD_of_ge (y.getD 0 0) i (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (l := bytesOf y 8) (by simp only [bytesOf, List.length_map, List.length_range]; omega)]
    simp

theorem getD_drop (y : List W) (k : Nat) : (y.drop k).getD 0 0 = y.getD k 0 := by simp [List.getD_eq_getElem?_getD]

/-- The return address. -/
theorem pre_link (P : (g.contract p.data.length e).Pre env p β x s) (h8 : g.stack % 8 = 0) :
    (if g.a64 then s.reg A64.link else s.mem.word (s.reg g.sp) 8 0) = x.getD (g.size + g.saved.length) 0 := by
  have h := P.places (g.link p.data.length, .inp (g.size + g.saved.length)) (by simp [contract])
  cases a : g.a64
  · simp only [link, a] at h
    obtain ⟨v, hv, c⟩ := h
    have r : (⟨p.data.length, g.stack, g.stack + 8, false⟩ : Region) ∈ (g.contract p.data.length e).all p :=
      List.mem_append_right _ (by simp [contract, regions, a])
    rw [pre_sp P, ← show v = _ from hv]
    have := rd_one s.mem β p.data.length (g.stack / 8) 0 8 v (by omega) fun j _ hj =>
      c _ r j (by omega) ⟨rfl, by simp only []; omega, by simp only []; omega⟩
    rw [ext_full, show 8 * (g.stack / 8) + 0 = g.stack + 8 * 0 by omega] at this
    exact (word_eq_rd ..).trans this
  · simp only [link, a] at h; exact h

/-- The contents of a register or memory cell. -/
def held (β : Nat → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => rd s.mem β b (8 * k) 8

theorem held_cell (rs b k) : CellIs β rs s.mem b k (held β s (.cell b k)) :=
  fun _ _ j hj _ => (byteOf_rd s.mem β b (8 * k) 8 j hj (Nat.le_refl _)).symm

theorem any_is {rs y} (pl : Place) : Place.Is env β rs x y s (pl, .any) := by
  cases pl with
  | reg => trivial
  | cell b k => exact ⟨_, trivial, held_cell rs b k⟩

/-- The postcondition, with the results that the state holds. -/
theorem post_of (P : (g.contract p.data.length e).Pre env p β x s) (mx : g.mx = true)
    (rip : s'.rip = x.getD (g.size + g.saved.length) 0) (sp : s'.reg g.sp = s.reg g.sp + if g.a64 then 0 else 8)
    (kept : ∀ l, l ∈ g.saved ++ g.fixed ∨ Loc.count ≤ l ∨ (g.a64 = false ∧ l = Loc.mxcsr) → s'.reg l = s.reg l)
    (mem : ∀ a, s'.mem a = s.mem a ∨ ∃ r ∈ g.regions p.data.length, r.w = true ∧ ∃ o, r.Has r.base o ∧ a = addr β r.base o ∧
      Place.cell r.base (o / 8) ∈ g.outs p.data.length ++ g.junk p.data.length) :
    (g.contract p.data.length e).Post env p β x ((g.outs p.data.length).map (held β s')) s s' := by
  have out : ∀ pl, pl ∈ g.outs p.data.length → ∃ v, (pl, v) ∈ (g.contract p.data.length e).post := fun pl h => by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h
    exact ⟨.out j, List.mem_append_left _ (List.mem_map.2 ⟨(pl, j), List.mem_zipIdx_iff_getElem?.2 hj, rfl⟩)⟩
  refine ⟨rip, fun a ha => ?_, fun l hl => ?_, fun a => (mem a).imp id fun ⟨r, hr, hw, o, ho, ea, c⟩ => ⟨r, hr, hw, o, ho, ea, ?_⟩⟩
  · simp only [contract, rest, List.cons_append, List.mem_append, List.mem_cons, List.mem_map] at ha
    rcases ha with ⟨⟨pl, j⟩, hj, rfl⟩ | rfl | ((ha | ha) | ⟨l, _, rfl⟩) | ⟨pl, _, rfl⟩
    · have hj := List.mem_zipIdx_iff_getElem?.1 hj
      have : held β s' pl = ((g.outs p.data.length).map (held β s')).getD j 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, show _[j]? = _ from hj]; rfl
      cases pl with
      | reg l => exact this
      | cell b k => exact ⟨_, this, held_cell _ b k⟩
    · show s'.reg g.sp = _
      rw [sp, pre_sp P, addr]
      cases g.a64 <;> simp [BitVec.ofNat_add, BitVec.add_assoc]
    · cases a64 : g.a64 <;> simp only [control, a64, mx, Bool.not_false, Bool.not_true, Bool.and_true, ite_true, List.mem_singleton,
        Bool.false_eq_true, ite_false, List.not_mem_nil] at ha
      subst ha
      exact (kept _ (.inr (.inr ⟨a64, rfl⟩))).trans (pre_mx P a64 mx)
    · have pre := P.places a (by simp [contract, ha])
      obtain ⟨⟨l, j⟩, hj, rfl⟩ := List.mem_map.1 ha
      exact (kept l (.inl (List.mem_append_left _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hj))))).trans pre
    · trivial
    · exact any_is pl
  · refine kept l ?_
    by_cases c : l < Loc.count
    case neg => exact .inr (.inl (Nat.le_of_not_lt c))
    by_cases k : l ∈ g.saved ++ g.fixed
    · exact .inl k
    by_cases m : g.a64 = false ∧ l = Loc.mxcsr
    · exact .inr (.inr m)
    exfalso
    by_cases t : l = g.sp
    · subst t; exact hl _ (List.mem_append_right _ (List.mem_cons_self ..))
    by_cases v : g.status = true ∧ l = g.value
    · obtain ⟨u, hu⟩ := out (.reg l) (by simp [outs, v.1, v.2])
      exact hl u hu
    refine hl .any (List.mem_append_right _ ?_)
    simp only [rest, List.cons_append, List.mem_append, List.mem_cons, List.mem_map]
    refine .inr (.inl (.inr ⟨l, List.mem_filter.2 ⟨List.mem_range.2 c, ?_⟩, rfl⟩))
    simp only [List.mem_append, not_or] at k
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons, List.mem_append,
      Bool.and_eq_false_imp, beq_eq_false_iff_ne, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact ⟨⟨fun h => h.elim t fun h => h.elim k.1 k.2, fun a b => v ⟨a, b⟩⟩, fun a b => m ⟨a, b⟩⟩
  · rcases List.mem_append.1 c with c | c
    · exact out _ c
    · exact ⟨.any, List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨_, c, rfl⟩))⟩

/-- A span of results. -/
theorem out_span {nD b o n k A C} (h8 : o % 8 = 0) (h : g.outs nD = A ++ (Span.cells b (o, o + n) ++ C)) (hk : A.length = k) :
    s'.mem.bytes (addr β b o) n = bytesOf (((g.outs nD).map (held β s')).drop k) n := by
  refine bytes_of_cells (rs := [⟨b, 0, o + n, true⟩]) (List.mem_singleton.2 rfl) h8 (Nat.le_refl _) fun j hj => ?_
  have lt : j < (o + n + 7) / 8 - o / 8 := by omega
  have : ((g.outs nD).map (held β s')).getD (k + j) 0 = held β s' (.cell b (o / 8 + j)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, h, ← hk, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [cells_length] using lt), cells_at b (o, o + n) lt]; rfl
  rw [this]; exact held_cell _ _ _

theorem mem_cells {b o : Nat} {t : Span} (h1 : t.1 ≤ o) (h2 : o < t.2) : Place.cell b (o / 8) ∈ Span.cells b t :=
  List.mem_map.2 ⟨o / 8, List.mem_range'_1.2 ⟨by omega, by omega⟩, rfl⟩

/-- An access within bytes `lo .. hi-1` of a base. -/
theorem safe_in {rs : List Region} {r : Region} (hr : r ∈ rs) {ev : Event} (h1 : (β r.base).toNat + r.lo ≤ ev.addr.toNat)
    (h2 : ev.addr.toNat + ev.size ≤ (β r.base).toNat + r.hi) (w : ev.isStore = true → r.w = true) : Event.Safe β rs ev := by
  refine .inr ⟨r, hr, ev.addr.toNat - (β r.base).toNat, by omega, by omega, ?_, w⟩
  apply BitVec.eq_of_toNat_eq
  have := ev.addr.isLt
  rw [addr_val (by omega)]; omega

theorem data_region {c : Contract} {j d} (h : p.data[j]? = some d) : (⟨j, 0, d.size, false⟩ : Region) ∈ c.all p :=
  List.mem_append_left _ (by simpa using mem_dataRegions (j := 0) h)

/-- The blocks of data, in terms of symbols; `r` is a region that is written. -/
theorem data_of {c : Contract} (L : Layout env p c β) (D : DataIn p β s.mem) {b n} (hr : (⟨b, 0, n, true⟩ : Region) ∈ c.regions)
    (hb : p.data.length ≤ b) (j d) (h : p.data[j]? = some d) :
    (env.sym (.data j)).toNat % d.align = 0 ∧ (env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 ∧
    (∀ o, o < d.size → s.mem (env.sym (.data j) + BitVec.ofNat 64 o) = byteOf d.words o) ∧ Apart (env.sym (.data j)) d.size (β b) n := by
  obtain ⟨e1, e2⟩ := L.data j d h
  have lt := (List.getElem?_eq_some_iff.1 h).1
  have := L.sep _ (List.mem_append_right _ hr) _ (data_region h) rfl (by simp only []; omega)
  rw [← e1]
  exact ⟨e2, L.nowrap _ (data_region h), D j d h, by simp only [Apart] at *; omega⟩

end PQ.Sig
