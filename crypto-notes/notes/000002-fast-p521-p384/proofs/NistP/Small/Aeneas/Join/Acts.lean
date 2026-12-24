import NistP.Small.Aeneas.Join.Extern
import NistP.Small.Prep.Builds
import Isa.AbiLemmas
/-! # From a run of the model to a function on words -/
namespace NistP.Small.Aeneas.Join
open _root_.Aeneas _root_.Aeneas.Std WP fastp Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi

/-- The call has the program, the constants and the sizes of g. -/
structure Fits (g : Call) (prog : Slice U64) (m : machine.Memory) (t : Slice U64) (a b out : Slice U8) : Prop where
  program : g.prog <+: nl prog.val
  consts : ∀ e ∈ g.consts, (nl m.val)[e.1]? = some e.2
  tables : g.tables ≤ t.length
  in0 : g.in0 ≤ a.length
  in1 : g.in1 ≤ b.length
  out : out.length = g.out

/-- The results are those of f on the words of the call; if keep, the constants and the cells of keeps stay. -/
def Acts (run : Mach) (g : Call) (keep : Prop) (f : List W → List W) (prog : Slice U64) (m : machine.Memory) (t : Slice U64) (a b out : Slice U8) : Prop :=
  Fits g prog m t a b out → ∃ control more, run prog m t (a, b) out ⦃ y =>
    let z := f (argsOf g.toRun m t a b ++ control :: wl m.val ++ packed out.val g.out ++ more)
    y.1 = ((z.getD 0 0).toNat % 2 ^ 32 == 0) ∧ y.2.2.length = out.length ∧ (∀ o (h : o < y.2.2.val.length), y.2.2.val[o].bv = byteOf z.tail o) ∧
      (∀ j (h : j < g.memOut.length), (wl y.2.1.val).getD g.memOut[j] 0 = z.getD (1 + cellsOf g.out + j) 0) ∧
      (keep → ∀ c ∈ g.keeps ++ g.consts.map (·.1), y.2.1.val[c]? = m.val[c]?) ⦄

def modest (g : Call) : Bool :=
  g.prog.length ≤ most && g.tables ≤ most && g.in0 ≤ most && g.in1 ≤ most && g.out ≤ most && g.stack % 8 == 0 && g.memOut.all (· < memoryWords)

theorem le_byte : ∀ (l : List U8) (j : ℕ), l.foldr (fun x w => x.val + 256 * w) 0 / 256 ^ j % 256 = (l[j]?.map (·.val)).getD 0
  | [], _ => by simp
  | x :: l, 0 => by have : x.val < 256 := x.hBounds; simp
  | x :: l, j + 1 => by
    have : x.val < 256 := x.hBounds
    rw [List.foldr_cons, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add, le_byte l j]; simp

theorem byteOf_packed {l : List U8} {n o : ℕ} (h : o < n) (hl : o < l.length) : byteOf (packed l n) o = l[o].bv := by
  have c : o / 8 < cellsOf n := by unfold cellsOf; omega
  have e := le_byte (((l.take n).drop (8 * (o / 8))).take 8) (o % 8)
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 8 * (o / 8) + o % 8 = o by omega, List.getElem?_take_of_lt h, List.getElem?_eq_getElem hl] at e
  apply BitVec.eq_of_toNat_eq
  simp only [byteOf, packed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at e ⊢
  generalize List.foldr _ _ _ = v at *
  rw [show (l[o].bv.toNat) = l[o].val from rfl, ← e, pow_mul]
  have : o % 8 < 8 := by omega
  generalize o % 8 = j at *
  interval_cases j <;> omega

theorem known_spec (g : Call) {k v} (h : g.known.get k = some v) : (∃ i, g.memIn[i]? = some k ∧ v = .inp i) ∨ ∃ c, (k, c) ∈ g.consts ∧ v = .c (.ofNat 64 c) := by
  have fold {α} (key : α → ℕ) (val : α → Val) : ∀ (l : List α) (t : Trie Val), (l.foldl (fun t e => t.set (key e) (val e)) t).get k = some v → t.get k = some v ∨ ∃ e ∈ l, key e = k ∧ val e = v := by
    intro l; induction l with
    | nil => exact fun _ h => .inl h
    | cons a l ih =>
      intro t h
      rcases ih _ h with h | ⟨e, he, h⟩
      · rw [Trie.get_set] at h; split at h
        · exact .inr ⟨a, by simp, by omega, by simpa using h⟩
        · exact .inl h
      · exact .inr ⟨e, by simp [he], h⟩
  rcases fold _ _ _ _ h with h | ⟨e, he, rfl, rfl⟩
  · rcases fold _ _ _ _ h with h | ⟨e, he, rfl, rfl⟩
    · simp at h
    · exact .inr ⟨_, he, rfl⟩
  · exact .inl ⟨_, List.mem_zipIdx_iff_getElem?.1 he, rfl⟩

theorem placeTrie_none : ∀ {l : List Place} {pl}, (placeTrie l).get pl.key = none → pl ∉ l
  | [], _, _ => by simp
  | a :: l, pl, h => by
    simp only [placeTrie, Trie.get_set] at h
    split at h
    · cases h
    · simp only [List.mem_cons, not_or]; exact ⟨by rintro rfl; simp_all, placeTrie_none h⟩

variable {env : Env} {p : Program} {A : Abi} {g : Call} {β : ℕ → W}

/-- The bytes that belong to each base. -/
def extent (g : Call) (A : Abi) (k : ℕ) : ℕ := [g.stack + Call.above A, 8 * g.prog.length, 8 * memoryWords, 8 * g.tables, g.in0, g.in1, g.out].getD k 0

theorem has_lt {c : Contract} (e : c.regions = g.regions A p.data.length) {r k o} (hr : r ∈ c.all p) (h : r.Has (p.data.length + k) o) : o < extent g A k := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem hr
    have := (List.getElem?_eq_some_iff.1 e).1
    simp at h1; omega
  · simp only [e, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.add_right_inj, left_eq_add] at h1 h3 <;> subst h1 <;> simp [extent] <;> omega

theorem cell_of {c : Contract} (e : c.regions = g.regions A p.data.length) {μ k l} (h : ∀ o < extent g A k, μ (addr β (p.data.length + k) o) = byteOf l o) (i) :
    CellIs β (c.all p) μ (p.data.length + k) i (l.getD i 0) := fun r hr j hj hh => by
  rw [h _ (has_lt e hr hh), byteOf_cell, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

theorem region_mem {c : Contract} (e : c.regions = g.regions A p.data.length) {r : Region} (lt : r.lo < r.hi)
    (h : r = ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩ ∨ r = ⟨p.data.length + 6, 0, g.out, true⟩) : r ∈ c.all p :=
  List.mem_append_right _ (by rcases h with rfl | rfl <;> simp_all [Call.regions])

theorem layout_mono {c c' : Contract} (L : Layout env p c' β) (a : c.aligns = c'.aligns)
    (h : ∀ r ∈ c.regions, ∃ r' ∈ c'.regions, r'.base = r.base ∧ r'.w = r.w ∧ r'.lo = r.lo ∧ r.hi ≤ r'.hi) : Layout env p c β := by
  have h' : ∀ r ∈ c.all p, ∃ r' ∈ c'.all p, r'.base = r.base ∧ r'.w = r.w ∧ r'.lo = r.lo ∧ r.hi ≤ r'.hi := fun r hr =>
    (List.mem_append.1 hr).elim (fun hr => ⟨r, List.mem_append_left _ hr, rfl, rfl, rfl, le_rfl⟩) fun hr => let ⟨r', a, b⟩ := h r hr; ⟨r', List.mem_append_right _ a, b⟩
  refine ⟨L.data, fun r hr => ?_, a ▸ L.align, fun r hr q hq w ne => ?_⟩
  · obtain ⟨r', a, b, -, -, d⟩ := h' r hr; have := L.nowrap r' a; rw [b] at this; omega
  · obtain ⟨r', a, b, c, d, e⟩ := h' r hr
    obtain ⟨q', a', b', -, d', e'⟩ := h' q hq
    have := L.sep r' a q' a' (c ▸ w) (by rwa [b, b'])
    rw [b, b', d, d'] at this; omega

theorem wl_length (l : List U64) : (wl l).length = l.length := List.length_map _
theorem packed_length (l n) : (packed l n).length = cellsOf n := by simp [packed]
theorem byteOf_take {l : List U64} {n o} (h : o < 8 * n) : byteOf (wl (l.take n)) o = byteOf (wl l) o := by
  simp only [byteOf, wl, List.map_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show o / 8 < n by omega)]

/-- Words that lie at the same place are the same. -/
theorem word_eq {μ b} {l : List U64} (h : WordsAt μ β b l) {k} (hk : k < l.length) {w} (e : ∀ j < 8, μ (addr β b (8 * k + j)) = byteOf [w] j) : (wl l).getD k 0 = w :=
  eq_of_bytes _ _ fun j hj => by rw [← e j hj, h _ (by omega), byteOf_cell (wl l), show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]

/-- The state at the call meets the premises of the contract of g. -/
theorem _root_.NistP.Small.Aeneas.Called.meets {c : Contract} {s prog m t a b out} (F : Fits g prog m t a b out) (md : modest g) (o : g.opens A p.data.length c)
    (k : Called env p A g.entry g.stack β s (prog.val.take most) m.val (t.val.take most) (a.val.take most) (b.val.take most) out.val) :
    Layout env p c β ∧ ∃ control more, c.Pre env p β (argsOf g.toRun m t a b ++ control :: wl m.val ++ packed out.val g.out ++ (returnAddress A s :: more)) s := by
  simp only [modest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at md
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, -⟩ := md
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, -⟩ := o
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  have lp : g.prog.length ≤ prog.val.length := by simpa [nl] using f1.length_le
  have lm : m.val.length = memoryWords := m.property
  simp only [Slice.length] at f3 f4 f5 f6
  refine ⟨layout_mono k.layout o3 fun r hr => ?_, (A.control.map s.reg).getD 0, A.saved.map s.reg, o1 ▸ k.rip, k.data, fun e he => ?_⟩
  · simp only [o2, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, nl, List.length_map, List.length_take] at hr ⊢
    obtain ⟨h, lt⟩ := hr
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, ⟨.inl rfl, lt⟩, rfl, rfl, rfl, le_rfl⟩
    · exact ⟨_, ⟨.inr (.inl rfl), lt⟩, rfl, rfl, rfl, le_rfl⟩
    · exact ⟨_, ⟨.inr (.inr (.inl rfl)), by dsimp only at *; omega⟩, rfl, rfl, rfl, by dsimp only; omega⟩
    · exact ⟨_, ⟨.inr (.inr (.inr (.inl rfl))), lt⟩, rfl, rfl, rfl, le_rfl⟩
    · exact ⟨_, ⟨.inr (.inr (.inr (.inr (.inl rfl)))), by dsimp only at *; omega⟩, rfl, rfl, rfl, by dsimp only; omega⟩
    · exact ⟨_, ⟨.inr (.inr (.inr (.inr (.inr (.inl rfl))))), by dsimp only at *; omega⟩, rfl, rfl, rfl, by dsimp only; omega⟩
    · exact ⟨_, ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), by dsimp only at *; omega⟩, rfl, rfl, rfl, by dsimp only; omega⟩
    · exact ⟨_, ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))), by dsimp only at *; omega⟩, rfl, rfl, rfl, by dsimp only; omega⟩
  generalize hx : argsOf g.toRun m t a b ++ _ :: wl m.val ++ packed out.val g.out ++ _ = x
  have at' (l : List W) (n : ℕ) (l1 l2 : List W) (e : x = l1 ++ (l ++ l2)) (h : l1.length = n) (j) (hj : j < l.length) : x.getD (n + j) 0 = l.getD j 0 := by
    rw [e, List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]; congr 1; omega
  have lw : (Small.words (wl m.val) g.memIn).length = g.memIn.length := by simp [Small.words]
  have lt : ((wl t.val).take g.tables).length = g.tables := by simp [wl_length, f3]
  have la : (argsOf g.toRun m t a b).length = g.atControl := by simp [argsOf, lw, lt, packed_length, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, Nat.add_assoc]
  have cells' (k n first l) (h : ∀ o < extent g A k, s.mem (addr β (p.data.length + k) o) = byteOf l o) (hl : ∀ j < n, x.getD (first + j) 0 = l.getD j 0) :
      ∀ e ∈ Call.cells (p.data.length + k) first n, Place.Is env β (c.all p) x [] s e := by
    simp only [Call.cells, List.forall_mem_map, List.mem_range]
    exact fun j hj => ⟨_, (hl j hj).symm, cell_of o2 h j⟩
  have bytes (l : List U8) (n k) (h : BytesAt s.mem β (p.data.length + k) (l.take most)) (hn : n ≤ most) (hl : n ≤ l.length) (o) (ho : o < n) : s.mem (addr β (p.data.length + k) o) = byteOf (packed l n) o := by
    rw [h o (by simp; omega), byteOf_packed ho (by omega), List.getElem_take]
  have mem (j) : CellIs β (c.all p) s.mem (p.data.length + 2) j ((wl m.val).getD j 0) := cell_of o2 (fun o ho => k.words.2.1 o (lm ▸ ho)) j
  simp only [o4, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc] at he
  rcases he with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨j, hj, rfl⟩ | he | he | he | he
  · exact k.sp
  · exact (k.args e he).trans (BitVec.add_zero _).symm
  · exact k.fixed e he
  · have := at' [(A.control.map s.reg).getD 0] _ _ (wl m.val ++ packed out.val g.out ++ _) (by simp only [← hx, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]; rfl) la 0 (by simp)
    simp only [Option.mem_toList] at he
    exact (show s.reg e = _ by simp [he]).trans this.symm
  · have := at' [returnAddress A s] g.nArg _ _ (by rw [← hx]; rfl) (by simp [la, wl_length, lm, packed_length, Call.nArg]; omega) 0 (by simp)
    unfold Call.back returnAddress at *
    split <;> rename_i l <;> simp only [l] at this
    · exact this.symm
    · refine ⟨_, this.symm, fun r _ j hj _ => ?_⟩
      have := word_byte s.mem (s.reg A.sp) 8 0 j hj (by omega)
      simp only [List.getD_cons_zero]
      rw [← this, k.sp, addr, show 8 * (g.stack / 8) = g.stack by omega, BitVec.add_assoc, ← BitVec.ofNat_add]; simp
  · have he := List.mem_zipIdx_iff_getElem?.1 he
    have := at' (A.saved.map s.reg) (g.nArg + 1) (argsOf g.toRun m t a b ++ _ :: wl m.val ++ packed out.val g.out ++ [returnAddress A s]) [] (by simp only [← hx, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]; rfl)
      (by simp [la, wl_length, lm, packed_length, Call.nArg]; omega) e.2 (by simpa using (List.getElem?_eq_some_iff.1 he).1)
    exact (show s.reg e.1 = _ by simp [he]).trans this.symm
  · have he := List.mem_zipIdx_iff_getElem?.1 he
    refine ⟨_, ?_, cell_of o2 (l := wl prog.val) (fun o ho => ?_) e.2⟩
    · obtain ⟨r, hr⟩ := f1
      have : (nl prog.val)[e.2]? = some e.1 := by rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he]
      simp only [nl, List.getElem?_map, Option.map_eq_some_iff] at this
      obtain ⟨w, h1, h2⟩ := this
      simp only [Val.Is, wl, h1, ← h2, List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some, Option.getD_some]; exact (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _) |>.symm
    · simp only [extent, List.getD_cons_succ, List.getD_cons_zero] at ho
      rw [k.words.1 o (by simp; omega), byteOf_take (by omega)]
  · refine ⟨_, ?_, mem j⟩
    have hj := List.mem_range.1 hj
    cases h : g.known.get j with
    | none => exact (at' (wl m.val) (g.atControl + 1) (argsOf g.toRun m t a b ++ [_]) (packed out.val g.out ++ _) (by simp only [← hx, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]; rfl) (by simp [la]) j (by rwa [wl_length, lm])).symm
    | some v =>
      rcases known_spec g h with ⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩
      · have := at' (Small.words (wl m.val) g.memIn) 0 [] _ (by simp [← hx, argsOf]; rfl) rfl i (lw ▸ (List.getElem?_eq_some_iff.1 hi).1)
        rw [Nat.zero_add] at this
        exact (show _ = _ by simp [Small.words, hi]).trans this.symm
      · have := f2 _ hv
        simp only [nl, List.getElem?_map, Option.map_eq_some_iff] at this
        obtain ⟨w, h1, h2⟩ := this
        simp only [Val.Is, wl, h1, ← h2, List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some, Option.getD_some]; exact (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _) |>.symm
  · refine cells' 3 _ _ (wl t.val) (fun o ho => ?_) (fun j hj => ?_) e he
    · simp only [extent, List.getD_cons_succ, List.getD_cons_zero] at ho
      rw [k.words.2.2 o (by simp; omega), byteOf_take (by omega)]
    · rw [at' ((wl t.val).take g.tables) g.tableAt _ _ (by simp [← hx, argsOf]; rfl) lw j (by omega)]; simp [hj]
  · exact cells' 4 _ _ _ (bytes _ _ 4 k.bytes.1 m3 f4) (fun j hj => at' _ _ (Small.words (wl m.val) g.memIn ++ (wl t.val).take g.tables) _ (by simp [← hx, argsOf]; rfl) (by simp [lw, lt, Run.in0At, Run.tableAt]) j (by rwa [packed_length])) e he
  · exact cells' 5 _ _ _ (bytes _ _ 5 k.bytes.2.1 m4 f5) (fun j hj => at' _ _ (Small.words (wl m.val) g.memIn ++ (wl t.val).take g.tables ++ packed a.val g.in0) _ (by simp [← hx, argsOf]; rfl)
      (by simp [lw, lt, packed_length, Run.in1At, Run.in0At, Run.tableAt, Nat.add_assoc]) j (by rwa [packed_length])) e he
  · exact cells' 6 _ _ _ (bytes _ _ 6 (by rw [List.take_of_length_le (by omega)]; exact k.bytes.2.2) m5 f6.ge) (fun j hj => at' (packed out.val g.out) _ (argsOf g.toRun m t a b ++ _ :: wl m.val) _ (by simp only [← hx, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]; rfl)
      (by simp [la, wl_length, lm]; omega) j (by rwa [packed_length])) e he

theorem addr_toNat {b o} (h : (β b).toNat + o < 2 ^ 64) : (addr β b o).toNat = (β b).toNat + o := by
  rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < _ by omega), Nat.mod_eq_of_lt h]

theorem lookup_mem {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

/-- A cell of the memory that the postcondition names with its old value only, or not at all, keeps its bytes. -/
theorem kept {c : Contract} {x y s s' k} (o2 : c.regions = g.regions A p.data.length) (o4 : c.pre = g.pre A p.data.length) (L : Layout env p c β) (pre : c.Pre env p β x s)
    (post : c.Post env p β x y s s') (hk : k < memoryWords) (h : ∀ v, (Place.cell (p.data.length + 2) k, v) ∈ c.post → (g.known.get k).getD (.inp (g.atControl + 1 + k)) = v) (j) (hj : j < 8) :
    s'.mem (addr β (p.data.length + 2) (8 * k + j)) = s.mem (addr β (p.data.length + 2) (8 * k + j)) := by
  have R := region_mem (r := ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩) o2 (by simp [memoryWords]) (.inl rfl)
  have has : Region.Has ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩ (p.data.length + 2) (8 * k + j) := ⟨rfl, by simp, by dsimp only; omega⟩
  refine (post.mem _).elim id fun ⟨r, hr, w, o, ⟨_, lo, hi⟩, e, v, hv⟩ => ?_
  have hr := List.mem_append_right (dataRegions 0 p.data) hr
  have n1 := L.nowrap _ R
  have n2 := L.nowrap r hr
  have e := congrArg BitVec.toNat e
  dsimp only at n1
  rw [addr_toNat (by omega), addr_toNat (by omega)] at e
  have b : r.base = p.data.length + 2 := by
    by_contra ne
    have := L.sep r hr _ R w ne
    dsimp only at this; omega
  rw [b] at e hv
  rw [show o / 8 = k by omega] at hv
  obtain ⟨w1, a1, b1⟩ := post.places _ hv
  obtain ⟨w2, a2, b2⟩ := pre.places (.cell (p.data.length + 2) k, v) (by
    simp only [o4, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc]
    iterate 7 right
    exact .inl ⟨k, List.mem_range.2 hk, by rw [h v hv]⟩)
  rw [b1 _ R j hj has, b2 _ R j hj has]
  rw [← h v hv] at a1 a2
  cases e : g.known.get k with
  | none => rw [e] at a1 a2; rw [show w1 = _ from a1, show w2 = _ from a2]
  | some v => rcases known_spec g e with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rw [e] at a1 a2 <;> rw [show w1 = _ from a1, show w2 = _ from a2]

/-- A call with room for S bytes is one with room for fewer. -/
theorem _root_.NistP.Small.Aeneas.Calls.less {entry S n run prog m t a b out} (h : Calls env p A entry S run prog m t a b out) (n0 : 0 < n) (le : n ≤ S) (md : (S - n) % 16 = 0) :
    Calls env p A entry n run prog m t a b out := fun o => by
  obtain ⟨β, s, u, k, ends⟩ := h o
  let γ (j : ℕ) : W := if j = p.data.length then β j + .ofNat 64 (S - n) else β j
  have off (j) (h : j ≠ p.data.length) : γ j = β j := if_neg h
  have ad (j o) (h : j ≠ p.data.length) : addr γ j o = addr β j o := by rw [addr, off j h, addr]
  have W {j l μ} (h : WordsAt μ β (p.data.length + (j + 1)) l) : WordsAt μ γ (p.data.length + (j + 1)) l := fun o q => by rw [ad _ o (by omega)]; exact h o q
  have B {j l μ} (h : BytesAt μ β (p.data.length + (j + 1)) l) : BytesAt μ γ (p.data.length + (j + 1)) l := fun o q => by rw [ad _ o (by omega)]; exact h o q
  have big : (β p.data.length).toNat + S ≤ 2 ^ 64 := k.layout.nowrap ⟨_, 0, S, true⟩ (List.mem_append_right _ (by simp [Call.regions]; omega))
  have at' : (γ p.data.length).toNat = (β p.data.length).toNat + (S - n) := by
    simp only [γ, if_true, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  generalize hg : ({ prog := nl (prog.val.take most), consts := [], tables := (t.val.take most).length, in0 := (a.val.take most).length, in1 := (b.val.take most).length, out := out.val.length } : Run) = r
  have L : Layout env p ⟨entry, Call.regions ⟨r, entry, S, []⟩ A p.data.length, Call.aligns ⟨r, entry, S, []⟩ A p.data.length, [], [], .any, []⟩ β := hg ▸ k.layout
  have up (x) (hx : x ∈ dataRegions 0 p.data ++ Call.regions ⟨r, entry, n, []⟩ A p.data.length) : ∃ y ∈ dataRegions 0 p.data ++ Call.regions ⟨r, entry, S, []⟩ A p.data.length,
      y.base = x.base ∧ y.w = x.w ∧ (β y.base).toNat + y.lo ≤ (γ x.base).toNat + x.lo ∧ (γ x.base).toNat + x.hi = (β y.base).toNat + y.hi := by
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨i, d, e, rfl⟩ := dataRegions_mem h
      have := (List.getElem?_eq_some_iff.1 e).1
      exact ⟨_, List.mem_append_left _ h, rfl, rfl, by rw [off _ (by simp; omega)], by rw [off _ (by simp; omega)]⟩
    · simp only [Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
      obtain ⟨h, lt⟩ := h
      rcases h with rfl | rfl | h
      · exact ⟨⟨_, 0, S, true⟩, List.mem_append_right _ (by simp [Call.regions]; omega), rfl, rfl, by simp only [at']; omega, by simp only [at']; omega⟩
      · exact ⟨⟨_, S, S + Call.above A, false⟩, List.mem_append_right _ (by simp [Call.regions] at lt ⊢; omega), rfl, rfl, by simp only [at']; omega, by simp only [at']; omega⟩
      · have ne : x.base ≠ p.data.length := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        exact ⟨x, List.mem_append_right _ (by simp only [Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]; exact ⟨.inr (.inr h), lt⟩), rfl, rfl, by rw [off _ ne], by rw [off _ ne]⟩
  refine ⟨γ, s, u, ⟨hg ▸ ⟨fun j d e => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy w ne => ?_⟩, k.rip, fun j d e o ho => ?_, ?_, fun e he => ?_, k.fixed, ?_, ?_⟩, fun q s' e hr ret => ?_⟩
  · rw [off j (List.getElem?_eq_some_iff.1 e).1.ne]; exact L.data j d e
  · obtain ⟨y, a, -, -, -, e⟩ := up x hx; exact e ▸ L.nowrap y a
  · have h1 := L.align _ List.mem_cons_self
    have h2 := L.align _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Call.aligns, List.mem_cons, List.not_mem_nil, or_false] at hx h1 h2
    rcases hx with rfl | rfl
    · simp only [at']; omega
    · simp only [off _ (show p.data.length + 2 ≠ _ by omega)]; exact h2
  · obtain ⟨x', a, b, c, d, e⟩ := up x hx
    obtain ⟨y', a', b', -, d', e'⟩ := up y hy
    have := L.sep x' a y' a' (c ▸ w) (by rwa [b, b'])
    omega
  · rw [ad j o (List.getElem?_eq_some_iff.1 e).1.ne]; exact k.data j d e o ho
  · rw [k.sp]; simp only [γ, if_true, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel le]
  · rw [off _ (by omega)]; exact k.args e he
  · exact ⟨W k.words.1, W k.words.2.1, W k.words.2.2⟩
  · exact ⟨B k.bytes.1, B k.bytes.2.1, B k.bytes.2.2⟩
  · obtain ⟨y, y0, y1, y2, y3, y4⟩ := ends q s' e hr ⟨ret.rip, ret.sp, ret.saved, ret.control, fun a => (ret.rest a).imp_right fun ⟨x, hx, o, ho, e⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨(0, S), by simp, S - n + o, by simp only at ho ⊢; omega, by simp only [e, addr, γ, Nat.add_zero, if_true, BitVec.add_assoc, ← BitVec.ofNat_add]⟩
      · exact ⟨(2, _), by simp, o, ho, e.trans (ad _ o (by omega))⟩
      · exact ⟨(6, _), by simp, o, ho, e.trans (ad _ o (by omega))⟩⟩
    exact ⟨y, y0, y1, W y2, B y3, y4⟩

theorem _root_.NistP.Small.Aeneas.Calls.acts {run c f prog m t a b out} (ext : Calls env p A g.entry g.stack run prog m t a b out) (md : modest g)
    (v : ∀ β x s u, Layout env p c β → c.Pre env p β x s → ∃ n s' e, Isa.Core.run env n u s = some (s', e) ∧ c.Post env p β x (f x) s s')
    (o : g.opens A p.data.length c) (r : g.returns A p.data.length c) : Acts run g (g.secret = false ∨ g.unwritten p.data.length c) f prog m t a b out := by
  intro F
  have md' := md
  simp only [modest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at md'
  obtain ⟨β, s, u, k, ends⟩ := ext (F.out ▸ md'.1.1.2)
  obtain ⟨L, control, more, pre⟩ := k.meets F md o
  obtain ⟨n, s', e, hr, post⟩ := v β _ s u L pre
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  simp only [Call.returns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at r
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, r4⟩, r5⟩, r6⟩, r3⟩ := r
  have back := post.rip
  have lm (m : machine.Memory) : m.val.length = memoryWords := m.property
  rw [r2, Val.Is, List.getD_append_right _ _ _ _ (by
    simp [argsOf, Small.words, wl_length, packed_length, lm, Call.nArg, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, F.tables]; omega), show g.nArg - _ = 0 by
    simp [argsOf, Small.words, wl_length, packed_length, lm, Call.nArg, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, F.tables]; omega] at back
  have ret : Returned p A g.stack β s s' out.length := by
    refine ⟨back, ?_, fun l hl => ?_, fun l hl => ?_, fun x => (post.mem x).imp_right ?_⟩
    · rw [show s'.reg _ = _ from post.places _ (lookup_mem r4), k.sp, BitVec.ofNat_add, BitVec.add_assoc]
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
      have z := List.mem_zipIdx_iff_getElem?.2 (show A.saved[(l, i).2]? = some (l, i).1 from hi)
      exact (post.places _ (lookup_mem (r5 _ z))).trans (pre.places (.reg l, .inp (g.nArg + 1 + i)) (by
        simp only [o.1.2, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc]; iterate 5 right
        exact .inl ⟨_, z, rfl⟩)).symm
    · have p0 : s.reg l = _ := pre.places (.reg l, .inp g.atControl) (by
        simp only [o.1.2, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc]; iterate 3 right
        exact .inl ⟨l, by simpa using hl, rfl⟩)
      rw [Option.mem_def.1 hl, Option.all_some] at r6
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at r6
      rcases r6 with q | q <;> rw [show s'.reg l = _ from post.places _ (lookup_mem q), ← p0]
      simp [lowWith, W.ext]
    · rintro ⟨r, hr, w, i, ⟨-, -, hi⟩, e, -⟩
      simp only [o.1.1.1.2, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | cases w | skip
      exacts [⟨(0, _), by simp, i, hi, e⟩, ⟨(2, _), by simp, i, hi, e⟩, ⟨(6, _), by simp, i, F.out ▸ hi, e⟩]
  obtain ⟨y, ey, y1, y2, y3, y4⟩ := ends n s' e hr ret
  refine ⟨control, returnAddress A s :: more, ey ▸ (spec_ok _).2 ?_⟩
  generalize argsOf g.toRun m t a b ++ _ :: wl m.val ++ packed out.val g.out ++ _ = x at *
  have res (pl i) (h : (g.outs A p.data.length)[i]? = some pl) : Place.Is env β (c.all p) x (f x) s' (pl, .out i) :=
    post.places _ (lookup_mem (r3 (pl, i) (List.mem_zipIdx_iff_getElem?.2 h)))
  have R := region_mem (r := ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩) o.1.1.1.2 (by simp [memoryWords]) (.inl rfl)
  refine ⟨by rw [y1, show s'.reg _ = _ from res (.reg A.status) 0 rfl], y4, fun i hi => ?_, fun j hj => ?_, fun keep c hc => ?_⟩
  · have lt : i < g.out := by have := F.out; simp only [Slice.length] at *; omega
    have : i / 8 < cellsOf g.out := by unfold cellsOf; omega
    obtain ⟨w, rfl, h⟩ := res (.cell (p.data.length + 6) (i / 8)) (1 + i / 8) (by simp [Call.outs, Nat.add_comm 1, List.getElem?_append_left, this])
    have := h _ (region_mem (r := ⟨_, 0, g.out, true⟩) o.1.1.1.2 (by dsimp only; omega) (.inr rfl)) (i % 8) (by omega) ⟨rfl, by simp, by dsimp only; omega⟩
    rw [← y3 i hi, byteOf_cell, Prep.tail_getD, ← this, Nat.div_add_mod]
  · have lt := md'.2 _ (List.getElem_mem hj)
    obtain ⟨w, rfl, h⟩ := res (.cell (p.data.length + 2) g.memOut[j]) (1 + cellsOf g.out + j) (by simp [Call.outs, Nat.add_assoc, Nat.add_comm 1, List.getElem?_append_right, hj])
    exact word_eq y2 (lm _ ▸ lt) fun i hi => h _ R i hi ⟨rfl, by simp, by dsimp only; omega⟩
  · by_cases lt : c < memoryWords; swap
    · rw [List.getElem?_eq_none (by rw [lm]; omega), List.getElem?_eq_none (by rw [lm]; omega)]
    have := word_eq y2 (lm _ ▸ lt) (w := (wl m.val).getD c 0) fun i hi => by
      rw [kept o.1.1.1.2 o.1.2 L pre post lt ?_ i hi, k.words.2.1 _ (by rw [lm]; omega), byteOf_cell, show (8 * c + i) / 8 = c by omega, show (8 * c + i) % 8 = i by omega]
      intro v hv
      rcases keep with keep | keep
      · simp only [keep, Bool.false_or, List.all_eq_true, Option.isNone_iff_eq_none] at r1
        by_contra ne
        exact placeTrie_none (r1 c hc) (List.mem_filterMap.2 ⟨_, hv, by simp [ne]⟩)
      · simp only [Call.unwritten, List.all_eq_true, Option.isNone_iff_eq_none] at keep
        exact absurd (List.mem_map_of_mem (f := (·.1)) hv) (placeTrie_none (keep c hc))
    have l1 : c < y.2.1.val.length := lm _ ▸ lt
    have l2 : c < m.val.length := lm _ ▸ lt
    simp only [wl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2, Option.map_some, Option.getD_some] at this ⊢
    exact congrArg some (UScalar.eq_of_val_eq (congrArg BitVec.toNat this))

theorem _root_.NistP.Small.Aeneas.Calls.performs {run i f prog m t a b out} (ext : Calls env p A g.entry g.stack run prog m t a b out) (md : modest g) (h : Performs env p A g i f) :
    Acts run g (g.secret = false ∨ 100 ≤ i) f prog m t a b out := by
  obtain ⟨c, v, o, r, u⟩ := h
  have q := ext.acts (c := c) (f := f) md (fun β x s u L pre => ?_) o r
  · exact fun F => let ⟨c, more, h⟩ := q F; ⟨c, more, spec_mono h fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k => h.2.2.2.2 (k.imp_right u)⟩⟩
  have less (l) : Layout env p { c with regions := apartFrom l c.regions } β := layout_mono L rfl fun r hr => ⟨r, (List.mem_filter.1 hr).1, rfl, rfl, rfl, le_rfl⟩
  rcases v with ⟨T, v⟩ | ⟨⟨T, v⟩, -⟩
  · obtain ⟨n, s', a, b, -⟩ := v β x s u (less _) (less _) pre; exact ⟨n, s', _, a, b⟩
  · obtain ⟨n, s', a, b, -⟩ := v β x s u L pre trivial; exact ⟨n, s', _, a, b⟩

/-- The call ends and returns. -/
def Ends (env : Env) (p : Program) (A : Abi) (g : Call) : Prop := ∃ c f, Isa.Valid env p c f (fun _ => True) ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c

theorem _root_.NistP.Small.Aeneas.Calls.ends {run prog m t a b out} (ext : Calls env p A g.entry g.stack run prog m t a b out) (md : modest g) (h : Ends env p A g) (F : Fits g prog m t a b out) :
    run prog m t (a, b) out ⦃ _ => True ⦄ := by
  obtain ⟨c, _, ⟨T, v⟩, o, r⟩ := h
  obtain ⟨_, _, h⟩ := ext.acts md (fun β x s u L pre => let ⟨n, s', a, b, _⟩ := v β x s u L pre trivial; ⟨n, s', _, a, b⟩) o r F
  exact spec_mono h fun _ _ => trivial

end NistP.Small.Aeneas.Join
