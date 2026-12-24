import NistP.Small.Across.Left
/-! # From the entry of the code to the premises of a contract, and from its end to what lies in memory -/
namespace NistP.Small.Across
variable [Paces]
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi Aeneas Aeneas.Join

variable {env : Env} {p : Program} {g : Call} {c : Contract} {z : Place} {control : W} {x : Handed} {s : State}

/-- x fits the call g. -/
structure Handed.For (x : Handed) (g : Call) : Prop where
  prog : x.prog = g.prog
  sizes : x.tables.length = g.tables ∧ x.n0 = g.in0 ∧ x.n1 = g.in1 ∧ x.n = g.out ∧ x.in0.length = cellsOf g.in0 ∧ x.in1.length = cellsOf g.in1 ∧ x.out.length = cellsOf g.out
  mem : x.mem.length = memoryWords
  consts : ∀ e ∈ g.consts, x.mem.getD e.1 0 = .ofNat 64 e.2
  eight : g.stack % 8 = 0

theorem Entered.layouts (F : x.For g) (o : g.opens z.A p.data.length c) (k : Entered env p g.entry g.stack z control x s) :
    Layout env p { c with regions := apartFrom [p.data.length + 6] c.regions } z.β ∧ Layout env p { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } z.β := by
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨-, o2⟩, o3⟩, -⟩, -⟩ := o
  obtain ⟨f1, ⟨f2, f3, f4, f5, -⟩, -⟩ := F
  have L := k.layout
  simp only [List.forall_mem_cons, Handed.call, Call.regions, Call.aligns, f1, f2, f3, f4, f5] at L
  have one {l} (h : Layout env p ⟨g.entry, apartFrom l (g.regions z.A p.data.length), g.aligns z.A p.data.length, [], [], .any, []⟩ z.β) : Layout env p { c with regions := apartFrom l c.regions } z.β :=
    layout_mono h o3 fun r hr => ⟨r, o2 ▸ hr, rfl, rfl, rfl, le_rfl⟩
  exact ⟨one L.1, one L.2.1⟩

theorem all_length (F : x.For g) : (x.all g.toRun control).length = g.nArg := by
  obtain ⟨-, ⟨f2, -, -, -, f6, f7, f8⟩, lm, -⟩ := F
  simp [Handed.all, Small.words, f2, f6, f7, f8, lm, Call.nArg, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt]; omega

theorem Entered.pre (F : x.For g) (o : g.opens z.A p.data.length c) (k : Entered env p g.entry g.stack z control x s) :
    c.Pre env p z.β (x.all g.toRun control ++ z.back :: z.saved) s := by
  have ln := all_length (control := control) F
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, -⟩ := o
  obtain ⟨f1, ⟨f2, f3, f4, f5, f6, f7, f8⟩, lm, fc, m6⟩ := F
  refine ⟨o1 ▸ k.rip, k.data, fun e he => ?_⟩
  generalize hx : x.all g.toRun control ++ _ = X
  have at' (l : List W) (n : ℕ) (l1 l2 : List W) (e : X = l1 ++ (l ++ l2)) (h : l1.length = n) (j) (hj : j < l.length) : X.getD (n + j) 0 = l.getD j 0 := by
    rw [e, List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]; congr 1; omega
  have lw : (Small.words x.mem g.memIn).length = g.memIn.length := by simp [Small.words]
  have la : (Small.words x.mem g.memIn ++ x.tables ++ x.in0 ++ x.in1).length = g.atControl := by
    simp [lw, f2, f6, f7, Call.atControl, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, Nat.add_assoc]
  have cells' (k n first l) (h : ∀ o < extent g z.A k, s.mem (addr z.β (p.data.length + k) o) = byteOf l o) (hl : ∀ j < n, X.getD (first + j) 0 = l.getD j 0) :
      ∀ e ∈ Call.cells (p.data.length + k) first n, Isa.Place.Is env z.β (c.all p) X [] s e := by
    simp only [Call.cells, List.forall_mem_map, List.mem_range]
    exact fun j hj => ⟨_, (hl j hj).symm, cell_of o2 h j⟩
  have mem (j) : CellIs z.β (c.all p) s.mem (p.data.length + 2) j (x.mem.getD j 0) := cell_of (k := 2) o2 (fun o ho => k.words.2.1 o ho) j
  simp only [o4, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc] at he
  rcases he with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨j, hj, rfl⟩ | he | he | he | he
  · exact k.sp
  · exact (k.args e he).trans (BitVec.add_zero _).symm
  · exact k.fixed e he
  · have := at' [control] _ _ (x.mem ++ x.out ++ _) (by simp only [← hx, Handed.all, List.append_assoc, List.cons_append, List.nil_append]; rfl) la 0 (by simp)
    simp only [Option.mem_toList] at he
    exact (k.kept.2.2 e he).trans this.symm
  · have := at' [z.back] g.nArg _ _ (by rw [← hx]; rfl) ln 0 (by simp)
    have b := k.kept.1
    unfold Call.back returnAddress at *
    split <;> rename_i l <;> simp only [l] at b
    · exact b.trans this.symm
    · refine ⟨_, this.symm, fun r _ j hj _ => ?_⟩
      have := word_byte s.mem (s.reg z.A.sp) 8 0 j hj (by omega)
      simp only [List.getD_cons_zero]
      rw [← b, ← this, k.sp, addr, show 8 * (g.stack / 8) = g.stack by omega, BitVec.add_assoc, ← BitVec.ofNat_add]; simp
  · have he := List.mem_zipIdx_iff_getElem?.1 he
    have := at' z.saved (g.nArg + 1) (x.all g.toRun control ++ [z.back]) [] (by simp [← hx]) (by simp [ln]) e.2 (by simpa [← k.kept.2.1] using (List.getElem?_eq_some_iff.1 he).1)
    exact (show s.reg e.1 = _ by simp [← k.kept.2.1, he]).trans this.symm
  · have he := List.mem_zipIdx_iff_getElem?.1 he
    exact ⟨_, by simp [Val.Is, f1, he], cell_of o2 (l := x.prog.map (.ofNat 64)) (fun o ho => k.words.1 o (by simpa [extent, f1] using ho)) e.2⟩
  · refine ⟨_, ?_, mem j⟩
    have hj := List.mem_range.1 hj
    cases h : g.known.get j with
    | none => exact (at' x.mem (g.atControl + 1) (Small.words x.mem g.memIn ++ x.tables ++ x.in0 ++ x.in1 ++ [control]) (x.out ++ _) (by simp only [← hx, Handed.all, List.append_assoc, List.cons_append, List.nil_append]; rfl) (by rw [List.length_append, la]; rfl) j (by omega)).symm
    | some v =>
      rcases known_spec g h with ⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩
      · have := at' (Small.words x.mem g.memIn) 0 [] _ (by simp only [← hx, Handed.all, List.append_assoc, List.nil_append]; rfl) rfl i (lw ▸ (List.getElem?_eq_some_iff.1 hi).1)
        rw [Nat.zero_add] at this
        exact (show _ = _ by simp [Small.words, hi]).trans this.symm
      · exact fc _ hv
  · exact cells' 3 _ _ x.tables (fun o ho => k.words.2.2 o (by simpa [extent, f2] using ho))
      (fun j hj => at' _ _ _ _ (by simp only [← hx, Handed.all, List.append_assoc]; rfl) lw j (by omega)) e he
  · exact cells' 4 _ _ x.in0 (fun o ho => k.bytes.1 o (by simpa [extent, f3] using ho))
      (fun j hj => at' _ _ (Small.words x.mem g.memIn ++ x.tables) _ (by simp only [← hx, Handed.all, List.append_assoc]; rfl) (by simp [lw, f2, Run.in0At, Run.tableAt]) j (by omega)) e he
  · exact cells' 5 _ _ x.in1 (fun o ho => k.bytes.2.1 o (by simpa [extent, f4] using ho))
      (fun j hj => at' _ _ (Small.words x.mem g.memIn ++ x.tables ++ x.in0) _ (by simp only [← hx, Handed.all, List.append_assoc]; rfl) (by simp [lw, f2, f6, Run.in1At, Run.in0At, Run.tableAt, Nat.add_assoc]) j (by omega)) e he
  · exact cells' 6 _ _ x.out (fun o ho => k.bytes.2.2 o (by simpa [extent, f5] using ho))
      (fun j hj => at' _ _ (Small.words x.mem g.memIn ++ x.tables ++ x.in0 ++ x.in1 ++ control :: x.mem) _ (by simp only [← hx, Handed.all, List.append_assoc, List.cons_append]; rfl) (by rw [List.length_append, la]; simp [lm]; omega) j (by omega)) e he

variable {y : List W} {s' : State}

theorem returned (F : x.For g) (o : g.opens z.A p.data.length c) (r : g.returns z.A p.data.length c) (k : Entered env p g.entry g.stack z control x s)
    (post : c.Post env p z.β (x.all g.toRun control ++ z.back :: z.saved) y s s') : Returned p z.A g.stack z.β s s' x.n := by
  have pre := k.pre F o
  have ln := all_length (control := control) F
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  simp only [Call.returns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at r
  obtain ⟨⟨⟨⟨⟨-, r2⟩, r4⟩, r5⟩, r6⟩, -⟩ := r
  have back := post.rip
  rw [r2, Val.Is, List.getD_append_right _ _ _ _ ln.le, ln, Nat.sub_self] at back
  refine ⟨back.trans k.kept.1.symm, ?_, fun l hl => ?_, fun l hl => ?_, fun a => (post.mem a).imp_right ?_⟩
  · rw [show s'.reg _ = _ from post.places _ (Join.lookup_mem r4), k.sp, BitVec.ofNat_add, BitVec.add_assoc]
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
    have q := List.mem_zipIdx_iff_getElem?.2 (show z.A.saved[(l, i).2]? = some (l, i).1 from hi)
    exact (post.places _ (Join.lookup_mem (r5 _ q))).trans (pre.places (.reg l, .inp (g.nArg + 1 + i)) (by
      simp only [o.1.2, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc]; iterate 5 right
      exact .inl ⟨_, q, rfl⟩)).symm
  · have p0 : s.reg l = _ := pre.places (.reg l, .inp g.atControl) (by
      simp only [o.1.2, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc]; iterate 3 right
      exact .inl ⟨l, by simpa using hl, rfl⟩)
    rw [Option.mem_def.1 hl, Option.all_some] at r6
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at r6
    rcases r6 with q | q <;> rw [show s'.reg l = _ from post.places _ (Join.lookup_mem q), ← p0]
    simp [lowWith, W.ext]
  · rintro ⟨r, hr, w, i, ⟨-, -, hi⟩, e, -⟩
    simp only [o.1.1.1.2, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | cases w | skip
    exacts [⟨(0, _), by simp, i, hi, e⟩, ⟨(2, _), by simp, i, hi, e⟩, ⟨(6, _), by simp, i, F.sizes.2.2.2.1 ▸ hi, e⟩]

/-- Word k of the memory. -/
def WordIs (p : Program) (μ : Mem) (β : ℕ → W) (k : ℕ) (w : W) : Prop := ∀ j < 8, μ (addr β (p.data.length + 2) (8 * k + j)) = byteOf [w] j

theorem WordIs.of {μ β l k w} (h : Lies μ β (p.data.length + 2) (8 * memoryWords) l) (hk : k < memoryWords) (e : WordIs p μ β k w) : l.getD k 0 = w :=
  eq_of_bytes _ _ fun j hj => by rw [← e j hj, h _ (by omega), byteOf_cell l, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]

theorem named {A β X k v} (o : c.regions = g.regions A p.data.length) (post : c.Post env p β X y s s') (hk : k < memoryWords) (h : (Isa.Place.cell (p.data.length + 2) k, v) ∈ c.post) :
    ∃ w, v.Is env β X y w ∧ WordIs p s'.mem β k w :=
  let ⟨w, a, b⟩ := post.places _ h
  ⟨w, a, fun j hj => b _ (region_mem (r := ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩) o (by simp [memoryWords]) (.inl rfl)) j hj ⟨rfl, by simp, by dsimp only; omega⟩⟩

/-- A word that the postcondition does not name keeps its bytes. -/
theorem untold {A β X k} (o : c.regions = g.regions A p.data.length) (L : Layout env p { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } β)
    (post : c.Post env p β X y s s') (hk : k < memoryWords) (h : ∀ v, (Isa.Place.cell (p.data.length + 2) k, v) ∉ c.post) (j) (hj : j < 8) :
    s'.mem (addr β (p.data.length + 2) (8 * k + j)) = s.mem (addr β (p.data.length + 2) (8 * k + j)) := by
  have inside {r : Region} (hr : r ∈ c.regions) (w : r.w = true) : r ∈ Contract.all { c with regions := apartFrom [p.data.length + 4, p.data.length + 5] c.regions } p := by
    refine List.mem_append_right _ (List.mem_filter.2 ⟨hr, ?_⟩)
    simp only [o, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | cases w; done | simp
  have R := inside (r := ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩) (by simp [o, Call.regions, memoryWords]) rfl
  refine (post.mem _).elim id fun ⟨r, hr, w, i, ⟨_, lo, hi⟩, e, v, hv⟩ => ?_
  have n1 := L.nowrap _ R
  have n2 := L.nowrap r (inside hr w)
  have e := congrArg BitVec.toNat e
  dsimp only at n1
  rw [Join.addr_toNat (by omega), Join.addr_toNat (by omega)] at e
  have b : r.base = p.data.length + 2 := by
    by_contra ne
    have := L.sep r (inside hr w) _ R w ne
    dsimp only at this; omega
  rw [b] at e hv
  exact absurd (show i / 8 = k by omega ▸ hv) (h v)

theorem old_word (k' : Entered env p g.entry g.stack z control x s) {k} (hk : k < memoryWords) : WordIs p s.mem z.β k (x.mem.getD k 0) := fun j hj => by
  rw [k'.words.2.1 _ (by omega), byteOf_cell x.mem, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]

/-- A word that the postcondition names with its old value only, or not at all, stays. -/
theorem stays (F : x.For g) (o : g.opens z.A p.data.length c) (k' : Entered env p g.entry g.stack z control x s) (post : c.Post env p z.β (x.all g.toRun control ++ z.back :: z.saved) y s s')
    {k} (hk : k < memoryWords) (h : ∀ v, (Isa.Place.cell (p.data.length + 2) k, v) ∈ c.post → (g.known.get k).getD (.inp (g.atControl + 1 + k)) = v) : WordIs p s'.mem z.β k (x.mem.getD k 0) := by
  have pre := k'.pre F o
  have L := (k'.layouts F o).2
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  by_cases n : ∃ v, (Isa.Place.cell (p.data.length + 2) k, v) ∈ c.post
  · obtain ⟨v, hv⟩ := n
    obtain ⟨w, a1, b1⟩ := named o.1.1.1.2 post hk hv
    obtain ⟨w2, a2, b2⟩ := pre.places (.cell (p.data.length + 2) k, v) (by
      simp only [o.1.2, Call.pre, List.mem_cons, List.mem_append, List.mem_map, or_assoc]
      iterate 7 right
      exact .inl ⟨k, List.mem_range.2 hk, by rw [h v hv]⟩)
    have e2 : x.mem.getD k 0 = w2 := WordIs.of k'.words.2.1 hk fun j hj => b2 _ (region_mem (r := ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩) o.1.1.1.2 (by simp [memoryWords]) (.inl rfl)) j hj ⟨rfl, by simp, by dsimp only; omega⟩
    have : w = w2 := by
      rw [← h v hv] at a1 a2
      cases e : g.known.get k with
      | none => rw [e] at a1 a2; exact (show w = _ from a1).trans (show w2 = _ from a2).symm
      | some u => rcases known_spec g e with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rw [e] at a1 a2 <;> exact (show w = _ from a1).trans (show w2 = _ from a2).symm
    exact e2 ▸ this ▸ b1
  · exact fun j hj => (untold o.1.1.1.2 L post hk (fun v hv => n ⟨v, hv⟩) j hj).trans (old_word k' hk j hj)

/-- The results, where the call names them. -/
theorem results {A β X} (o : g.opens A p.data.length c) (r : g.returns A p.data.length c) (post : c.Post env p β X y s s') :
    s'.reg A.status = y.getD 0 0 ∧ Lies s'.mem β (p.data.length + 6) g.out y.tail ∧
      ∀ j (h : j < g.memOut.length), g.memOut[j] < memoryWords → WordIs p s'.mem β g.memOut[j] (y.getD (1 + cellsOf g.out + j) 0) := by
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  simp only [Call.returns, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at r
  have res (pl i) (h : (g.outs A p.data.length)[i]? = some pl) : (pl, Val.out i) ∈ c.post := Join.lookup_mem (r.2 (pl, i) (List.mem_zipIdx_iff_getElem?.2 h))
  refine ⟨post.places _ (res (.reg A.status) 0 rfl), fun i lt => ?_, fun j hj lt => ?_⟩
  · have : i / 8 < cellsOf g.out := by unfold cellsOf; omega
    obtain ⟨w, rfl, h⟩ := post.places _ (res (.cell (p.data.length + 6) (i / 8)) (1 + i / 8) (by simp [Call.outs, Nat.add_comm 1, List.getElem?_append_left, this]))
    have := h _ (region_mem (r := ⟨_, 0, g.out, true⟩) o.1.1.1.2 (by dsimp only; omega) (.inr rfl)) (i % 8) (by omega) ⟨rfl, by simp, by dsimp only; omega⟩
    rw [byteOf_cell, Prep.tail_getD, ← this, Nat.div_add_mod]
  · obtain ⟨w, rfl, h⟩ := named o.1.1.1.2 post lt (res (.cell (p.data.length + 2) g.memOut[j]) (1 + cellsOf g.out + j) (by simp [Call.outs, Nat.add_assoc, Nat.add_comm 1, List.getElem?_append_right, hj]))
    exact h

end NistP.Small.Across
