import NistP.Small.Across.Meets
import NistP.Small.Across.Low
import NistP.Small.Aeneas.Join.Witness
/-! # The foreign call does what the stand-in does -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi Aeneas Aeneas.Join Classical

theorem Has.congr {m v k l l'} (h : Has m v k l) (e : ∀ o < k, byteOf l o = byteOf l' o) : Has m v k l' :=
  h.imp_right fun ⟨q, a, b, c⟩ => ⟨q, a, b, fun o ho => e o ho ▸ c o ho⟩

theorem Has.same {m v k l l'} (h : Has m v k l) (h' : Has m v k l') (o) (ho : o < k) : byteOf l o = byteOf l' o := by
  obtain rfl | ⟨q, rfl, -, c⟩ := h; · omega
  obtain rfl | ⟨q', e, -, c'⟩ := h'; · omega
  cases e
  have := (c o ho).symm.trans (c' o ho)
  simpa using this

theorem bytes_of_words {l l' : List W} {n} (e : ∀ k < n, l.getD k 0 = l'.getD k 0) (o) (ho : o < 8 * n) : byteOf l o = byteOf l' o := by
  rw [byteOf_cell l, byteOf_cell l', e _ (by omega)]

theorem words_of_bytes {l l' : List W} {n} (e : ∀ o < 8 * n, byteOf l o = byteOf l' o) (k) (hk : k < n) : l.getD k 0 = l'.getD k 0 :=
  eq_of_bytes _ _ fun j hj => by
    have := e (8 * k + j) (by omega)
    rwa [byteOf_cell l, byteOf_cell l', show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega] at this

theorem Has.cell {m m' v k l b i} (h : Has m v k l) (h' : Has m' v k l) (q : Inside v k b i) : m.cell b i = m'.cell b i := by
  obtain ⟨q, rfl, rfl, lo, hi⟩ := q
  obtain rfl | ⟨_, e, -, c⟩ := h; · omega
  obtain rfl | ⟨_, e', -, c'⟩ := h'; · omega
  cases e; cases e'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [c j (by omega), c' j (by omega)]

theorem Becomes.unique {m m1 m2 w o n mem out} (a : Becomes m m1 w o n mem out) (b : Becomes m m2 w o n mem out) : m1 = m2 := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  have none (m' : Edge.Mem) (h : m'.size = m.size) {k} (hk : ¬ k < m.size) : m'[k]? = none := Array.getElem?_eq_none (by omega)
  refine Edge.Mem.ext_cells (fun k => ?_) fun k i => ?_
  · by_cases hk : k < m.size
    · exact (a2 k hk).1.trans (b2 k hk).1.symm
    · rw [none m1 a1 hk, none m2 b1 hk]
  · by_cases hk : k < m.size
    · by_cases q : Inside w (8 * memoryWords) k i ∨ Inside o n k i
      · exact q.elim (a3.cell b3) (a4.cell b4)
      · exact ((a2 k hk).2 i q).trans ((b2 k hk).2 i q).symm
    · simp only [Edge.Mem.cell, none m1 a1 hk, none m2 b1 hk]

theorem mem_mask (k : ℕ) : ∀ (l : List ℕ) (s : ℕ), (l.foldl (fun s k => s ||| 1 <<< k) s).testBit k = (s.testBit k || l.contains k)
  | [], _ => by simp
  | a :: l, s => by
    rw [List.foldl_cons, mem_mask k l, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, List.contains_cons, Bool.or_assoc]
    congr 2; rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]; exact eq_comm

theorem mem_kept {r : Run} {free k} : k ∈ kept r free ↔ k < memoryWords ∧ (k ∈ r.keeps ∨ r.secret = false ∧ (k = 119 ∨ k ∈ r.consts.map (·.1) ∧ k ∉ free)) := by
  simp only [kept, List.mem_filter, List.mem_range, mem_mask, Nat.zero_testBit, Bool.false_or, List.contains_iff_mem, List.mem_append]
  cases r.secret <;> simp

/-- x from its words -/
def Handed.read (r : Run) (y : List W) : Handed :=
  ⟨r.prog, (y.drop (r.nArg + 1)).take memoryWords, (y.drop r.tableAt).take r.tables, (y.drop r.in0At).take (cellsOf r.in0), (y.drop r.in1At).take (cellsOf r.in1), y.drop (r.nArg + 1 + memoryWords), r.in0, r.in1, r.out⟩

theorem read_all {x : Handed} {r free control} (F : x.Fits r free) (lm : x.mem.length = memoryWords) : Handed.read r (x.all r control) = x := by
  obtain ⟨f1, ⟨f2, f3, f4, f5, f6, f7, f8⟩, -⟩ := F
  have lw : (words x.mem r.memIn).length = r.memIn.length := by simp [words]
  have cut (y l1 l l2 : List W) (n k) (e : y = l1 ++ (l ++ l2)) (a : l1.length = n) (b : l.length = k) : (y.drop n).take k = l := by rw [e, List.drop_left' a, List.take_left' b]
  obtain ⟨prog, mem, tables, in0, in1, out, n0, n1, n⟩ := x
  simp only [Handed.read, Handed.all, Handed.mk.injEq] at *
  refine ⟨f1.symm, ?_, ?_, ?_, ?_, ?_, f3.symm, f4.symm, f5.symm⟩
  · exact cut _ (words mem r.memIn ++ tables ++ in0 ++ in1 ++ [control]) _ out _ _ (by simp) (by simp [lw, f2, f6, f7, Run.nArg, Run.in1At, Run.in0At, Run.tableAt]; omega) lm
  · exact cut _ (words mem r.memIn) _ (in0 ++ in1 ++ control :: mem ++ out) _ _ (by simp) lw f2
  · exact cut _ (words mem r.memIn ++ tables) _ (in1 ++ control :: mem ++ out) _ _ (by simp) (by simp [lw, f2, Run.in0At, Run.tableAt]) f6
  · exact cut _ (words mem r.memIn ++ tables ++ in0) _ (control :: mem ++ out) _ _ (by simp) (by simp [lw, f2, f6, Run.in1At, Run.in0At, Run.tableAt]; omega) f7
  · exact List.drop_left' (by simp [lw, f2, f6, f7, lm, Run.nArg, Run.in1At, Run.in0At, Run.tableAt]; omega)

variable {env : Env} {p : Program} {As : List Abi} {entry stack : ℕ} {symbol more control} {place : Handed → Abi × (ℕ → W)} {Y : Edge.Outside} {x : Handed} {m pr w t a b o}

theorem same_end {z : Place} {s u n n' s1 s2 e1 e2 k k' st} (h : Entered env p entry stack z control x s) (r1 : Isa.Core.run env n u s = some (s1, e1)) (r2 : Isa.Core.run env n' u s = some (s2, e2))
    (b1 : Returned p z.A st z.β s s1 k) (b2 : Returned p z.A st z.β s s2 k') : s1 = s2 := by
  rcases Nat.le_total n n' with le | le <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  · exact (stuck r1 r2 (by rw [b1.rip, h.kept.1, h.stop])).symm
  · exact stuck r2 r1 (by rw [b2.rip, h.kept.1, h.stop])

/-- From an entry, all contracts tell of one end, at which the registers of still are as before. -/
theorem one_end {z : Place} {s} (u) {g0 : Call} (h : Entered env p g0.entry g0.stack z control x s) (F0 : x.For g0) (k : Kept env p z.A g0) :
    ∃ n s' e, Isa.Core.run env n u s = some (s', e) ∧ Returned p z.A g0.stack z.β s s' x.n ∧ (∀ l ∈ still z.A, s'.reg l = s.reg l) ∧
      (∀ v ∈ e, Event.Safe z.β (dataRegions 0 p.data ++ (x.call g0.entry g0.stack).regions z.A p.data.length) v) ∧
      ∀ (g : Call) c y, g.entry = g0.entry → g.stack = g0.stack → x.For g → Halts env p c y → g.opens z.A p.data.length c → g.returns z.A p.data.length c →
        c.Post env p z.β (x.all g.toRun control ++ z.back :: z.saved) (y (x.all g.toRun control ++ z.back :: z.saved)) s s' := by
  obtain ⟨c, y, v, op, re, sp⟩ := k
  obtain ⟨n, s', e, r, post, safe⟩ := v _ _ s u (h.layouts F0 op).1 (h.layouts F0 op).2 (h.pre F0 op)
  have ret := returned F0 op re h post
  refine ⟨n, s', e, r, ret, fun l hl => ?_, fun ev hv => ?_, fun g c' y' e1 e2 F v' op' re' => ?_⟩
  · cases q : c.post.lookup (.reg l) with
    | none => exact post.regs l fun v hv => by simpa using List.lookup_eq_none_iff.1 q _ hv
    | some v =>
      obtain ⟨w, rfl, f⟩ := sp l hl v q
      exact (post.places _ (Join.lookup_mem q)).trans (h.fixed _ f).symm
  · simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at op
    obtain ⟨f1, ⟨f2, f3, f4, f5, -⟩, -⟩ := F0
    have := safe ev hv
    simpa only [Contract.all, op.1.1.1.2, Handed.call, Call.regions, f1, f2, f3, f4, f5] using this
  · have h' : Entered env p g.entry g.stack z control x s := e1 ▸ e2 ▸ h
    obtain ⟨n', s2, e', r', post', -⟩ := v' _ _ s u (h'.layouts F op').1 (h'.layouts F op').2 (h'.pre F op')
    exact same_end h r r' ret (e2 ▸ returned F op' re' h' post') ▸ post'

theorem word_cut {β v n} {X X' y : List W} (g : given n v) (e : words X (List.range n) = words X' (List.range n)) : Small.word env β X y v = Small.word env β X' y v := by
  have get (i) (hi : i < n) : X.getD i 0 = X'.getD i 0 := (getD_range (f := (X.getD · 0)) hi).symm.trans ((congrArg (·.getD i 0) e).trans (getD_range hi))
  cases v <;> first | rfl | (simp only [Small.word]; rw [get _ (of_decide_eq_true g)])

/-- Word k after a run whose end c tells. -/
theorem told_word {z : Place} {g : Call} {c X y s s'} (F : x.For g) (op : g.opens z.A p.data.length c) (k' : Entered env p g.entry g.stack z control x s) (post : c.Post env p z.β X y s s') {k} (hk : k < memoryWords)
    (na : ∀ v, c.post.lookup (.cell (p.data.length + 2) k) = some v → given g.nArg v) :
    WordIs p s'.mem z.β k (((c.post.lookup (.cell (p.data.length + 2) k)).map (Small.word env z.β X y)).getD (x.mem.getD k 0)) := by
  have o2 : c.regions = g.regions z.A p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at op; exact op.1.1.1.2
  cases l : c.post.lookup (.cell (p.data.length + 2) k) with
  | none => exact fun j hj => (untold o2 (k'.layouts F op).2 post hk (fun v hv => by simpa using List.lookup_eq_none_iff.1 l _ hv) j hj).trans (old_word k' hk j hj)
  | some u =>
    obtain ⟨v', a, b⟩ := named o2 post hk (Join.lookup_mem l)
    have := na u l
    have e : v' = Small.word env z.β X y u := by cases u <;> first | exact a | cases this
    subst e; exact b

/-- One entry for each x that is entered at all. -/
noncomputable def Foreign.full (_ : Foreign env p entry stack As symbol more control place Y) (x : Handed) : Place :=
  if h : ∃ q : W × List W, ∃ s, Entered env p entry stack ⟨(place x).1, (place x).2, q.1, q.2⟩ control x s then ⟨(place x).1, (place x).2, h.choose.1, h.choose.2⟩ else ⟨(place x).1, (place x).2, 0, []⟩

theorem Foreign.full_A (h : Foreign env p entry stack As symbol more control place Y) (i : x.In m pr w t a b o) : (h.full x).A ∈ As := by
  have := (h x m pr w t a b o i).1
  unfold full; split <;> exact this

/-- What the call gives when a contract tells its end, in the words of the entry `full`: return address and saved registers do not matter. -/
theorem Foreign.call (h : Foreign env p entry stack As symbol more control place Y) (i : x.In m pr w t a b o) {g0 : Call} (e1 : g0.entry = entry) (e2 : g0.stack = stack) (F0 : x.For g0)
    (tl : Told env p (h.full x).A g0) : ∃ s, Entered env p g0.entry g0.stack (h.full x) control x s ∧
    ∀ (g : Call) c y, g.entry = entry → g.stack = stack → x.For g → Halts env p c y → g.opens (h.full x).A p.data.length c → g.returns (h.full x).A p.data.length c →
      let X := x.all g.toRun control ++ (h.full x).back :: (h.full x).saved
      ∃ s' m' mem out, c.Post env p (h.full x).β X (y X) s s' ∧ Y symbol ([pr, w, t, a, b, o] ++ more) m = some (.int (((y X).getD 0 0).toNat % 2 ^ 32), m') ∧
        Becomes m m' w o x.n mem out ∧ Lies s'.mem (h.full x).β (p.data.length + 2) (8 * memoryWords) mem ∧ Lies s'.mem (h.full x).β (p.data.length + 6) x.n out := by
  subst e1 e2
  obtain ⟨-, back, saved, s, u, k, e⟩ := h x m pr w t a b o i
  have ex : ∃ q : W × List W, ∃ s, Entered env p g0.entry g0.stack ⟨(place x).1, (place x).2, q.1, q.2⟩ control x s := ⟨(back, saved), s, k⟩
  obtain ⟨s0, k0⟩ := ex.choose_spec
  have fu : h.full x = ⟨(place x).1, (place x).2, ex.choose.1, ex.choose.2⟩ := dif_pos ex
  rw [fu] at tl ⊢
  obtain ⟨⟨c0, y0, v0, op0, re0, cut, na⟩, kp⟩ := tl
  obtain ⟨n, t', ev, r, ret, st, safe, all⟩ := one_end u k F0 kp
  obtain ⟨-, s', -, -, -, -, -, all0⟩ := one_end u k0 F0 kp
  obtain ⟨m', mem, out, q, q1, q2, q3, q4, q5, q6⟩ := e n t' ev r ret st safe
  have p1 := all g0 c0 y0 rfl rfl F0 v0 op0 re0
  have p0 := all0 g0 c0 y0 rfl rfl F0 v0 op0 re0
  dsimp only at p1 p0
  have ln := all_length (control := control) F0
  have w (l) : words (x.all g0.toRun control ++ l) (List.range g0.nArg) = words (x.all g0.toRun control) (List.range g0.nArg) :=
    List.map_congr_left fun j hj => List.getD_append _ _ _ _ (ln ▸ List.mem_range.1 hj)
  have ey : y0 (x.all g0.toRun control ++ back :: saved) = y0 (x.all g0.toRun control ++ ex.choose.1 :: ex.choose.2) := by rw [cut, w, cut (_ ++ _), w]
  rw [ey] at p1
  obtain ⟨a1, a2, -⟩ := results op0 re0 p1
  obtain ⟨b1, b2, -⟩ := results op0 re0 p0
  refine ⟨s0, k0, fun g c y e1 e2 F v op re => ?_⟩
  have post := all0 g c y e1 e2 F v op re
  refine ⟨s', m', mem, out, post, by rw [q, a1, ← b1, (results op re post).1], ⟨q1, q2, q3, q4⟩, fun j hj => ?_, fun j hj => ?_⟩
  · have hk : j / 8 < memoryWords := by omega
    have c1 := told_word (z := ⟨_, _, back, saved⟩) F0 op0 k p1 hk (na _ hk) (j % 8) (by omega)
    have c0' := told_word F0 op0 k0 p0 hk (na _ hk) (j % 8) (by omega)
    rw [Nat.div_add_mod] at c1 c0'
    rw [← q5 j hj, c1, c0']
    cases l : c0.post.lookup (.cell (p.data.length + 2) (j / 8)) with
    | none => rfl
    | some u => simp only [Option.map_some, Option.getD_some]; rw [word_cut (na _ hk u l) ((w _).trans (w _).symm)]
  · have lt : j < g0.out := F0.sizes.2.2.2.1 ▸ hj
    rw [← q6 j hj, a2 j lt, b2 j lt]

theorem Told.fn {A g} (h : Told env p A g) : ∃ c y, ∃ T : (ℕ → W) → List W → ℕ → Option W, Halts env p c y ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧
    ∀ (z : Place) x s s' X, z.A = A → x.For g → Entered env p g.entry g.stack z control x s → c.Post env p z.β X (y X) s s' → ∀ k < memoryWords, WordIs p s'.mem z.β k ((T z.β X k).getD (x.mem.getD k 0)) := by
  obtain ⟨⟨c, y, v, op, re, -, na⟩, -⟩ := h
  refine ⟨c, y, fun β X k => (c.post.lookup (.cell (p.data.length + 2) k)).map (Small.word env β X (y X)), v, op, re, fun z x s s' X e F k' post k hk => ?_⟩
  subst e
  exact told_word F op k' post hk (na k hk)

variable {call : Run → Call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free : List ℕ}

theorem fits_for {entry stack} (M : AssemblyAt env p As entry stack call C D R X free) {r : Run} (c : r.consts = D.constants.zipIdx.map (·.swap)) (f1 : x.prog = r.prog)
    (f2 : x.tables.length = r.tables ∧ x.n0 = r.in0 ∧ x.n1 = r.in1 ∧ x.n = r.out ∧ x.in0.length = cellsOf r.in0 ∧ x.in1.length = cellsOf r.in1 ∧ x.out.length = cellsOf r.out)
    (f3 : ∀ e ∈ asked r free, (x.mem.getD e.1 0).toNat = e.2) (lm : x.mem.length = memoryWords) :
    x.For (call { r with consts := (D.paced (x.mem.getD 119 0).toNat).constants.zipIdx.map (·.swap) }) := by
  obtain ⟨_, _, un, form, sub, -, eight⟩ := M.form { r with consts := (D.paced (x.mem.getD 119 0).toNat).constants.zipIdx.map (·.swap) }
  rw [form]
  refine ⟨f1, f2, lm, fun e he => ?_, eight⟩
  simp only [List.mem_filter, List.mem_map, Dump.paced] at he
  obtain ⟨⟨⟨v, k⟩, hz, rfl⟩, nf⟩ := he
  replace hz := List.mem_zipIdx_iff_getElem?.1 hz
  simp only [Prod.swap] at nf ⊢
  rw [List.getElem?_set] at hz
  dsimp only at hz
  split at hz
  · rename_i q; subst q
    split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
    rw [← hz, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i q
    have := f3 (k, v) (List.mem_filter.2 ⟨c ▸ List.mem_map.2 ⟨(v, k), List.mem_zipIdx_iff_getElem?.2 hz, rfl⟩, by simpa [Ne.symm q] using fun h => (by simpa using nf : k ∉ un) (sub h)⟩)
    dsimp only at this
    rw [← this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wipe_done (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol more control place Y) (i : x.In m pr w t a b o)
    (F : x.Fits (wipeRun D) free) : ∃ m', Y symbol ([pr, w, t, a, b, o] ++ more) m = some (.int 0, m') ∧ Becomes m m' w o 0 (wiped x.mem) [] := by
  obtain ⟨⟨_, -, -, c, v, op, re, wi, sp, -⟩, kp⟩ := M.cleans _ (h.full_A i) _ F.pace
  have For := fits_for M (r := wipeRun D) rfl F.prog F.sizes F.consts i.sizes.1
  obtain ⟨_, _, _, form, -⟩ := M.form (wipeRun (D.paced (x.mem.getD 119 0).toNat))
  have dp := M.deep (wipeRun (D.paced (x.mem.getD 119 0).toNat)) _ rfl Paces.wipes
  have n0 : x.n = 0 := F.sizes.2.2.2.1
  change x.For (call (wipeRun (D.paced _))) at For
  generalize call (wipeRun _) = g at *
  have ge : g.entry = entry ∧ g.stack = stack ∧ g.out = 0 := ⟨by rw [form], dp, by rw [form]; rfl⟩
  obtain ⟨s, k, e⟩ := h.call i ge.1 ge.2.1 For (.of_tidy (.of_valid v op ge.2.2) op re (fun _ => rfl) (Bool.and_eq_true_iff.1 wi).1 kp)
  obtain ⟨s', m', mem, out, post, q, ⟨b1, b2, b3, -⟩, l, -⟩ := e g c _ ge.1 ge.2.1 For (.of_valid v op ge.2.2) op re
  refine ⟨m', q, b1, n0 ▸ b2, b3.congr (bytes_of_words fun j hj => ?_), .inl rfl⟩
  have o2 : c.regions = g.regions (h.full x).A p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at op; exact op.1.1.1.2
  rw [wiped, getD_range hj]
  refine WordIs.of l hj ?_
  split
  · rename_i lt
    have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 wi).2 (.cell (p.data.length + 2) j) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_range.2 lt))))
    obtain ⟨⟨pl, u⟩, hu, z⟩ := List.mem_filterMap.1 (placeTrie_mem (beq_iff_eq.1 this))
    split at z <;> simp only [Option.some.injEq, reduceCtorEq] at z
    rename_i zero
    obtain ⟨v', a', b'⟩ := named o2 post hj (show (_, Val.c 0) ∈ c.post from z ▸ beq_iff_eq.1 zero ▸ hu)
    exact (show v' = 0 from a') ▸ b'
  · rename_i lt
    refine stays For op k post hj fun u hu => ?_
    have := List.all_eq_true.1 sp _ hu
    simp only [bne_self_eq_false, Bool.false_or, lt, decide_false, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at this
    rw [this.2, this.1]; rfl

theorem consts_runOf (D : Dump) (i) : (D.runOf i).consts = D.constants.zipIdx.map (·.swap) := Small.asked D i

theorem AssemblyAt.performed {entry stack} (M : AssemblyAt env p As entry stack call C D R X free) : ∀ A ∈ As, ∀ v, ∀ i ∈ reach D, v ∈ Paces.of (D.runOf i) →
    ∃ f, Performed env p A (call ((D.paced v).runOf i)) i f ∧ ∀ x, Computes C (D.paced v) R X i x (f x) := fun A hA v i n hv => by
  obtain ⟨f, ⟨c, vd, op, re, un⟩, k⟩ := M.serves A hA v i n hv
  obtain ⟨mo, sh, un', form, -⟩ := M.form ((D.paced v).runOf i)
  have so := M.sound
  simp only [Across.sound, Bool.and_eq_true, List.all_eq_true (l := reach D)] at so
  have so1 := (so.2 i n).1.2
  have g : (call ((D.paced v).runOf i)).out = (D.runOf i).out ∧ (call ((D.paced v).runOf i)).secret = (D.runOf i).secret := by rw [form, run_paced]; exact ⟨rfl, rfl⟩
  by_cases e : i = 98
  · exact M.output A hA v i (by simpa [e] using so1) hv (.inl e)
  replace un : 100 ≤ i ∨ i = 98 → _ := fun q => un (q.resolve_right e)
  rcases vd with vd | ⟨vd, ns⟩
  · exact ⟨f, ⟨c, .of_over vd, op, re, un⟩, k⟩
  by_cases z : (D.runOf i).out = 0
  · exact ⟨f, ⟨c, .of_valid vd op (g.1.trans z), op, re, un⟩, k⟩
  rw [if_neg (by simpa [g.2, e] using ns)] at so1
  have b : i ∈ Paces.beyond := by simpa [z] using so1
  exact M.output A hA v i b hv (.inr ⟨by simpa [g.2, Paces.small i b] using ns, z⟩)

/-- One run, with the results G of its call and the words T that it leaves. -/
theorem run_done (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol more control place Y) (hi : x.In m pr w t a b o) {i} (n : i ∈ reach D)
    (F : x.Fits (D.runOf i) free) {G} (hG : Performed env p (h.full x).A (call ((D.paced (x.mem.getD 119 0).toNat).runOf i)) i G) {f J : List W}
    (hf : f = low ((List.range (D.runOf i).results).map ((G (x.all (D.runOf i) control ++ (h.full x).back :: (h.full x).saved)).getD · 0)))
    (hJ : i < 100 → ∃ c y, let g := call ((D.paced (x.mem.getD 119 0).toNat).runOf i); let Z := x.all (D.runOf i) control ++ (h.full x).back :: (h.full x).saved
      Halts env p c y ∧ g.opens (h.full x).A p.data.length c ∧ g.returns (h.full x).A p.data.length c ∧
      ∀ s s', x.For g → Entered env p g.entry g.stack (h.full x) control x s → c.Post env p (h.full x).β Z (y Z) s s' → ∀ k < memoryWords, WordIs p s'.mem (h.full x).β k (J.getD k 0)) :
    ∃ m', Y symbol ([pr, w, t, a, b, o] ++ more) m = some (.int (f.headD 0).toNat, m') ∧ Becomes m m' w o x.n (after (D.runOf i) free x.mem f J) f.tail := by
  have tl := M.told _ (h.full_A hi) _ i n F.pace
  have For := fits_for M (consts_runOf D i) F.prog F.sizes F.consts hi.sizes.1
  rw [← run_paced] at For
  have so := M.sound
  simp only [sound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := reach D)] at so
  obtain ⟨⟨⟨-, len⟩, -⟩, so⟩ := so
  obtain ⟨⟨-, so1⟩, so2, so3⟩ := so i n
  generalize hv : (x.mem.getD 119 0).toNat = v at *
  have rp := run_paced (D := D) v i
  have cs := consts_runOf D i
  generalize D.runOf i = r at *
  generalize hg : call ((D.paced v).runOf i) = g at *
  obtain ⟨mo, sh, un, form, -, kp', -⟩ := M.form { r with consts := (D.paced v).constants.zipIdx.map (·.swap) }
  rw [rp, form, M.deep { r with consts := (D.paced v).constants.zipIdx.map (·.swap) } v rfl so3] at hg
  have all : x.all g.toRun control = x.all r control := by subst hg; rfl
  have ge : g.entry = entry ∧ g.stack = stack ∧ g.out = r.out ∧ g.memOut = r.memOut ∧ g.secret = r.secret ∧ g.keeps = mo ++ r.keeps ∧
      g.consts = ((D.paced v).constants.zipIdx.map (·.swap)).filter (!un.contains ·.1) := by subst hg; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ge
  obtain ⟨s, k, e⟩ := h.call hi g1 g2 For tl
  obtain ⟨c, en, op, re, un⟩ := hG
  obtain ⟨s', m', mem, out, post, q, ⟨b1, b2, b3, b4⟩, l, l'⟩ := e g c G g1 g2 For en op re
  rw [all] at post q
  generalize hZ : x.all r control ++ _ = Z at *
  obtain ⟨-, r2, r3⟩ := results op re post
  have get (j) (h0 : 0 < j) (hj : j < r.results) : f.getD j 0 = (G Z).getD j 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h0
    rw [hf, ← Prep.tail_getD, low_tail, Prep.tail_getD, getD_range hj]
  have xn : x.n = r.out := F.sizes.2.2.2.1
  refine ⟨m', ?_, b1, b2, b3.congr (bytes_of_words fun j hj => ?_), b4.congr fun j hj => ?_⟩
  · rw [q, hf, low_head, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD, getD_range (by unfold Run.results; omega)]
  · rw [after, getD_range hj]
    split
    · rename_i u hu
      obtain ⟨lt, eq, -⟩ := List.idxOf?_eq_some_iff.1 hu
      rw [get _ (by omega) (by unfold Run.results; omega), ← g3]
      have := r3 u (g4 ▸ lt)
      simp only [g4, eq] at this
      exact WordIs.of l hj (this hj)
    rename_i no
    have no : j ∉ r.memOut := List.idxOf?_eq_none_iff.1 no
    split
    · rename_i kp
      have inn : (r.secret = false ∨ 100 ≤ i ∨ i = 98) ∧ j ∈ g.keeps ++ g.consts.map (·.1) := by
        have key (j) (a : j < D.constants.length) (b : j ∉ free ∨ j = 119) : j ∈ g.keeps ++ g.consts.map (·.1) := g6 ▸ g7 ▸ held kp' (by simpa [Dump.paced] using a) b
        obtain ⟨-, kp | ⟨ns, rfl | ⟨kp, nf⟩⟩⟩ := mem_kept.1 kp
        · refine ⟨?_, List.mem_append_left _ (g6 ▸ List.mem_append_right _ kp)⟩
          by_contra no
          rw [if_pos (by simpa [not_or, and_assoc] using no)] at so1
          rw [List.isEmpty_iff.1 so1] at kp; cases kp
        · exact ⟨.inl ns, key _ len (.inr rfl)⟩
        · refine ⟨.inl ns, key _ ?_ (.inl nf)⟩
          simp only [cs, List.map_map, List.mem_map] at kp
          obtain ⟨z, hz, rfl⟩ := kp
          exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hz)).1
      refine WordIs.of l hj (stays For op k (by rw [all, hZ]; exact post) hj fun u hu => ?_)
      rcases inn.1 with ns | dg
      · simp only [Call.returns, Bool.and_eq_true, g5, ns, Bool.false_or, List.all_eq_true, Option.isNone_iff_eq_none] at re
        by_contra ne
        exact placeTrie_none (re.1.1.1.1.1 j inn.2) (List.mem_filterMap.2 ⟨_, hu, by simp [ne]⟩)
      · have := un dg
        simp only [Call.unwritten, List.all_eq_true, Option.isNone_iff_eq_none] at this
        exact absurd (List.mem_map_of_mem (f := (·.1)) hu) (placeTrie_none (this j inn.2))
    · rename_i kp
      have lt : i < 100 := by
        by_contra ge
        have dg : ¬ i < 100 := ge
        have : (D.paced v).runOf i = digestRun _ _ := if_neg dg
        rw [rp] at this
        have k1 : r.keeps = (digestRun (D.paced v) (i - 100)).keeps := this ▸ rfl
        have k2 : r.memOut = (digestRun (D.paced v) (i - 100)).memOut := this ▸ rfl
        simp only [mem_kept, hj, true_and, not_or, k1, digestRun, List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at kp
        simp only [k2, digestRun, number9, List.mem_range'_1] at no
        omega
      obtain ⟨c', y, en', op', re', tell⟩ := hJ lt
      obtain ⟨s2, m2, mem2, -, post2, q2, ⟨-, -, c3, -⟩, l2, -⟩ := e g c' y g1 g2 For en' op' re'
      rw [all, hZ] at post2
      cases (Prod.mk.inj (Option.some.inj (q.symm.trans q2))).2
      rw [words_of_bytes (b3.same c3) j hj]
      exact WordIs.of l2 hj (tell s s2 For k post2 j hj)
  · have lt : j / 8 < cellsOf r.out := by unfold cellsOf; omega
    rw [← l' j hj, r2 j (by omega), byteOf_cell, byteOf_cell f.tail, Prep.tail_getD, Prep.tail_getD, get _ (by omega) (by unfold Run.results; omega)]

/-- STATUS: where the machine is proved and each call of symbol is a run of the model, there are results f, which the programs compute, and words J, such that the call does what the stand-in does with them. -/
theorem foreign_does (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol more control place Y) :
    ∃ f J : ℕ → List W → List W, (∀ i ∈ reach D, ∀ y, Computes C D R X i y (f i y) ∧ (f i y).length = (D.runOf i).results) ∧ (∀ i y, (J i y).length = memoryWords) ∧
      ∀ runs : List (ℕ × Run), runs ≠ [] → (∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1) → ∀ pr w t a b o m v m', Does runs free f J control pr w t a b o m v m' →
        Y symbol ([pr, w, t, a, b, o] ++ more) m = some (v, m') := by
  have sv := M.performed
  choose! G hG using sv
  have tl := fun A hA v i hi hv => Told.fn (control := control) (M.told A hA v i hi hv)
  choose! c y T hT using tl
  obtain ⟨A0, h0⟩ := List.exists_mem_of_ne_nil _ M.some
  let x (i) (y : List W) := Handed.read (D.runOf i) y
  let A (i y) := if (h.full (x i y)).A ∈ As then (h.full (x i y)).A else A0
  let v (i y) := if ((x i y).mem.getD 119 0).toNat ∈ Paces.of (D.runOf i) then ((x i y).mem.getD 119 0).toNat else (Paces.of (D.runOf i)).head (Paces.some _)
  let Z (i y) := words y (List.range (D.runOf i).all) ++ (h.full (x i y)).back :: (h.full (x i y)).saved
  have so := M.sound
  simp only [sound, fits, Bool.and_eq_true, List.all_eq_true (l := reach D)] at so
  refine ⟨fun i y => low ((List.range (D.runOf i).results).map ((G (A i y) (v i y) i (Z i y)).getD · 0)),
    fun i y => (List.range memoryWords).map fun k => (T (A i y) (v i y) i (h.full (x i y)).β (Z i y) k).getD ((x i y).mem.getD k 0), fun i hi y => ⟨?_, by simp [low_length]⟩, fun _ _ => by simp, ?_⟩
  · obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, -⟩, -⟩ := so.2 i hi
    refine Computes.low s2 s3 (Computes.within (Computes.pad (n := (D.runOf i).all) (List.all_eq_true.2 fun g hg => ?_) (computes_paced ((hG (A i y) ?_ (v i y) i hi ?_).2 _))) (so.1.1.1 i hi))
    · have := List.all_eq_true.1 s1 g hg
      have le : (D.runOf i).nArg ≤ (D.runOf i).all := by unfold Run.all; omega
      cases g <;> simp only [Given.below, List.all_eq_true, decide_eq_true_eq] at this ⊢ <;> first | omega | exact fun k hk => (this k hk).trans_le le
    · simp only [A]; split <;> assumption
    · simp only [v]; split <;> first | assumption | exact List.head_mem _
  rintro runs ne hr pr w t a b o m r m' ⟨z, hz, ⟨F, rfl, B⟩ | ⟨e, he, F, rfl, B⟩⟩
  · obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [List.headD_cons, (hr e (.head _)).2, consts_runOf] at F
    obtain ⟨m2, q, B'⟩ := wipe_done M h hz ⟨F.prog, F.sizes, F.pace, F.consts⟩
    exact B.unique B' ▸ q
  obtain ⟨i, r⟩ := e
  obtain ⟨n, rfl⟩ : i ∈ reach D ∧ r = D.runOf i := hr _ he
  have rd : x i (z.all (D.runOf i) control) = z := read_all F hz.sizes.1
  have hA := h.full_A hz
  have ea : A i (z.all (D.runOf i) control) = (h.full z).A := by simp only [A, rd, hA, if_true]
  have ev : v i (z.all (D.runOf i) control) = (z.mem.getD 119 0).toNat := by simp only [v, rd, F.pace, if_true]
  have ez : Z i (z.all (D.runOf i) control) = z.all (D.runOf i) control ++ (h.full z).back :: (h.full z).saved := by
    have ln : (z.all (D.runOf i) control).length = (D.runOf i).all := by
      obtain ⟨-, ⟨f2, -, -, -, f6, f7, f8⟩, -⟩ := F
      simp [Handed.all, words, f2, f6, f7, f8, hz.sizes.1, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt]; omega
    simp only [Z, rd]; congr 1
    exact List.ext_getElem (by simp [words, ln]) fun j h1 h2 => by simp [words, h2]
  dsimp only at B ⊢
  rw [ea, ev, ez, rd] at B
  rw [ea, ev, ez]
  obtain ⟨m2, q, B'⟩ := run_done M h hz n F (hG _ hA _ i n F.pace).1 rfl fun lt => by
    obtain ⟨t1, t2, t3, t4⟩ := hT _ hA _ i n F.pace
    exact ⟨_, _, t1, t2, t3, fun s s' a b d k hk => by rw [getD_range hk]; exact t4 _ z s s' _ rfl a b d k hk⟩
  exact B.unique B' ▸ q

end NistP.Small.Across
