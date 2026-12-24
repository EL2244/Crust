import NistP.Small.Across.QuietMain
import NistP.Small.Across.PiecesMain
import NistP.Small.Across.MetBoth
import NistP.Small.Across.Sound
/-! # The crossing asks Foreign only of calls that fit a program of the dump -/
namespace NistP.Small.Across
variable [Routines] [Paces]
set_option linter.deprecated false
set_option Elab.async false
set_option maxRecDepth 100000

section
open Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi Aeneas Aeneas.Join Classical

/-- As Foreign, for the readings x of a call of which pick holds. -/
def ForeignOn (pick : Handed → Prop) (env : Env) (p : Program) (entry stack : ℕ) (As : List Abi) (symbol : String) (more : List Edge.Val) (control : W) (place : Handed → Abi × (ℕ → W)) (Y : Edge.Outside) : Prop :=
  ∀ (x : Handed) m pr w t a b o, pick x → x.In m pr w t a b o → let A := (place x).1; let β := (place x).2
    A ∈ As ∧ ∃ back saved s u, Entered env p entry stack ⟨A, β, back, saved⟩ control x s ∧
    ∀ n s' e, Isa.Core.run env n u s = some (s', e) → Returned p A stack β s s' x.n → (∀ l ∈ still A, s'.reg l = s.reg l) →
      (∀ v ∈ e, Event.Safe β (dataRegions 0 p.data ++ (x.call entry stack).regions A p.data.length) v) →
      ∃ m' mem out, Y symbol ([pr, w, t, a, b, o] ++ more) m = some (.int ((s'.reg A.status).toNat % 2 ^ 32), m') ∧ m'.size = m.size ∧
        Edge.Sym.Frame m m' (fun k i => Inside w (8 * memoryWords) k i ∨ Inside o x.n k i) ∧ Has m' w (8 * memoryWords) mem ∧ Has m' o x.n out ∧
        Lies s'.mem β (p.data.length + 2) (8 * memoryWords) mem ∧ Lies s'.mem β (p.data.length + 6) x.n out

/-- As ForeignOn, where the room on the stack depends on the program and the size of the output. -/
def ForeignBy (pick : Handed → Prop) (env : Env) (p : Program) (entry : ℕ) (stack : List ℕ → ℕ → ℕ) (As : List Abi) (symbol : String) (more : List Edge.Val) (control : W) (place : Handed → Abi × (ℕ → W)) (Y : Edge.Outside) : Prop :=
  ∀ (x : Handed) m pr w t a b o, pick x → x.In m pr w t a b o → let A := (place x).1; let β := (place x).2
    A ∈ As ∧ ∃ back saved s u, Entered env p entry (stack x.prog x.n) ⟨A, β, back, saved⟩ control x s ∧
    ∀ n s' e, Isa.Core.run env n u s = some (s', e) → Returned p A (stack x.prog x.n) β s s' x.n → (∀ l ∈ still A, s'.reg l = s.reg l) →
      (∀ v ∈ e, Event.Safe β (dataRegions 0 p.data ++ (x.call entry (stack x.prog x.n)).regions A p.data.length) v) →
      ∃ m' mem out, Y symbol ([pr, w, t, a, b, o] ++ more) m = some (.int ((s'.reg A.status).toNat % 2 ^ 32), m') ∧ m'.size = m.size ∧
        Edge.Sym.Frame m m' (fun k i => Inside w (8 * memoryWords) k i ∨ Inside o x.n k i) ∧ Has m' w (8 * memoryWords) mem ∧ Has m' o x.n out ∧
        Lies s'.mem β (p.data.length + 2) (8 * memoryWords) mem ∧ Lies s'.mem β (p.data.length + 6) x.n out

/-- And so do entry and symbol on the program. -/
def ForeignAt (pick : Handed → Prop) (env : Env) (p : Program) (entry : List ℕ → ℕ) (stack : List ℕ → ℕ → ℕ) (As : List Abi) (symbol : List ℕ → String) (more : List Edge.Val) (control : W) (place : Handed → Abi × (ℕ → W)) (Y : Edge.Outside) : Prop :=
  ∀ (x : Handed) m pr w t a b o, pick x → x.In m pr w t a b o → let A := (place x).1; let β := (place x).2
    A ∈ As ∧ ∃ back saved s u, Entered env p (entry x.prog) (stack x.prog x.n) ⟨A, β, back, saved⟩ control x s ∧
    ∀ n s' e, Isa.Core.run env n u s = some (s', e) → Returned p A (stack x.prog x.n) β s s' x.n → (∀ l ∈ still A, s'.reg l = s.reg l) →
      (∀ v ∈ e, Event.Safe β (dataRegions 0 p.data ++ (x.call (entry x.prog) (stack x.prog x.n)).regions A p.data.length) v) →
      ∃ m' mem out, Y (symbol x.prog) ([pr, w, t, a, b, o] ++ more) m = some (.int ((s'.reg A.status).toNat % 2 ^ 32), m') ∧ m'.size = m.size ∧
        Edge.Sym.Frame m m' (fun k i => Inside w (8 * memoryWords) k i ∨ Inside o x.n k i) ∧ Has m' w (8 * memoryWords) mem ∧ Has m' o x.n out ∧
        Lies s'.mem β (p.data.length + 2) (8 * memoryWords) mem ∧ Lies s'.mem β (p.data.length + 6) x.n out

theorem Foreign.picked {pick env p entry stack As symbol more control place Y} (h : Foreign env p entry stack As symbol more control place Y) :
    ForeignOn pick env p entry stack As symbol more control place Y := fun x m pr w t a b o _ i => h x m pr w t a b o i

/-- x has the program, the sizes and the constants of END 1 or of a run of D. -/
def Asked (D : Dump) (free : List ℕ) (x : Handed) : Prop := x.Fits (wipeRun D) free ∨ ∃ i ∈ reach D, x.Fits (D.runOf i) free
/-- Or of a piece of one of the combs l. -/
def Built (D : Dump) (free l : List ℕ) (x : Handed) : Prop := x.Fits (wipeRun D) free ∨ ∃ i ∈ l, ∃ e ∈ D.pieces i, x.Fits (plain D e.1) free

variable {pick : Handed → Prop} {env : Env} {p : Program} {As : List Abi} {entry : List ℕ → ℕ} {stack : List ℕ → ℕ → ℕ} {symbol more control} {place : Handed → Abi × (ℕ → W)} {Y : Edge.Outside} {x : Handed} {m pr w t a b o}

/-- One entry for each x that is entered at all. -/
noncomputable def ForeignAt.full (_ : ForeignAt pick env p entry stack As symbol more control place Y) (x : Handed) : Place :=
  if h : ∃ q : W × List W, ∃ s, Entered env p (entry x.prog) (stack x.prog x.n) ⟨(place x).1, (place x).2, q.1, q.2⟩ control x s then ⟨(place x).1, (place x).2, h.choose.1, h.choose.2⟩ else ⟨(place x).1, (place x).2, 0, []⟩

theorem ForeignAt.full_A (h : ForeignAt pick env p entry stack As symbol more control place Y) (ho : pick x) (i : x.In m pr w t a b o) : (h.full x).A ∈ As := by
  have := (h x m pr w t a b o ho i).1
  unfold ForeignAt.full; split <;> exact this

/-- What the call gives when a contract tells its end, in the words of the entry `full`: return address and saved registers do not matter. -/
theorem ForeignAt.call (h : ForeignAt pick env p entry stack As symbol more control place Y) (ho : pick x) (i : x.In m pr w t a b o) {g0 : Call} (e1 : g0.entry = entry x.prog) (e2 : g0.stack = stack x.prog x.n) (F0 : x.For g0)
    (tl : Told env p (h.full x).A g0) : ∃ s, Entered env p g0.entry g0.stack (h.full x) control x s ∧
    ∀ (g : Call) c y, g.entry = entry x.prog → g.stack = stack x.prog x.n → x.For g → Halts env p c y → g.opens (h.full x).A p.data.length c → g.returns (h.full x).A p.data.length c →
      let X := x.all g.toRun control ++ (h.full x).back :: (h.full x).saved
      ∃ s' m' mem out, c.Post env p (h.full x).β X (y X) s s' ∧ Y (symbol x.prog) ([pr, w, t, a, b, o] ++ more) m = some (.int (((y X).getD 0 0).toNat % 2 ^ 32), m') ∧
        Becomes m m' w o x.n mem out ∧ Lies s'.mem (h.full x).β (p.data.length + 2) (8 * memoryWords) mem ∧ Lies s'.mem (h.full x).β (p.data.length + 6) x.n out := by
  obtain ⟨-, back, saved, s, u, k, e⟩ := h x m pr w t a b o ho i
  rw [← e1, ← e2] at k e ⊢
  have ex : ∃ q : W × List W, ∃ s, Entered env p g0.entry g0.stack ⟨(place x).1, (place x).2, q.1, q.2⟩ control x s := ⟨(back, saved), s, k⟩
  obtain ⟨s0, k0⟩ := ex.choose_spec
  have fu : h.full x = ⟨(place x).1, (place x).2, ex.choose.1, ex.choose.2⟩ := by simp only [ForeignAt.full, ← e1, ← e2]; exact dif_pos ex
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

variable {call : Run → Call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free : List ℕ}

theorem wipe_done_on (M : AssemblyAt env p As entry stack call C D R X free) (h : ForeignAt pick env p entry stack As symbol more control place Y) (ho : pick x) (i : x.In m pr w t a b o)
    (F : x.Fits (wipeRun D) free) : ∃ m', Y (symbol x.prog) ([pr, w, t, a, b, o] ++ more) m = some (.int 0, m') ∧ Becomes m m' w o 0 (wiped x.mem) [] := by
  obtain ⟨⟨_, -, -, c, v, op, re, wi, sp, -⟩, kp⟩ := M.cleans _ (h.full_A ho i) _ F.pace
  have For := fits_for M (r := wipeRun D) rfl F.prog F.sizes F.consts i.sizes.1
  obtain ⟨_, _, _, form, -⟩ := M.form (wipeRun (D.paced (x.mem.getD 119 0).toNat))
  have dp := M.deep (wipeRun (D.paced (x.mem.getD 119 0).toNat)) _ rfl Paces.wipes
  have n0 : x.n = 0 := F.sizes.2.2.2.1
  change x.For (call (wipeRun (D.paced _))) at For
  generalize call (wipeRun _) = g at *
  have ge : g.entry = entry x.prog ∧ g.stack = stack x.prog x.n ∧ g.out = 0 := ⟨by rw [form, F.prog]; rfl, by rw [dp, F.prog, n0]; rfl, by rw [form]; rfl⟩
  obtain ⟨s, k, e⟩ := h.call ho i ge.1 ge.2.1 For (.of_tidy (.of_valid v op ge.2.2) op re (fun _ => rfl) (Bool.and_eq_true_iff.1 wi).1 kp)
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

/-- One run, with the results G of its call and the words T that it leaves. -/
theorem run_done_on (M : AssemblyAt env p As entry stack call C D R X free) (h : ForeignAt pick env p entry stack As symbol more control place Y) (ho : pick x) (hi : x.In m pr w t a b o) {i} (n : i ∈ reach D)
    (F : x.Fits (D.runOf i) free) {G} (hG : Performed env p (h.full x).A (call ((D.paced (x.mem.getD 119 0).toNat).runOf i)) i G) {f J : List W}
    (hf : f = low ((List.range (D.runOf i).results).map ((G (x.all (D.runOf i) control ++ (h.full x).back :: (h.full x).saved)).getD · 0)))
    (hJ : i < 100 → ∃ c y, let g := call ((D.paced (x.mem.getD 119 0).toNat).runOf i); let Z := x.all (D.runOf i) control ++ (h.full x).back :: (h.full x).saved
      Halts env p c y ∧ g.opens (h.full x).A p.data.length c ∧ g.returns (h.full x).A p.data.length c ∧
      ∀ s s', x.For g → Entered env p g.entry g.stack (h.full x) control x s → c.Post env p (h.full x).β Z (y Z) s s' → ∀ k < memoryWords, WordIs p s'.mem (h.full x).β k (J.getD k 0)) :
    ∃ m', Y (symbol x.prog) ([pr, w, t, a, b, o] ++ more) m = some (.int (f.headD 0).toNat, m') ∧ Becomes m m' w o x.n (after (D.runOf i) free x.mem f J) f.tail := by
  have tl := M.told _ (h.full_A ho hi) _ i n F.pace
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
  have ge : g.entry = entry x.prog ∧ g.stack = stack x.prog x.n ∧ g.out = r.out ∧ g.memOut = r.memOut ∧ g.secret = r.secret ∧ g.keeps = mo ++ r.keeps ∧
      g.consts = ((D.paced v).constants.zipIdx.map (·.swap)).filter (!un.contains ·.1) := by subst hg; exact ⟨by rw [F.prog], by rw [F.prog, F.sizes.2.2.2.1], rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ge
  obtain ⟨s, k, e⟩ := h.call ho hi g1 g2 For tl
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
theorem foreign_does_at (M : AssemblyAt env p As entry stack call C D R X free) (cv : ∀ x, Asked D free x → pick x) (h : ForeignAt pick env p entry stack As symbol more control place Y) :
    ∃ f J : ℕ → List W → List W, (∀ i ∈ reach D, ∀ y, Computes C D R X i y (f i y) ∧ (f i y).length = (D.runOf i).results) ∧ (∀ i y, (J i y).length = memoryWords) ∧
      ∀ runs : List (ℕ × Run), runs ≠ [] → (∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1) → ∀ pr w t a b o m v m', Does runs free f J control pr w t a b o m v m' →
        ∃ l, (l = [256] ∧ (∃ x : Handed, x.Fits (wipeRun D) free) ∨ ∃ e ∈ runs, l = e.2.prog) ∧ Y (symbol l) ([pr, w, t, a, b, o] ++ more) m = some (v, m') := by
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
    obtain ⟨m2, q, B'⟩ := wipe_done_on M h (cv _ (.inl ⟨F.prog, F.sizes, F.pace, F.consts⟩)) hz ⟨F.prog, F.sizes, F.pace, F.consts⟩
    exact ⟨z.prog, .inl ⟨F.prog, z, F.prog, F.sizes, F.pace, F.consts⟩, B.unique B' ▸ q⟩
  obtain ⟨i, r⟩ := e
  obtain ⟨n, rfl⟩ : i ∈ reach D ∧ r = D.runOf i := hr _ he
  refine ⟨z.prog, .inr ⟨_, he, F.prog⟩, ?_⟩
  have rd : x i (z.all (D.runOf i) control) = z := read_all F hz.sizes.1
  have ho := cv _ (.inr ⟨i, n, F⟩)
  have hA := h.full_A ho hz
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
  obtain ⟨m2, q, B'⟩ := run_done_on M h ho hz n F (hG _ hA _ i n F.pace).1 rfl fun lt => by
    obtain ⟨t1, t2, t3, t4⟩ := hT _ hA _ i n F.pace
    exact ⟨_, _, t1, t2, t3, fun s s' a b d k hk => by rw [getD_range hk]; exact t4 _ z s s' _ rfl a b d k hk⟩
  exact B.unique B' ▸ q

theorem foreign_does_on {entry symbol} (M : AssemblyBy env p As entry stack call C D R X free) (cv : ∀ x, Asked D free x → pick x) (h : ForeignBy pick env p entry stack As symbol more control place Y) :
    ∃ f J : ℕ → List W → List W, (∀ i ∈ reach D, ∀ y, Computes C D R X i y (f i y) ∧ (f i y).length = (D.runOf i).results) ∧ (∀ i y, (J i y).length = memoryWords) ∧
      ∀ runs : List (ℕ × Run), runs ≠ [] → (∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1) → ∀ pr w t a b o m v m', Does runs free f J control pr w t a b o m v m' →
        Y symbol ([pr, w, t, a, b, o] ++ more) m = some (v, m') :=
  let ⟨f, J, a, b, c⟩ := foreign_does_at (symbol := fun _ => symbol) M cv h
  ⟨f, J, a, b, fun r n o _ _ _ _ _ _ _ _ _ d => let ⟨_, _, q⟩ := c r n o _ _ _ _ _ _ _ _ _ d; q⟩

/-- STATUS: as `foreign_does`, where what a program on secrets leaves is told from the masked words. -/
theorem foreign_quiet_at (M : AssemblyAt env p As entry stack call C D R X free) (S : Silent env p As call D) (bl : Blind D place) (cv : ∀ x, Asked D free x → pick x) (h : ForeignAt pick env p entry stack As symbol more control place Y) :
    ∃ f J : ℕ → List W → List W, (∀ i ∈ reach D, ∀ y, Computes C D R X i y (f i y) ∧ (f i y).length = (D.runOf i).results) ∧ (∀ i y, (J i y).length = memoryWords) ∧
      ∀ runs : List (ℕ × Run), runs ≠ [] → (∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1) → ∀ pr w t a b o m v m', Does runs free f (fun i y => J i (mask i (D.runOf i) y)) control pr w t a b o m v m' →
        ∃ l, (l = [256] ∧ (∃ x : Handed, x.Fits (wipeRun D) free) ∨ ∃ e ∈ runs, l = e.2.prog) ∧ Y (symbol l) ([pr, w, t, a, b, o] ++ more) m = some (v, m') := by
  have sv := M.performed
  choose! G hG using sv
  have tl := fun A hA v i hi hv => Told.fn (control := control) (M.told A hA v i hi hv)
  choose! c y T hT using tl
  have sw := S.wipes
  choose! c' y' mg hW using sw
  obtain ⟨A0, h0⟩ := List.exists_mem_of_ne_nil _ M.some
  let x (i) (y : List W) := Handed.read (D.runOf i) y
  let A (i y) := if (h.full (x i y)).A ∈ As then (h.full (x i y)).A else A0
  let v (i y) := if ((x i y).mem.getD 119 0).toNat ∈ Paces.of (D.runOf i) then ((x i y).mem.getD 119 0).toNat else (Paces.of (D.runOf i)).head (Paces.some _)
  let Z (i y) := words y (List.range (D.runOf i).all) ++ (h.full (x i y)).back :: (h.full (x i y)).saved
  have so := M.sound
  simp only [sound, fits, Bool.and_eq_true, List.all_eq_true (l := reach D)] at so
  refine ⟨fun i y => low ((List.range (D.runOf i).results).map ((G (A i y) (v i y) i (Z i y)).getD · 0)),
    fun i y => (List.range memoryWords).map fun k => if (D.runOf i).secret && i < 100 then silent env p (c' (A i y) (v i y) i) (D.runOf i) (h.full (x i y)).β control (x i y).mem k
      else (T (A i y) (v i y) i (h.full (x i y)).β (Z i y) k).getD ((x i y).mem.getD k 0), fun i hi y => ⟨?_, by simp [low_length]⟩, fun _ _ => by simp, ?_⟩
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
    obtain ⟨m2, q, B'⟩ := wipe_done_on M h (cv _ (.inl ⟨F.prog, F.sizes, F.pace, F.consts⟩)) hz ⟨F.prog, F.sizes, F.pace, F.consts⟩
    exact ⟨z.prog, .inl ⟨F.prog, z, F.prog, F.sizes, F.pace, F.consts⟩, B.unique B' ▸ q⟩
  obtain ⟨i, r⟩ := e
  obtain ⟨n, rfl⟩ : i ∈ reach D ∧ r = D.runOf i := hr _ he
  refine ⟨z.prog, .inr ⟨_, he, F.prog⟩, ?_⟩
  have rd : x i (z.all (D.runOf i) control) = z := read_all F hz.sizes.1
  have ho := cv _ (.inr ⟨i, n, F⟩)
  have hA := h.full_A ho hz
  have ea : A i (z.all (D.runOf i) control) = (h.full z).A := by simp only [A, rd, hA, if_true]
  have ev : v i (z.all (D.runOf i) control) = (z.mem.getD 119 0).toNat := by simp only [v, rd, F.pace, if_true]
  have ez : Z i (z.all (D.runOf i) control) = z.all (D.runOf i) control ++ (h.full z).back :: (h.full z).saved := by
    have ln : (z.all (D.runOf i) control).length = (D.runOf i).all := by
      obtain ⟨-, ⟨f2, -, -, -, f6, f7, f8⟩, -⟩ := F
      simp [Handed.all, words, f2, f6, f7, f8, hz.sizes.1, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt]; omega
    simp only [Z, rd]; congr 1
    exact List.ext_getElem (by simp [words, ln]) fun j h1 h2 => by simp [words, h2]
  dsimp only at B ⊢
  rw [ea, ev, ez] at B ⊢
  obtain ⟨m2, q, B'⟩ := run_done_on M h ho hz n F (hG _ hA _ i n F.pace).1 rfl (J := (List.range memoryWords).map fun k => if (D.runOf i).secret && i < 100 then
      silent env p (c' (h.full z).A (z.mem.getD 119 0).toNat i) (D.runOf i) (h.full z).β control z.mem k
      else (T (h.full z).A (z.mem.getD 119 0).toNat i (h.full z).β (z.all (D.runOf i) control ++ (h.full z).back :: (h.full z).saved) k).getD (z.mem.getD k 0)) fun lt => by
    by_cases sec : ((D.runOf i).secret && i < 100) = true
    · obtain ⟨t1, t2, t3, t4⟩ := hW _ hA _ i n F.pace sec
      obtain ⟨_, _, _, form, -⟩ := M.form ((D.paced (z.mem.getD 119 0).toNat).runOf i)
      refine ⟨_, _, t1, t2, t3, fun s s' a b d k hk => ?_⟩
      rw [getD_range hk, if_pos sec]
      have rp := run_paced (D := D) (z.mem.getD 119 0).toNat i
      exact silent_word (r := D.runOf i) a t2 t4 b (by rw [form, rp]) (by rw [form, rp]; exact (S.bare i n sec).1) (by rw [form, rp]; rfl) (by rw [form, rp]; exact d) hk
    · obtain ⟨t1, t2, t3, t4⟩ := hT _ hA _ i n F.pace
      exact ⟨_, _, t1, t2, t3, fun s s' a b d k hk => by rw [getD_range hk, if_neg sec]; exact t4 _ z s s' _ rfl a b d k hk⟩
  refine B.unique (?_ : Becomes _ m2 _ _ _ _ _) ▸ q
  convert B' using 2
  by_cases sec : ((D.runOf i).secret && i < 100) = true
  · obtain ⟨e1, e2⟩ := read_mask (control := control) F hz.sizes.1 sec
    have pl : place (x i (mask i (D.runOf i) (z.all (D.runOf i) control))) = place z := bl i n sec _ _ e1 F.prog (read_sizes F hz.sizes.1) e2
    have fa (u) : (h.full u).A = (place u).1 ∧ (h.full u).β = (place u).2 := by unfold ForeignAt.full; split <;> exact ⟨rfl, rfl⟩
    have a' : A i (mask i (D.runOf i) (z.all (D.runOf i) control)) = (h.full z).A := by
      simp only [A]; rw [(fa _).1, pl, ← (fa z).1, if_pos hA]
    have v' : v i (mask i (D.runOf i) (z.all (D.runOf i) control)) = (z.mem.getD 119 0).toNat := by
      simp only [v]; rw [e2 119 (S.bare i n sec).2, if_pos F.pace]
    refine List.map_congr_left fun k _ => ?_
    rw [if_pos sec, if_pos sec, a', v', (fa _).2, pl, ← (fa z).2]
    unfold silent
    split <;> [rfl; rw [e2 k ‹_›]]
  · rw [show mask i (D.runOf i) (z.all (D.runOf i) control) = z.all (D.runOf i) control from if_neg sec, ea, ev, ez, rd]

theorem foreign_quiet_on {entry symbol} (M : AssemblyBy env p As entry stack call C D R X free) (S : Silent env p As call D) (bl : Blind D place) (cv : ∀ x, Asked D free x → pick x) (h : ForeignBy pick env p entry stack As symbol more control place Y) :
    ∃ f J : ℕ → List W → List W, (∀ i ∈ reach D, ∀ y, Computes C D R X i y (f i y) ∧ (f i y).length = (D.runOf i).results) ∧ (∀ i y, (J i y).length = memoryWords) ∧
      ∀ runs : List (ℕ × Run), runs ≠ [] → (∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1) → ∀ pr w t a b o m v m', Does runs free f (fun i y => J i (mask i (D.runOf i) y)) control pr w t a b o m v m' →
        Y symbol ([pr, w, t, a, b, o] ++ more) m = some (v, m') :=
  let ⟨f, J, a, b, c⟩ := foreign_quiet_at (symbol := fun _ => symbol) M S bl cv h
  ⟨f, J, a, b, fun r n o _ _ _ _ _ _ _ _ _ d => let ⟨_, _, q⟩ := c r n o _ _ _ _ _ _ _ _ _ d; q⟩
end

section
open Isa Isa.Core Isa.X86 Isa.Sym Aeneas Aeneas.Join Prep
variable {pick : Handed → Prop} {env : Env} {p : Program} {As : List Abi} {entry : List ℕ → ℕ} {stack : List ℕ → ℕ → ℕ} {call : Run → Call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free st : List ℕ} {pace : ℕ}
variable {symbol more control place} {Y : Edge.Outside} {x : Handed} {m pr w t a b o}

theorem piece_done_on (M : AssemblyAt env p As entry stack call C D R X free) (h : ForeignAt pick env p entry stack As symbol more control place Y) (ho : pick x) (hi : x.In m pr w t a b o) {l} (lt : ∀ c ∈ st, c < memoryWords)
    (F : x.Fits (plain D l) free) (tl : Told env p (h.full x).A (call (onCells (D.paced (x.mem.getD 119 0).toNat) st l))) {G} (hG : Performs env p (h.full x).A (call (onCells (D.paced (x.mem.getD 119 0).toNat) st l)) 0 G) {J : List W → List W} {z} (hz : z = control :: x.mem ++ (h.full x).back :: (h.full x).saved)
    (hJ : ∃ c y, let g := call (onCells (D.paced (x.mem.getD 119 0).toNat) st l)
      Halts env p c y ∧ g.opens (h.full x).A p.data.length c ∧ g.returns (h.full x).A p.data.length c ∧
      ∀ s s', x.For g → Entered env p g.entry g.stack (h.full x) control x s → c.Post env p (h.full x).β (feed st z) (y (feed st z)) s s' → ∀ k < memoryWords, WordIs p s'.mem (h.full x).β k ((J z).getD k 0)) :
    ∃ m', Y (symbol x.prog) ([pr, w, t, a, b, o] ++ more) m = some (.int (((merged st G J z).getD 0 0).toNat % 2 ^ 32), m') ∧ Becomes m m' w o 0 (later (plain D l) free x.mem (merged st G J z)) [] := by
  have For : x.For (call (onCells (D.paced (x.mem.getD 119 0).toNat) st l)) := fits_for M (r := onCells D st l) rfl F.prog F.sizes F.consts hi.sizes.1
  have so := M.sound
  simp only [sound, Bool.and_eq_true, decide_eq_true_eq] at so
  have len := so.1.1.2
  have f0 := F.prog
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := F.sizes
  simp only [plain, cellsOf, Nat.reduceAdd, Nat.reduceDiv] at f1 f4 f5 f6 f7
  generalize (x.mem.getD 119 0).toNat = v at *
  generalize hg : call (onCells (D.paced v) st l) = g at *
  obtain ⟨mo, sh, un, form, -, kp', -⟩ := M.form (onCells (D.paced v) st l)
  rw [form, M.deep (onCells (D.paced v) st l) v rfl (Paces.cells _)] at hg
  have all : x.all g.toRun control ++ (h.full x).back :: (h.full x).saved = feed st z := by
    subst hg hz
    simp only [Handed.all, onCells, feed, List.length_eq_zero_iff.1 f1, List.length_eq_zero_iff.1 f5, List.length_eq_zero_iff.1 f6, List.length_eq_zero_iff.1 f7, List.append_nil, List.cons_append, List.tail_cons, List.append_assoc]
    congr 1
    exact List.map_congr_left fun c hc => (List.getD_append _ _ _ _ (hi.sizes.1 ▸ lt c hc)).symm
  have ge : g.entry = entry x.prog ∧ g.stack = stack x.prog x.n ∧ g.out = 0 ∧ g.memOut = st ∧ g.secret = false ∧ g.keeps = mo ++ [] ∧
      g.consts = ((D.paced v).constants.zipIdx.map (·.swap)).filter (!un.contains ·.1) := by subst hg; exact ⟨by rw [f0]; rfl, by rw [f0, f4]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ge
  obtain ⟨s, k, e⟩ := h.call ho hi g1 g2 For tl
  obtain ⟨c, vd, op, re, -⟩ := hG
  have en : Halts env p c G := vd.elim .of_over fun vd => .of_valid vd.1 op g3
  obtain ⟨s', m', mem, out, post, q, ⟨b1, b2, b3, -⟩, ls, -⟩ := e g c G g1 g2 For en op re
  rw [all] at post q
  obtain ⟨-, -, r3⟩ := results op re post
  refine ⟨m', q, b1, f4 ▸ b2, b3.congr (bytes_of_words fun j hj => ?_), .inl rfl⟩
  rw [later, getD_range hj]
  split
  · rename_i kp
    have inn : j ∈ g.keeps ++ g.consts.map (·.1) := by
      have key (j) (a : j < D.constants.length) (b : j ∉ free ∨ j = 119) : j ∈ g.keeps ++ g.consts.map (·.1) := g6 ▸ g7 ▸ held kp' (by simpa [Dump.paced] using a) b
      obtain ⟨-, kp | ⟨-, rfl | ⟨kp, nf⟩⟩⟩ := mem_kept.1 kp
      · cases kp
      · exact key _ len (.inr rfl)
      · refine key _ ?_ (.inl nf)
        simp only [plain, List.map_map, List.mem_map] at kp
        obtain ⟨z, hz, rfl⟩ := kp
        exact (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hz)).1
    refine WordIs.of ls hj (stays For op k (by rw [all]; exact post) hj fun u hu => ?_)
    simp only [Call.returns, Bool.and_eq_true, g5, Bool.false_or, List.all_eq_true, Option.isNone_iff_eq_none] at re
    by_contra ne
    exact placeTrie_none (re.1.1.1.1.1 j inn) (List.mem_filterMap.2 ⟨_, hu, by simp [ne]⟩)
  rw [merged, Nat.add_comm 1, List.getD_cons_succ, getD_range hj]
  split
  · rename_i ms
    have := r3 (st.idxOf j) (by rw [g4]; exact List.idxOf_lt_length_of_mem ms)
    simp only [g4, g3, List.getElem_idxOf] at this
    exact WordIs.of ls hj (this hj)
  · obtain ⟨c', y, en', op', re', tell⟩ := hJ
    obtain ⟨s2, m2, mem2, -, post2, q2, ⟨-, -, c3, -⟩, l2, -⟩ := e g c' y g1 g2 For en' op' re'
    rw [all] at post2
    cases (Prod.mk.inj (Option.some.inj (q.symm.trans q2))).2
    rw [words_of_bytes (b3.same c3) j hj]
    exact WordIs.of l2 hj (tell s s2 For k post2 j hj)

/-- For programs of E with the results g, words J and e, such that the foreign call does what the stand-in does with them. -/
theorem foreign_writes_on {entry symbol} (M : AssemblyAt env p As (fun _ => entry) stack call C D R X free) (h : ∀ u, ForeignAt pick env p (fun _ => entry) stack As (fun _ => symbol) [u] control place Y) {E : Dump} {i} (ec : E.constants = D.constants)
    (cw : ∀ x : Handed, x.Fits (wipeRun D) free → pick x) (cp : ∀ k (hk : k < (E.pieces i).length) (x : Handed), x.Fits (plain D (E.pieces i)[k].1) free → pick x)
    (lt : ∀ c ∈ st, c < memoryWords) {g : ℕ → List W → List W}
    (hg : ∀ k (hk : k < (E.pieces i).length), ∀ A ∈ As, ∀ v, Paced free pace v → Performs env p A (call (onCells (D.paced v) st (E.pieces i)[k].1)) 0 (g k))
    (tl : ∀ k (hk : k < (E.pieces i).length), ∀ A ∈ As, ∀ v ∈ Paces.piece, Told env p A (call (onCells (D.paced v) st (E.pieces i)[k].1))) :
    ∃ J e : ℕ → List W → List W, ∀ pr w t a b o u k m v m', Writes E i free pace (fun k y => merged st (g k) (J k) (trailed (1 + memoryWords) (e k y) y)) control pr w t a b o k m v m' →
      Y symbol ([pr, w, t, a, b, o] ++ [u]) m = some (v, m') := by
  have pl (l) : plain E l = plain D l := by rw [plain, ec]; rfl
  have tf := fun k hk A hA v hv => Told.fn (control := control) (tl k hk A hA v hv)
  choose! c y T hT using tf
  let x (k) (y : List W) : Handed := ⟨((E.pieces i).getD k default).1, (y.drop 1).take memoryWords, [], [], [], [], 0, 0, 0⟩
  let J (k) (z : List W) := (List.range memoryWords).map fun j => (T k ((h .unset).full (x k z)).A ((x k z).mem.getD 119 0).toNat ((h .unset).full (x k z)).β (feed st z) j).getD ((x k z).mem.getD j 0)
  refine ⟨J, fun k y => ((h .unset).full (x k y)).back :: ((h .unset).full (x k y)).saved, ?_⟩
  rintro pr w t a b o u k m v m' ⟨z, hz, ⟨F, rfl, B⟩ | ⟨hk, F, pc, rfl, B⟩⟩
  · rw [show wipeRun E = wipeRun D by rw [wipeRun, ec]; rfl] at F
    obtain ⟨m2, q, B'⟩ := wipe_done_on M (h u) (cw _ ⟨F.prog, F.sizes, F.pace, F.consts⟩) hz ⟨F.prog, F.sizes, F.pace, F.consts⟩
    exact B.unique B' ▸ q
  rw [pl] at F B
  have lm := hz.sizes.1
  have rd (more) : x k (control :: z.mem ++ more) = z := by
    obtain ⟨f0, ⟨f1, f2, f3, f4, f5, f6, f7⟩, -⟩ := F
    obtain ⟨prog, mem, tables, in0, in1, out, n0, n1, n⟩ := z
    simp only [x, Handed.mk.injEq, List.getD_eq_getElem _ _ hk, plain, cellsOf, Nat.reduceAdd, Nat.reduceDiv] at f0 f1 f2 f3 f4 f5 f6 f7 lm ⊢
    exact ⟨f0.symm, by simp [← lm], (List.length_eq_zero_iff.1 f1).symm, (List.length_eq_zero_iff.1 f5).symm, (List.length_eq_zero_iff.1 f6).symm, (List.length_eq_zero_iff.1 f7).symm, f2.symm, f3.symm, f4.symm⟩
  have r0 : x k (control :: z.mem) = z := by simpa using rd []
  have bh (e) : trailed (1 + memoryWords) e (control :: z.mem) = control :: z.mem ++ e := by
    refine congrArg (· ++ e) (List.ext_getElem (by simp [words, lm, Nat.add_comm]) fun j h1 h2 => ?_)
    simp only [words, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]
  have hA : ((h .unset).full z).A ∈ As := (h u).full_A (cp k hk _ F) hz
  simp only [r0, bh] at B ⊢
  obtain ⟨m2, q, B'⟩ := piece_done_on M (h u) (cp k hk _ F) hz lt F (tl k hk _ hA _ (Paces.pieces .. ▸ F.pace)) (hg k hk _ hA _ ⟨Paces.pieces .. ▸ F.pace, fun n => by rw [pc n, paceAt]; split <;> simp⟩) (J := J k) rfl
    ⟨_, _, (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).1, (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).2.1, (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).2.2.1, fun s s' a b d j hj => by
      simp only [J]; rw [getD_range hj, rd]; exact (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).2.2.2 _ _ _ _ _ rfl a b d j hj⟩
  exact B.unique B' ▸ q
end

section
open Isa NistP.Edge Text
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {As entry stack call} {C : Curve} {D R} {X : Format C.p} {free symbol rest P a n control place Y}

/-- What both theorems below need: functions outside that obey, under which the stand-in does what the foreign call does. -/
theorem across_on {stack} (M : AssemblyBy env p As entry stack call C D R X free) (h : ForeignBy (Asked D free) env p entry stack As symbol (rest.toList.map .int) control place Y) (r : ready D symbol P a n) :
    ∃ Z f J, Obeys Z C D R X f ∧ Leaves Z D J control ∧ P.funcs.lookup symbol = none ∧ P.funcs.all (avoids own ·.2.body) ∧ own (Text.entry D a n).name = false ∧ (∀ g x m r, Z g x m = some r → own g) ∧
      ∀ x m v m', Clean own m → Edge.Ran (P.with symbol (stand (runsFor D a (min n D.form.size)) free rest)) Z symbol x m v m' → Y symbol x m = some (v, m') ∧ Plain own v ∧ Clean own m' := by
  obtain ⟨f, J, c, l, d⟩ := foreign_does_on M (fun _ a => a) h
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at r
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, -⟩ := r
  have rs := runs_of (D := D) (a := a) (Nat.min_le_right n _)
  have new : P.funcs.lookup symbol = none := by
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at r2; exact r2.1.1
  refine ⟨strict D f J control, f, J, (strict_obeys c l).1, (strict_obeys c l).2, new, r3, r4, fun _ _ _ _ e => (strict_named e).own, fun x m v m' k e => ?_⟩
  obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := stand_does r1 r2 rs (fun i hi y => (c i hi y).2) l e
  exact ⟨d _ (by rintro e; simp [e, fine] at r1) rs _ _ _ _ _ _ _ _ _ q, q.clean k⟩

/-- a text that answers with the stand-in answers without it, if the calls of symbol are runs of a machine that is proved. -/
theorem Stands.crossed_by {stack} (M : AssemblyBy env p As entry stack call C D R X free) (h : ForeignBy (Asked D free) env p entry stack As symbol (rest.toList.map .int) control place Y)
    (s : Stands C D R X symbol free rest P a n) : AnswersFrom Y C D X P a n :=
  let ⟨Z, f, J, o, l, new, code, nm, named, same⟩ := across_on M h s.1
  answers_from new code same named nm (s.2 Z f J control o l)

/-- and what it forgets with the stand-in, outside the words of but, it forgets without it. -/
theorem Drops.crossed_by {but} {stack} (M : AssemblyBy env p As entry stack call C D R X free) (h : ForeignBy (Asked D free) env p entry stack As symbol (rest.toList.map .int) control place Y)
    (s : Drops C D symbol free rest P a n but) : ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) but :=
  let ⟨Z, f, J, o, l, new, code, nm, named, same⟩ := across_on M h s.1
  forgets_from new code same named nm (s.2 R X Z f J control o l)

/-- if the calls of symbol are runs of a machine that is proved and wipes, at places that do not depend on secrets, then the work area after the call, the machine's memory included,
depends on d, k and the digest only through the status. -/
theorem Clears.crossed_by {stack} (M : AssemblyBy env p As entry stack call C D R X free) (S : Silent env p As call D) (bl : Blind D place)
    (h : ForeignBy (Asked D free) env p entry stack As symbol (rest.toList.map .int) control place Y) (s : Clears C D symbol free rest P a n) :
    ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun _ => false := by
  obtain ⟨f, J, c, l, d⟩ := foreign_quiet_on M S bl (fun _ a => a) h
  obtain ⟨r, s⟩ := s
  simp only [ready, Bool.and_eq_true, Bool.not_eq_true'] at r
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, -⟩ := r
  have rs := runs_of (D := D) (a := a) (Nat.min_le_right n _)
  have new : P.funcs.lookup symbol = none := by
    simp only [unnamed, List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at r2; exact r2.1.1
  refine forgets_from new r3 (fun x m v m' k e => ?_) (fun _ _ _ _ e => (strict_named e).own) r4 (s R X _ f J control (strict_obeys c l).1 (strict_obeys c l).2)
  obtain ⟨pr, w, t, i0, i1, o, rfl, q⟩ := quiet_does r1 r2 rs (fun i hi y => (c i hi y).2) l e
  exact ⟨d _ (by rintro e; simp [e, fine] at r1) rs _ _ _ _ _ _ _ _ _ q, q.clean k⟩

/-- STATUS: a text that answers with the stand-in answers without it, if the calls of symbol are runs of a machine that is proved. -/
theorem Stands.crossed_on (M : Assembly env p As entry stack call C D R X free) (h : ForeignOn (Asked D free) env p entry stack As symbol (rest.toList.map .int) control place Y)
    (s : Stands C D R X symbol free rest P a n) : AnswersFrom Y C D X P a n := s.crossed_by M h

/-- STATUS: and what it forgets with the stand-in, outside the words of but, it forgets without it. -/
theorem Drops.crossed_on {but} (M : Assembly env p As entry stack call C D R X free) (h : ForeignOn (Asked D free) env p entry stack As symbol (rest.toList.map .int) control place Y)
    (s : Drops C D symbol free rest P a n but) : ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) but := s.crossed_by M h

/-- STATUS: if the calls of symbol are runs of a machine that is proved and wipes, at places that do not depend on secrets, then the work area after the call, the machine's memory included,
depends on d, k and the digest only through the status. -/
theorem Clears.crossed_on (M : Assembly env p As entry stack call C D R X free) (S : Silent env p As call D) (bl : Blind D place)
    (h : ForeignOn (Asked D free) env p entry stack As symbol (rest.toList.map .int) control place Y) (s : Clears C D symbol free rest P a n) :
    ForgetsFrom P Y (Text.entry D a n true) 27 (cellsOf (outBytes D.form.size a)) fun _ => false := s.crossed_by M S bl h

end

section
open Isa NistP.Edge NistP.Edge.Sym Prep
variable {env : Isa.Core.Env} {p : Isa.Core.Program} {As at' stack call} {C : Curve} {D R} {X : Format C.p} {free st pace P control place} {Y : Outside}

/-- STATUS: a text that prepares keys or peers with the stand-in does so without it, if the calls of fastp_code are runs of a machine that is proved. -/
theorem Readies.crossed_on {i} (M : Assembly env p As at' stack call C D R X free) {R'} (W : Writers env p As call C D R' X free st pace) (hi : i ∈ [0, 3]) (md : smallish D i)
    (h : ∀ u, ForeignOn (Built D free [i]) env p at' stack As "fastp_code" [u] control place Y) (s : Readies C X D free pace P i) : PreparesFrom Y C X D P i := by
  have hi' : i ∈ [0, 1, 3] := by simp at hi ⊢; omega
  obtain ⟨lt, g, a, b⟩ := W.family hi'
  obtain ⟨J, e, same⟩ := foreign_writes_on M h rfl (fun _ F => .inl F) (fun k hk _ F => .inr ⟨i, .head _, _, List.getElem_mem hk, F⟩) lt a fun k hk => W.told i hi' _ (List.getElem_mem hk)
  intro ι x y seed h1 h2 h3 h4 h5 h6 m args w c ld I pw g1 g2
  obtain ⟨o, ⟨v, m', r, z⟩, q⟩ := s.2 _ _ control (strictly_serves fun _ _ => merged_length) (b J e) ι x y seed h1 h2 h3 h4 h5 h6 m args w ld I pw g1 g2
  exact ⟨o, ⟨v, m', without s.1 md (fun _ _ => merged_length) same (by simp at hi; rcases hi with rfl | rfl <;> simp only [entry] <;> decide +kernel) (plain_ins I) c r, z⟩, q⟩

/-- STATUS: and so for fastp_init. -/
theorem Starts.crossed_on {head known} (M : Assembly env p As at' stack call C D R X free) {R'} (W : Writers env p As call C D R' X free st pace) (md : smallish (Small.Init.both D) 0) (c : Small.Init.fit D)
    (h : ∀ u, ForeignOn (Built D free [0, 1]) env p at' stack As "fastp_code" [u] control place Y) (s : Starts C X D free pace P head known) : MakesFrom Y C X D P head known := by
  simp only [Small.Init.fit, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨c, pos⟩ := c
  obtain ⟨lt, g0, a0, b0⟩ := W.family (i := 0) (by decide)
  obtain ⟨-, g1, a1, b1⟩ := W.family (i := 1) (by decide)
  have len := congrArg List.length c
  simp only [List.length_map, List.length_append] at len
  have which (k) (hk : k < ((Small.Init.both D).pieces 0).length) : (∃ q : k < (D.pieces 0).length, ((Small.Init.both D).pieces 0)[k].1 = (D.pieces 0)[k].1) ∨
      ¬ k < (D.pieces 0).length ∧ ∃ q : k - (D.pieces 0).length < (D.pieces 1).length, ((Small.Init.both D).pieces 0)[k].1 = (D.pieces 1)[k - (D.pieces 0).length].1 := by
    have e : ((Small.Init.both D).pieces 0)[k].1 = ((D.pieces 0).map (·.1) ++ (D.pieces 1).map (·.1))[k]'(by simp; omega) := by simp only [← c, List.getElem_map]
    by_cases q : k < (D.pieces 0).length
    · exact .inl ⟨q, by rw [e, List.getElem_append_left (by simpa using q), List.getElem_map]⟩
    · exact .inr ⟨q, by omega, by rw [e, List.getElem_append_right (by simpa using q), List.getElem_map]; simp only [List.length_map]⟩
  obtain ⟨J, e, same⟩ := foreign_writes_on (E := Small.Init.both D) (i := 0) (pace := pace) (g := fun k => if k < (D.pieces 0).length then g0 k else g1 (k - (D.pieces 0).length)) M h rfl (fun _ F => .inl F)
    (fun k hk _ F => by rcases which k hk with ⟨q, z⟩ | ⟨-, q, z⟩ <;> rw [z] at F <;> [exact .inr ⟨0, by simp, _, List.getElem_mem q, F⟩; exact .inr ⟨1, by simp, _, List.getElem_mem q, F⟩]) lt
    (fun k hk => by rcases which k hk with ⟨q, z⟩ | ⟨n, q, z⟩ <;> rw [z] <;> [simpa only [q, if_true] using a0 k q; simpa only [n, if_false] using a1 _ q])
    fun k hk => by rcases which k hk with ⟨q, z⟩ | ⟨-, q, z⟩ <;> rw [z] <;> [exact W.told 0 (by decide) _ (List.getElem_mem q); exact W.told 1 (by decide) _ (List.getElem_mem q)]
  generalize hH : (fun k y => merged st (if k < (D.pieces 0).length then g0 k else g1 (k - (D.pieces 0).length)) (J k) (trailed (1 + memoryWords) (e k y) y)) = H at same
  have lh (k y) : (H k y).length = 1 + memoryWords := by subst hH; exact merged_length
  have c0 : Builds C X D 0 H := Small.Init.Builds.congr (b0 J e) pos fun k hk => by subst hH; funext y; simp only [hk, if_true]
  have c1 : Builds C X D 1 fun k => H ((D.pieces 0).length + k) := by
    subst hH
    simp only [Nat.not_lt.2 (Nat.le_add_right ..), if_false, Nat.add_sub_cancel_left]
    exact b1 (fun k => J ((D.pieces 0).length + k)) fun k => e ((D.pieces 0).length + k)
  have nm : mine (Small.Init.entry D head.length).name = false := show mine "fastp_make" = false by decide +kernel
  intro m args w cl ld I pw
  obtain ⟨o, ⟨v, m', r, z⟩, q⟩ := s.2 _ H control (strictly_serves lh) c0 c1 m args w ld I pw
  exact ⟨o, ⟨v, m', without s.1 md lh same nm (plain_ins I) cl r, z⟩, q⟩
end

/-! ## Every family of entries meets ForeignOn, also with the output on an input -/
section
open Classical Isa Isa.Core Isa.X86 Isa.Sym Isa.Abi Aeneas Aeneas.Join _root_.Aeneas.Std

/-- The memory and n bytes of output come back from the addresses β. -/
noncomputable def backFrom (d : ℕ) (β : ℕ → W) (m : Edge.Mem) (w o : Edge.Val) (n : ℕ) (μ : Mem) : Edge.Mem :=
  let cell (b i : ℕ) (c : Edge.Cell) : Edge.Cell :=
    if Inside w (8 * memoryWords) b i then .byte ⟨μ (addr β (d + 2) (i - off w))⟩ else if Inside o n b i then .byte ⟨μ (addr β (d + 6) (i - off o))⟩ else c
  m.mapIdx fun b x => { x with cells := x.cells.mapIdx (cell b) }

theorem backFrom_shape (d β m w o n μ b) : Edge.Sym.shape (backFrom d β m w o n μ) b = Edge.Sym.shape m b := by
  simp only [Edge.Sym.shape, backFrom, Array.getElem?_mapIdx, Option.map_map]; congr 1; funext x; simp

theorem backFrom_cell {d β} {m : Edge.Mem} {w o n μ b i} (x) (hx : m[b]? = some x) (hi : i < x.cells.size) : (backFrom d β m w o n μ).cell b i =
    if Inside w (8 * memoryWords) b i then .byte ⟨μ (addr β (d + 2) (i - off w))⟩ else if Inside o n b i then .byte ⟨μ (addr β (d + 6) (i - off o))⟩ else m.cell b i := by
  simp [Edge.Mem.cell, backFrom, Array.getElem?_mapIdx, hx, hi]

theorem backFrom_none {d β} {m : Edge.Mem} {w o n μ b i} (h : ∀ x, m[b]? = some x → x.cells.size ≤ i) : (backFrom d β m w o n μ).cell b i = m.cell b i := by
  cases e : m[b]? with
  | none => simp [Edge.Mem.cell, backFrom, Array.getElem?_mapIdx, e]
  | some x => have := h x e; simp [Edge.Mem.cell, backFrom, Array.getElem?_mapIdx, e, this]

/-- STATUS: ForeignOn asks nothing of the code or of the addresses.  Let each call, given by its memory and arguments, have any place z, any state s at the entry, any values u where the processor's are
not defined and one size n of output, such that s holds each reading of the call of which pick holds.  Then some Y meets ForeignOn, by running the model from these states. -/
theorem on_met {pick : Handed → Prop} {env : Env} {p : Program} {entry stack As control} {place : Handed → Abi × (ℕ → W)}
    (z : Edge.Mem → List Edge.Val → Place) (s : Edge.Mem → List Edge.Val → State) (u : Edge.Mem → List Edge.Val → _) (n : Edge.Mem → List Edge.Val → ℕ)
    (h : ∀ x m pr w t a b o, pick x → x.In m pr w t a b o → let l := [pr, w, t, a, b, o]
      (z m l).A ∈ As ∧ place x = ((z m l).A, (z m l).β) ∧ x.n = n m l ∧ Entered env p entry stack (z m l) control x (s m l)) :
    ∃ Y : Edge.Outside, (∀ symbol more, ForeignOn pick env p entry stack As symbol more control place Y) ∧
      ∀ symbol args m v m', Y symbol args m = some (v, m') → ∃ k s' e, Isa.Core.run env k (u m (args.take 6)) (s m (args.take 6)) = some (s', e) ∧ v = .int ((s'.reg (z m (args.take 6)).A.status).toNat % 2 ^ 32) := by
  let Ends (m l) (s' : State) := ∃ k e, Isa.Core.run env k (u m l) (s m l) = some (s', e) ∧ s'.rip = (z m l).back
  refine ⟨fun _ args m => let l := args.take 6
    if q : ∃ s', Ends m l s' then some (.int ((q.choose.reg (z m l).A.status).toNat % 2 ^ 32), backFrom p.data.length (z m l).β m (l.getD 1 .unset) (l.getD 5 .unset) (n m l) q.choose.mem) else none,
    fun symbol more x m pr w t a b o ho i => ?_, fun _ args m v m' e => ?_⟩
  swap
  · dsimp only at e; split at e <;> [skip; cases e]
    rename_i q; obtain ⟨k, ev, r, -⟩ := q.choose_spec
    exact ⟨k, _, ev, r, (Prod.mk.inj (Option.some.inj e)).1.symm⟩
  obtain ⟨hA, hp, hn, en⟩ := h x m pr w t a b o ho i
  have tk : ([pr, w, t, a, b, o] ++ more).take 6 = [pr, w, t, a, b, o] := by simp
  have g1 : [pr, w, t, a, b, o].getD 1 .unset = w := rfl
  have g5 : [pr, w, t, a, b, o].getD 5 .unset = o := rfl
  simp only [tk, hp]
  generalize [pr, w, t, a, b, o] = l at *
  refine ⟨hA, _, _, s m l, u m l, en, fun k s' e hr ret _ _ => ?_⟩
  have ex : ∃ s', Ends m l s' := ⟨s', k, e, hr, ret.rip.trans en.kept.1⟩
  obtain ⟨k', e', h1, h2⟩ := ex.choose_spec
  have same : ex.choose = s' := by
    rcases Nat.le_total k k' with le | le <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    · exact stuck hr h1 (by rw [ret.rip, en.kept.1, en.stop])
    · exact (stuck h1 hr (by rw [h2, en.stop])).symm
  obtain ⟨mem, hmem⟩ := lies s'.mem (z m l).β (p.data.length + 2) (8 * memoryWords)
  obtain ⟨out, hout⟩ := lies s'.mem (z m l).β (p.data.length + 6) x.n
  refine ⟨backFrom p.data.length (z m l).β m w o x.n s'.mem, mem, out, by simp only [dif_pos ex, same, g1, g5, hn], by simp [backFrom], fun k _ => ⟨backFrom_shape .., fun j out => ?_⟩, ?_, ?_, hmem, hout⟩
  · by_cases c : ∀ y, m[k]? = some y → y.cells.size ≤ j
    · exact backFrom_none c
    push Not at c
    obtain ⟨y, hy, lt⟩ := c
    rw [backFrom_cell y hy lt, if_neg fun q => out (.inl q), if_neg fun q => out (.inr q)]
  · rcases i.words.2.1 with q | ⟨q, rfl, ok, -⟩
    · exact .inl q
    obtain ⟨y, hy, le⟩ := ok_block ok
    exact .inr ⟨q, rfl, ok_shape (backFrom_shape ..) ok, fun j hj => by
      rw [backFrom_cell y hy (by omega), if_pos ⟨q, rfl, rfl, by omega, by omega⟩]; simp only [off]; rw [Nat.add_sub_cancel_left, hmem j hj]⟩
  · rcases i.bytes.2.2 with q | ⟨q, rfl, ok, -⟩
    · exact .inl q
    obtain ⟨y, hy, le⟩ := ok_block ok
    refine .inr ⟨q, rfl, ok_shape (backFrom_shape ..) ok, fun j hj => ?_⟩
    rw [backFrom_cell y hy (by omega), if_neg, if_pos ⟨q, rfl, rfl, by omega, by omega⟩, show q.off + j - off (.ptr q) = j by simp [off], hout j hj]
    rintro ⟨q', rfl, c1, c2, c3⟩
    rcases i.memory (.ptr q, x.n) (by simp) with v | v | ⟨_, _, e1, e2, v⟩
    · simp [memoryWords] at v
    · dsimp only at v; omega
    · cases e1; cases e2
      simp only [Edge.Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at v; omega

/-- The addresses β with input j laid on the output. -/
def onOut (d j : ℕ) (β : ℕ → W) (k : ℕ) : W := if k = d + 4 + j then β (d + 6) else β k
def moved (s : State) (r : Loc) (v : W) : State := { s with reg := fun l => if l = r then v else s.reg l }
def Handed.input (x : Handed) (j : ℕ) : ℕ × List W := if j = 0 then (x.n0, x.in0) else (x.n1, x.in1)
/-- Input j is the beginning of the output. -/
def Handed.Shares (x : Handed) (j : ℕ) : Prop := (x.input j).1 ≤ x.n ∧ ∀ o < (x.input j).1, byteOf (x.input j).2 o = byteOf x.out o
def lone (A : Abi) : Bool := A.args.Nodup && (A.args.all fun l => !(A.sp :: A.fixed.map (·.1) ++ A.link.toList ++ A.control.toList ++ A.saved).contains l) && A.args.length == 6

theorem Entered.alias {env p entry stack control x s} {z : Place} {j} (hj : j < 2) (k : Entered env p entry stack z control x s) (sh : x.Shares j) (lo : lone z.A) :
    Entered env p entry stack { z with β := onOut p.data.length j z.β } control x (moved s (z.A.args.getD (3 + j) z.A.sp) (z.β (p.data.length + 6))) := by
  simp only [lone, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at lo
  obtain ⟨⟨nd, dj⟩, len⟩ := lo
  have lt : 3 + j < z.A.args.length := by omega
  rw [List.getD_eq_getElem _ _ lt]
  have other (l) (hl : l ∈ z.A.sp :: z.A.fixed.map (·.1) ++ z.A.link.toList ++ z.A.control.toList ++ z.A.saved) : (moved s z.A.args[3 + j] (z.β (p.data.length + 6))).reg l = s.reg l :=
    if_neg fun (e : l = z.A.args[3 + j]) => dj _ (List.getElem_mem lt) (by rw [← e]; exact hl)
  have same (b) (hb : b ≠ p.data.length + 4 + j) : onOut p.data.length j z.β b = z.β b := if_neg hb
  have li (b n l) (hb : b ≠ p.data.length + 4 + j) (q : Lies s.mem z.β b n l) : Lies s.mem (onOut p.data.length j z.β) b n l := fun o ho => by rw [← q o ho, addr, addr, same b hb]
  have la : Lies s.mem (onOut p.data.length j z.β) (p.data.length + 4 + j) (x.input j).1 (x.input j).2 := fun o ho => by
    rw [sh.2 o ho, ← k.bytes.2.2 o (by have := sh.1; omega), addr, addr, onOut, if_pos rfl]
  have L1 := k.layout _ (.head _)
  have L2 := k.layout _ (.tail _ (.head _))
  have sp := other z.A.sp (by simp)
  refine ⟨fun l hl => ?_, k.rip, k.stop, fun i d e o ho => ?_, ?_, fun e he => ?_, fun e he => (other _ ?_).trans (k.fixed e he), ⟨?_, ?_, fun l hl => (other _ ?_).trans (k.kept.2.2 l hl)⟩,
    ⟨li _ _ _ (by omega) k.words.1, li _ _ _ (by omega) k.words.2.1, li _ _ _ (by omega) k.words.2.2⟩, ?_, ?_, li _ _ _ (by omega) k.bytes.2.2⟩
  · have L := k.layout l hl
    have kind (r) (hr : r ∈ Contract.all ⟨entry, apartFrom l ((x.call entry stack).regions z.A p.data.length), (x.call entry stack).aligns z.A p.data.length, [], [], .any, []⟩ p) :
        (r.base ≠ p.data.length + 4 + j ∨ r.w = false ∧ r.lo = 0 ∧ 0 < r.hi ∧ r.hi ≤ x.n ∧ p.data.length + 6 ∈ l) ∧
        (r.w = true → r.base ≠ p.data.length + 4 + j ∧ (p.data.length + 6 ∈ l → r.base ≠ p.data.length + 6 ∧
          r ∈ Contract.all ⟨entry, apartFrom [p.data.length + 4, p.data.length + 5] ((x.call entry stack).regions z.A p.data.length), (x.call entry stack).aligns z.A p.data.length, [], [], .any, []⟩ p)) := by
      rcases List.mem_append.1 hr with hd | h2
      · obtain ⟨i, d, e, rfl⟩ := Sym.dataRegions_mem hd
        have := (List.getElem?_eq_some_iff.1 e).1
        exact ⟨.inl (by dsimp only; omega), fun _ => ⟨by dsimp only; omega, fun _ => ⟨by dsimp only; omega, List.mem_append_left _ hd⟩⟩⟩
      · have s1 := sh.1
        clear hr L
        simp only [apartFrom, Handed.call, Call.regions, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h2 hl
        obtain ⟨⟨hr, pos⟩, nl⟩ := h2
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> rcases hl with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Handed.input, Contract.all, apartFrom, Handed.call, Call.regions] at s1 pos nl ⊢ <;> omega
    have outIn (pos : 0 < x.n) : (⟨p.data.length + 6, 0, x.n, true⟩ : Region) ∈ Contract.all ⟨entry, apartFrom [p.data.length + 4, p.data.length + 5] ((x.call entry stack).regions z.A p.data.length), (x.call entry stack).aligns z.A p.data.length, [], [], .any, []⟩ p := by
      simp [Contract.all, apartFrom, Handed.call, Call.regions, pos]
    refine ⟨fun i d e => ?_, fun r hr => ?_, fun a ha => ?_, fun r hr q hq w ne => ?_⟩
    · have := (List.getElem?_eq_some_iff.1 e).1
      dsimp only; rw [same _ (by omega)]; exact L.data i d e
    · dsimp only
      rcases (kind r hr).1 with c | ⟨-, -, c1, c2, -⟩
      · rw [same _ c]; exact L.nowrap r hr
      · have := L.nowrap r hr; have := L2.nowrap _ (outIn (by omega)); dsimp only at this
        unfold onOut; split <;> omega
    · simp only [Call.aligns, List.mem_cons, List.not_mem_nil, or_false] at ha
      dsimp only; rw [same _ (by rcases ha with rfl | rfl <;> dsimp only <;> omega)]; exact L.align a (by simpa [Call.aligns] using ha)
    · dsimp only
      obtain ⟨a1, a2⟩ := (kind r hr).2 w
      rw [same _ a1]
      by_cases c : q.base = p.data.length + 4 + j
      · obtain ⟨-, c0, c1, c2, c3⟩ := (kind q hq).1.resolve_left (not_not.2 c)
        have := L2.sep r (a2 c3).2 _ (outIn (by omega)) w (a2 c3).1
        dsimp only at this
        rw [onOut, if_pos c]; omega
      · rw [same _ c]; exact L.sep r hr q hq w ne
  · have := (List.getElem?_eq_some_iff.1 e).1
    show s.mem _ = _
    rw [← k.data i d e o ho, addr, addr]; dsimp only; rw [same _ (by omega)]
  · dsimp only; rw [sp, same _ (by omega)]; exact k.sp
  · obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
    dsimp only [moved, onOut] at l2 e2 ⊢
    by_cases c : e.2 = 3 + j
    · rw [if_pos (by simp only [← e2, c]), if_pos (by omega)]
    · rw [if_neg (fun q => c ((List.Nodup.getElem_inj_iff nd).1 (e2.trans q))), if_neg (by omega)]; exact k.args e he
  · have := List.mem_map_of_mem (f := (·.1)) he; simp only [List.mem_append, List.mem_cons, this, or_true, true_or]
  · rw [← k.kept.1]; unfold returnAddress; dsimp only
    split <;> rename_i l
    · exact other _ (by simp [l])
    · rw [sp]; rfl
  · rw [← k.kept.2.1]; exact List.map_congr_left fun l hl => other l (by simp [hl])
  · have : l ∈ z.A.control.toList := Option.mem_toList.2 hl
    simp only [List.mem_append, List.mem_cons, this, or_true, true_or]
  · by_cases c : j = 0
    · subst c; exact la
    · exact li _ _ _ (by omega) k.bytes.1
  · by_cases c : j = 0
    · exact li _ _ _ (by omega) k.bytes.2.1
    · obtain rfl : j = 1 := by omega
      exact la

theorem Has.both {m v k k' l l'} (h : Has m v k l) (h' : Has m v k' l') (o) (ho : o < k) (ho' : o < k') : byteOf l o = byteOf l' o := by
  obtain rfl | ⟨q, rfl, -, c⟩ := h; · omega
  obtain rfl | ⟨q', e, -, c'⟩ := h'; · omega
  cases e
  simpa using (c o ho).symm.trans (c' o ho')

/-- Two readings of one call have the same sizes. -/
def Telling (pick : Handed → Prop) : Prop := ∀ x x' m pr w t a b o, pick x → pick x' → x.In m pr w t a b o → x'.In m pr w t a b o → (x.n0, x.n1, x.n) = (x'.n0, x'.n1, x'.n)

theorem shares_same {x x' : Handed} {m pr w t a b o j} (i : x.In m pr w t a b o) (i' : x'.In m pr w t a b o) (e : (x.n0, x.n1, x.n) = (x'.n0, x'.n1, x'.n)) (h : x.Shares j) : x'.Shares j := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e0, e1, e2⟩ := e
  obtain ⟨h1, h2⟩ := h
  unfold Handed.Shares Handed.input at *
  split at h1 <;> rename_i c <;> simp only [c, if_true, if_false] at h1 h2 ⊢ <;> refine ⟨by omega, fun k hk => ?_⟩
  · rw [← i.bytes.1.both i'.bytes.1 k (by omega) hk, h2 k (by omega), i.bytes.2.2.both i'.bytes.2.2 k (by omega) (by omega)]
  · rw [← i.bytes.2.1.both i'.bytes.2.1 k (by omega) hk, h2 k (by omega), i.bytes.2.2.both i'.bytes.2.2 k (by omega) (by omega)]

/-- STATUS: witness: ForeignOn holds with input j at the address of the output in every call in which the output begins with the bytes of that input. -/
theorem aliased_met {p A stack pick} (h : moderate p A stack) (hc : free A) (lo : lone A) (tl : Telling pick) {j} (hj : j < 2) :
    ∃ env, Loaded env p ∧ ∀ entry control, ∃ place Y, (∀ symbol more, ForeignOn pick env p entry stack [A] symbol more control place Y) ∧
      ∀ x, x.Shares j → (place x).2 (p.data.length + 4 + j) = (place x).2 (p.data.length + 6) := by
  obtain ⟨env, hl, -⟩ := foreign_met h hc
  have hm := h
  simp only [moderate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  refine ⟨envAt p A stack, fun i ins hi => ?_, fun entry control => ?_⟩
  · have : i < p.code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [envAt, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), hi, BitVec.ofNat_add]
  let β := spot p A stack
  let Is (m) (l : List Edge.Val) (x : Handed) := pick x ∧ x.In m (l.getD 0 .unset) (l.getD 1 .unset) (l.getD 2 .unset) (l.getD 3 .unset) (l.getD 4 .unset) (l.getD 5 .unset)
  let al (m l) := ∃ x, Is m l x ∧ x.Shares j
  let z0 : Place := ⟨A, β, home, A.saved.map (start p A entry stack control #[] []).reg⟩
  obtain ⟨Y, hY, -⟩ := on_met (pick := pick) (env := envAt p A stack) (p := p) (entry := entry) (stack := stack) (As := [A]) (control := control)
    (place := fun x => (A, if x.Shares j then onOut p.data.length j β else β))
    (fun m l => if al m l then { z0 with β := onOut p.data.length j β } else z0)
    (fun m l => if al m l then moved (start p A entry stack control m l) (A.args.getD (3 + j) A.sp) (β (p.data.length + 6)) else start p A entry stack control m l)
    (fun _ _ _ _ => 0) (fun m l => if q : ∃ x, Is m l x then q.choose.n else 0) fun x m pr w t a b o ho i => by
      have en := entered (entry := entry) (control := control) h hc i []
      rw [List.append_nil] at en
      have ex : ∃ x, Is m [pr, w, t, a, b, o] x := ⟨x, ho, i⟩
      have hn : x.n = ex.choose.n := (Prod.mk.inj (Prod.mk.inj (tl _ _ _ _ _ _ _ _ _ ho ex.choose_spec.1 i ex.choose_spec.2)).2).2
      by_cases c : x.Shares j
      · have c' : al m [pr, w, t, a, b, o] := ⟨x, ⟨ho, i⟩, c⟩
        simp only [if_pos c, if_pos c', dif_pos ex]
        exact ⟨List.mem_singleton_self _, rfl, hn, en.alias hj c lo⟩
      · have c' : ¬ al m [pr, w, t, a, b, o] := fun ⟨x', ⟨p', i'⟩, s'⟩ => c (shares_same i' i (tl _ _ _ _ _ _ _ _ _ p' ho i' i) s')
        simp only [if_neg c, if_neg c', dif_pos ex]
        exact ⟨List.mem_singleton_self _, rfl, hn, en⟩
  exact ⟨_, Y, hY, fun x c => by simp only [if_pos c, onOut, if_true]; rw [if_neg (by omega)]⟩

/-- Runs with other sizes differ in a word that both programs have. -/
def tell (rs : List Run) : Bool := rs.all fun r => rs.all fun r' => (r.in0, r.in1, r.out) == (r'.in0, r'.in1, r'.out) || (r.prog.zip r'.prog).any fun e => e.1 % 2 ^ 64 != e.2 % 2 ^ 64

theorem telling {rs : List Run} {fr} (h : tell rs) {pick : Handed → Prop} (hp : ∀ x, pick x → ∃ r ∈ rs, x.Fits r fr) : Telling pick := fun x x' m pr w t a b o q q' i i' => by
  obtain ⟨r, hr, F⟩ := hp x q
  obtain ⟨r', hr', F'⟩ := hp x' q'
  have := List.all_eq_true.1 (List.all_eq_true.1 h r hr) r' hr'
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne] at this
  rcases this with e | ⟨e, he, ne⟩
  · rw [F.sizes.2.1, F.sizes.2.2.1, F.sizes.2.2.2.1, F'.sizes.2.1, F'.sizes.2.2.1, F'.sizes.2.2.2.1, e]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rw [← F.prog, ← F'.prog] at hk
    simp only [List.length_zip, Nat.lt_min] at hk
    have := words_of_bytes (n := k + 1) (fun o ho => i.words.1.both i'.words.1 o (by omega) (by omega)) k (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk.1, List.getElem?_eq_getElem hk.2, Option.map_some, Option.getD_some] at this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    exact absurd (by simpa only [List.getElem_zip, ← F.prog, ← F'.prog] using this) ne

theorem asked_tells {D : Dump} {fr} (h : tell (wipeRun D :: (reach D).map D.runOf)) : Telling (Asked D fr) :=
  telling h fun _ q => q.elim (⟨_, .head _, ·⟩) fun ⟨_, hi, F⟩ => ⟨_, .tail _ (List.mem_map_of_mem hi), F⟩
theorem built_tells {D : Dump} {fr l} : Telling (Built D fr l) := fun x x' _ _ _ _ _ _ _ q q' _ _ => by
  have z {y : Handed} (q : Built D fr l y) : (y.n0, y.n1, y.n) = (0, 0, 0) := by
    rcases q with F | ⟨_, -, _, -, F⟩ <;> rw [F.sizes.2.1, F.sizes.2.2.1, F.sizes.2.2.2.1] <;> rfl
  rw [z q, z q']

def told (D : Dump) : Bool := tell (wipeRun D :: (reach D).map D.runOf)
theorem told_with {D : Dump} (h : told D) (l) : told { D with constants := l } := by
  have r (i) : Dump.runOf { D with constants := l } i = { D.runOf i with consts := l.zipIdx.map (·.swap) } := by unfold Dump.runOf; split <;> [exact Text.run_with ..; rfl]
  have e (E : Dump) : told E = (let s := ([256], 0, 0, 0) :: (reach E).map fun i => let r := E.runOf i; (r.prog, r.in0, r.in1, r.out)
      s.all fun r => s.all fun r' => r.2 == r'.2 || (r.1.zip r'.1).any fun e => e.1 % 2 ^ 64 != e.2 % 2 ^ 64) := by
    simp only [told, tell, List.all_cons, List.all_map, Function.comp_def]; rfl
  rw [e] at h ⊢
  simpa only [r, reach, Dump.numbers] using h

/-- STATUS: witness on x86-64: the premises of crossed_on hold with the output at the address of an input. -/
theorem aliased_x86 {D fr} (t : told D) {j} (hj : j < 2) : ∃ env, Loaded env X86.machine ∧ ∀ entry control, ∃ place Y,
    (∀ symbol more, ForeignOn (Asked D fr) env X86.machine entry stack86 [sysV] symbol more control place Y) ∧
      ∀ x, x.Shares j → (place x).2 (X86.machine.data.length + 4 + j) = (place x).2 (X86.machine.data.length + 6) :=
  aliased_met (by kernel_decide) (by decide) (by decide) (asked_tells t) hj

/-- STATUS: and on AArch64, for each convention. -/
theorem aliased_a64 {D fr} (t : told D) {j} (hj : j < 2) : ∀ A ∈ abis, ∃ env, Loaded env A64.machine ∧ ∀ entry control, ∃ place Y,
    (∀ symbol more, ForeignOn (Asked D fr) env A64.machine entry stack64 abis symbol more control place Y) ∧
      ∀ x, x.Shares j → (place x).2 (A64.machine.data.length + 4 + j) = (place x).2 (A64.machine.data.length + 6) := fun A hA =>
  (aliased_met (both (Q := fun A => moderate A64.machine A stack64) machine64.2 A hA) (both (Q := fun A => free A) (fun _ _ => rfl) A hA)
    (both (Q := fun A => lone A) (fun _ _ => rfl) A hA) (asked_tells t) hj).imp fun _ h => ⟨h.1, fun e c => let ⟨pl, Y, a, b⟩ := h.2 e c
      ⟨pl, Y, fun s m x μ pr w t a' b' o q i => (a s m x μ pr w t a' b' o q i).imp_left fun z => by rw [List.mem_singleton.1 z]; exact hA, b⟩⟩
end

end NistP.Small.Across
