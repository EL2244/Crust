import NistP.Small.Across.PiecesBack
import NistP.Small.Across.Machine
import NistP.Small.Init.Behind
/-! # The calls of a writer on the machine of the model -/
namespace NistP.Small.Across
variable [Routines] [Paces]
open Isa Isa.Core Isa.X86 Isa.Sym Aeneas Aeneas.Join Prep

/-- A program of a writer takes and gives the cells st. -/
def onCells (D : Dump) (st l : List ℕ) : Run := { plain D l with memIn := st, memOut := st }
def Paced (free : List ℕ) (pace v : ℕ) : Prop := v ∈ Paces.piece ∧ (119 ∉ free → v = pace ∨ v = pace + 4)

variable {env : Env} {p : Program} {As : List Abi} {entry stack : ℕ} {call : Run → Call} {C : Curve} {D : Dump} {R : C.S} {X : Format C.p} {free st : List ℕ} {pace : ℕ}

/-- What is proved of the writers of a machine. -/
structure Writers (env : Env) (p : Program) (As : List Abi) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (free st : List ℕ) (pace : ℕ) : Prop where
  once : st.Nodup
  stepped : ∀ i ∈ [0, 1, 3], ∃ move, Prep.placed D st move i ∧ Stepped (fun l f => ∀ A ∈ As, ∀ v, Paced free pace v → Performs env p A (call (onCells (D.paced v) st l)) 0 f) C R X D st move i
  told : ∀ i ∈ [0, 1, 3], ∀ x ∈ D.pieces i, ∀ A ∈ As, ∀ v ∈ Paces.piece, Told env p A (call (onCells (D.paced v) st x.1))

variable {symbol more control place} {Y : Edge.Outside} {x : Handed} {m pr w t a b o}

theorem piece_done (M : Assembly env p As entry stack call C D R X free) (h : Foreign env p entry stack As symbol more control place Y) (hi : x.In m pr w t a b o) {l} (lt : ∀ c ∈ st, c < memoryWords)
    (F : x.Fits (plain D l) free) (tl : Told env p (h.full x).A (call (onCells (D.paced (x.mem.getD 119 0).toNat) st l))) {G} (hG : Performs env p (h.full x).A (call (onCells (D.paced (x.mem.getD 119 0).toNat) st l)) 0 G) {J : List W → List W} {z} (hz : z = control :: x.mem ++ (h.full x).back :: (h.full x).saved)
    (hJ : ∃ c y, let g := call (onCells (D.paced (x.mem.getD 119 0).toNat) st l)
      Halts env p c y ∧ g.opens (h.full x).A p.data.length c ∧ g.returns (h.full x).A p.data.length c ∧
      ∀ s s', x.For g → Entered env p g.entry g.stack (h.full x) control x s → c.Post env p (h.full x).β (feed st z) (y (feed st z)) s s' → ∀ k < memoryWords, WordIs p s'.mem (h.full x).β k ((J z).getD k 0)) :
    ∃ m', Y symbol ([pr, w, t, a, b, o] ++ more) m = some (.int (((merged st G J z).getD 0 0).toNat % 2 ^ 32), m') ∧ Becomes m m' w o 0 (later (plain D l) free x.mem (merged st G J z)) [] := by
  have For : x.For (call (onCells (D.paced (x.mem.getD 119 0).toNat) st l)) := fits_for M (r := onCells D st l) rfl F.prog F.sizes F.consts hi.sizes.1
  have so := M.sound
  simp only [sound, Bool.and_eq_true, decide_eq_true_eq] at so
  have len := so.1.1.2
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
  have ge : g.entry = entry ∧ g.stack = stack ∧ g.out = 0 ∧ g.memOut = st ∧ g.secret = false ∧ g.keeps = mo ++ [] ∧
      g.consts = ((D.paced v).constants.zipIdx.map (·.swap)).filter (!un.contains ·.1) := by subst hg; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := ge
  obtain ⟨s, k, e⟩ := h.call hi g1 g2 For tl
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
theorem foreign_writes (M : Assembly env p As entry stack call C D R X free) (h : ∀ u, Foreign env p entry stack As symbol [u] control place Y) {E : Dump} {i} (ec : E.constants = D.constants)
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
    obtain ⟨m2, q, B'⟩ := wipe_done M (h u) hz ⟨F.prog, F.sizes, F.pace, F.consts⟩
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
  have hA : ((h .unset).full z).A ∈ As := (h u).full_A hz
  simp only [r0, bh] at B ⊢
  obtain ⟨m2, q, B'⟩ := piece_done M (h u) hz lt F (tl k hk _ hA _ (Paces.pieces .. ▸ F.pace)) (hg k hk _ hA _ ⟨Paces.pieces .. ▸ F.pace, fun n => by rw [pc n, paceAt]; split <;> simp⟩) (J := J k) rfl
    ⟨_, _, (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).1, (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).2.1, (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).2.2.1, fun s s' a b d j hj => by
      simp only [J]; rw [getD_range hj, rd]; exact (hT k hk _ hA _ (Paces.pieces .. ▸ F.pace)).2.2.2 _ _ _ _ _ rfl a b d j hj⟩
  exact B.unique B' ▸ q

end NistP.Small.Across
