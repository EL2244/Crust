import NistP.Small.Across.Handed
/-! # A call of the stand-in that has ended has done what `Does` says -/
namespace NistP.Small.Across
variable [Paces]
open NistP.Edge
open Isa (W)
open Isa.Core (byteOf)
set_option maxHeartbeats 400000
attribute [local irreducible] memoryWords touch apart Across.must move pack unpack demands within kept
variable {c : String → List Val → M Val} {n : ℕ} {v : Array Val} {m : Mem} {D : Dump} {f J : ℕ → List W → List W} {control : W} {free : List ℕ} {pr w t a b o : Val}

/-- The function of this name is that of strict. -/
def Outer (c : String → List Val → M Val) (Y : Outside) (g : String) : Prop := ∀ args v m, Gives (c g args) v m fun x v' m' => v' = v ∧ Y g args m = some (x, m')

theorem keep_seq {a b R} {Q : Mem → Prop} (ha : Gives (eval c n a) v m fun _ v' m' => v' = v ∧ Q m') (hb : ∀ m1, Q m1 → Post (eval c n b) v m1 R) : Post (eval c n (.seq a b)) v m R :=
  post_seq ha fun _ _ _ ⟨e, q⟩ => e ▸ hb _ q
theorem Lie.keep {m m' : Mem} {R k s l y} (h : Lie m k s l y) (u : Upd m m' R) (n : ∀ t < l, ¬ R k (s + t)) : Lie m' k s l y := fun t ht => (u.2.2 _ _ (n t ht)).trans (h t ht)

/-- What lies in the first local object, number s, when all is gathered; M is the memory before. -/
structure Gathered (r : Run) (control : W) (M M' : Mem) (s : ℕ) (w t a b o : Ptr) : Prop where
  upd : Upd M M' fun k _ => k = s
  cells : ∀ i x, r.memIn[i]? = some x → ∀ j < 8, M'.cell s (8 * i + j) = M.cell w.blk (w.off + (8 * x + j))
  tables : (∀ i < 8 * r.tables, M'.cell s (8 * r.tableAt + i) = M.cell t.blk (t.off + i)) ∧ (r.tables ≠ 0 → M.ok t (8 * r.tables) 1 = true)
  in0 : (∀ i < r.in0, M'.cell s (8 * r.in0At + i) = M.cell a.blk (a.off + i)) ∧ (r.in0 ≠ 0 → M.ok a r.in0 1 = true)
  in1 : (∀ i < r.in1, M'.cell s (8 * r.in1At + i) = M.cell b.blk (b.off + i)) ∧ (r.in1 ≠ 0 → M.ok b r.in1 1 = true)
  control : Lie M' s (8 * r.nArg) 8 [control]
  memory : (∀ i < 8 * memoryWords, M'.cell s (8 * (r.nArg + 1) + i) = M.cell w.blk (w.off + i)) ∧ M.ok w (8 * memoryWords) 1 = true
  out : (∀ i < r.out, M'.cell s (8 * (r.nArg + 1 + memoryWords) + i) = M.cell o.blk (o.off + i)) ∧ (r.out ≠ 0 → M.ok o r.out 1 = true)

theorem big : 504 ≤ memoryWords := by unfold memoryWords; omega
theorem shift_zero (p : Ptr) : shift p 0 = p := rfl

theorem gives_gathers {r : Run} {s N} {w t a b o : Ptr} (hc : Outer c (strict D f J control) "fastp_control") (h7 : v[7]? = some (.ptr ⟨s, 0, N, 0⟩)) (h1 : v[1]? = some (.ptr w) ∧ w.blk ≠ s)
    (h2 : r.tables ≠ 0 → v[2]? = some (.ptr t) ∧ t.blk ≠ s) (h3 : r.in0 ≠ 0 → v[3]? = some (.ptr a) ∧ a.blk ≠ s) (h4 : r.in1 ≠ 0 → v[4]? = some (.ptr b) ∧ b.blk ≠ s)
    (h5 : r.out ≠ 0 → v[5]? = some (.ptr o) ∧ o.blk ≠ s) : Gives (eval c n (gathers r)) v m fun _ v' m' => v' = v ∧ Gathered r control m m' s w t a b o := by
  have pl {i x} : (∃ e ∈ placed (Text.spans r.memIn) 0, ∃ t < e.2.2, x = e.1 + t ∧ i = e.2.1 + t) ↔ r.memIn[i]? = some x := by rw [mem_placed, expand_spans]; simp
  have := big
  rw [gathers, seqs_append]
  refine keep_seq (gives_moves (d := (·.2.1)) (s := (·.1)) (k := (·.2.2)) _ h7 h1.1 h1.2 fun e he e' he' t ht t' ht' q =>
    Option.some.inj ((pl.1 ⟨e, he, t, ht, rfl, rfl⟩).symm.trans (pl.1 ⟨e', he', t', ht', rfl, q⟩))) fun m1 ⟨u1, w1⟩ => ?_
  have u1 : Upd m m1 fun k i => k = s ∧ i < 8 * r.tableAt := u1.mono fun _ _ ⟨q, e, he, t, ht, j, hj, z⟩ => ⟨q, by
    have := (List.getElem?_eq_some_iff.1 (pl.1 ⟨e, he, t, ht, rfl, rfl⟩)).1; simp only [Run.tableAt] at *; omega⟩
  simp only [seqs_cons]
  refine keep_seq (gives_move' (q := t) h7 fun z => (h2 (by omega)).1) fun m2 ⟨u2, w2, k2⟩ => keep_seq (gives_pack h7 h3) fun m3 ⟨u3, w3, k3⟩ =>
    keep_seq (gives_pack h7 h4) fun m4 ⟨u4, w4, k4⟩ => keep_seq (gives_store (A := (· = control.toNat)) ?c) fun m5 ⟨p, z, q, ez, r5, e5⟩ =>
    keep_seq (gives_move' (q := w) h7 fun _ => h1.1) fun m6 ⟨u6, w6, k6⟩ => keep_seq (gives_pack h7 h5) fun m7 ⟨u7, w7, k7⟩ => Gives.mono reads_unset fun _ _ _ ⟨e1, e2, _⟩ => ⟨e1, e2 ▸ ?g⟩
  case c =>
    simp only [calls, List.foldr]
    rw [eval, eval, pure_bind]; dsimp only; rw [evals, pure_bind]
    exact (hc _ _ _).mono fun _ _ _ ⟨e, h⟩ => by simp only [strict, if_true, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨e, h.2.symm, _, rfl, h.1.symm⟩
  cases ptr_eq h7 q; subst ez
  have l8 : (bytes (le 8 control.toNat)).length = 8 := by simp [bytes, le]
  obtain ⟨u5, w5⟩ := wrote (l := bytes (le 8 control.toNat)) (by rw [l8]; exact r5)
  rw [← e5, l8] at u5 w5
  simp only [shift, Nat.zero_add, Nat.add_zero] at u2 u3 u4 u5 u6 u7 w2 w3 w4 w5 w6 w7
  have e0 : r.in0At = r.tableAt + r.tables := rfl
  have e1 : r.in1At = r.in0At + cellsOf r.in0 := rfl
  have e2 : r.nArg = r.in1At + cellsOf r.in1 := rfl
  have c0 : r.in0 ≤ 8 * cellsOf r.in0 := by unfold cellsOf; omega
  have c1 : r.in1 ≤ 8 * cellsOf r.in1 := by unfold cellsOf; omega
  have far {M M'} {R : ℕ → Prop} (u : Upd M M' fun k i => k = s ∧ R i) : Upd M M' fun k _ => k = s := u.mono fun _ _ q => q.1
  have f1 := far u1; have f2 := f1.trans (far u2); have f3 := f2.trans (far u3); have f4 := f3.trans (far u4); have f5 := f4.trans (far u5); have f6 := f5.trans (far u6)
  have ok {M} (u : Upd m M fun k _ => k = s) {p k} (h : M.ok p k 1 = true) : m.ok p k 1 = true := (shape_ok (u.2.1 _) _ _).1 ▸ h
  refine ⟨f6.trans (far u7), fun i x h j hj => ?_, ⟨fun i hi => ?_, fun z => ok f1 (k2 (by omega)).2⟩, ⟨fun i hi => ?_, fun z => ok f2 (k3 z)⟩, ⟨fun i hi => ?_, fun z => ok f3 (k4 z)⟩, fun i hi => ?_,
    ⟨fun i hi => ?_, ok f5 (k6 (by omega)).2⟩, ⟨fun i hi => ?_, fun z => ok f6 (k7 z)⟩⟩
  · obtain ⟨e, he, t, ht, rfl, rfl⟩ := pl.2 h
    have : e.2.1 + t < r.tableAt := (List.getElem?_eq_some_iff.1 h).1
    have g := w1 e he t ht j hj
    simp only [Nat.zero_add] at g
    rw [u7.2.2 _ _ (by omega), u6.2.2 _ _ (by omega), u5.2.2 _ _ (by omega), u4.2.2 _ _ (by omega), u3.2.2 _ _ (by omega), u2.2.2 _ _ (by omega), g, Nat.add_assoc]
  · rw [u7.2.2 _ _ (by omega), u6.2.2 _ _ (by omega), u5.2.2 _ _ (by omega), u4.2.2 _ _ (by omega), u3.2.2 _ _ (by omega), w2 i hi, f1.2.2 _ _ (h2 (by omega)).2]
  · rw [u7.2.2 _ _ (by omega), u6.2.2 _ _ (by omega), u5.2.2 _ _ (by omega), u4.2.2 _ _ (by omega), w3 i hi, f2.2.2 _ _ (h3 (by omega)).2]
  · rw [u7.2.2 _ _ (by omega), u6.2.2 _ _ (by omega), u5.2.2 _ _ (by omega), w4 i hi, f3.2.2 _ _ (h4 (by omega)).2]
  · have g := byteOf_at [control] 0 i hi
    simp only [Nat.mul_zero, Nat.zero_add] at g
    rw [u7.2.2 _ _ (by omega), u6.2.2 _ _ (by omega), w5 i hi, Sym.getD_le hi, g]; rfl
  · rw [u7.2.2 _ _ (by omega), w6 i hi, f5.2.2 _ _ h1.2]
  · rw [w7 i hi, f6.2.2 _ _ (h5 (by omega)).2]

theorem Within.cell {r v' M} (h : Within r v m v' M) {k} (hk : k < m.size) (i) : M.cell k i = m.cell k i := by simp only [Mem.cell, h.old k hk]
theorem Within.shape {r v' M} (h : Within r v m v' M) {k} (hk : k < m.size) : Sym.shape M k = Sym.shape m k := by simp only [Sym.shape, h.old k hk]

/-- k bytes at u, copied to word s of the words y, are those of that part of y. -/
theorem has_part {r v' M M' u k s l y} (h : Within r v m v' M) (lv : Lives m u k) (L : Lie M' m.size 0 l y) (cp : ∀ i < k, M'.cell m.size (8 * s + i) = M.cell (ptrOf u).blk ((ptrOf u).off + i))
    (ok : k ≠ 0 → M.ok (ptrOf u) k 1 = true) {z} (hz : k ≤ 8 * z) (hl : 8 * (s + z) ≤ l) : Has m u k (part y s z) := by
  by_cases e : k = 0
  · exact .inl e
  refine .inr ⟨_, (lv e).1, (shape_ok (h.shape (lv e).2) _ _).1 ▸ ok e, fun i hi => ?_⟩
  have := L (8 * s + i) (by omega)
  rw [Nat.zero_add] at this
  rw [← h.cell (lv e).2, ← cp i hi, this, byteOf_part (by omega)]

theorem lives_memory (h : Lives m w 1) : Lives m w (8 * memoryWords) := fun _ => h one_ne_zero

/-- The end: the new memory and the output are written, and the local objects end. -/
theorem becomes {r v' M M1 M2 M3 k mem out} {m3 : Mem} (h : Within r v m v' M) (lw : Lives m w 1) (lo : Lives m o k) (ap : Apart w (8 * memoryWords) o k) (u1 : Upd M M1 fun b _ => m.size ≤ b)
    (u2 : Upd M1 M2 fun b i => b = (ptrOf w).blk ∧ (ptrOf w).off ≤ i ∧ i < (ptrOf w).off + 8 * memoryWords) (l2 : Lie M2 (ptrOf w).blk (ptrOf w).off (8 * memoryWords) mem)
    (r2 : M1.room (ptrOf w) (8 * memoryWords) 1 = true) (u3 : Upd M2 M3 fun b i => b = (ptrOf o).blk ∧ (ptrOf o).off ≤ i ∧ i < (ptrOf o).off + k) (l3 : Lie M3 (ptrOf o).blk (ptrOf o).off k out)
    (r3 : k ≠ 0 → M2.room (ptrOf o) k 1 = true) (s3 : m3.size = m.size) (e3 : ∀ b < m.size, m3[b]? = M3[b]?) : Becomes m m3 w o k mem out ∧ Open m w (8 * memoryWords) ∧ Open m o k := by
  have := big
  obtain ⟨ew, bw⟩ := lw one_ne_zero
  have cell {b} (hb : b < m.size) (i) : m3.cell b i = M3.cell b i := by simp only [Mem.cell, e3 b hb]
  have sh {b} (hb : b < m.size) : Sym.shape m3 b = Sym.shape m b := by
    rw [← h.shape hb, ← u1.2.1, ← u2.2.1, ← u3.2.1]; simp only [Sym.shape, e3 b hb]
  have ow : m.room (ptrOf w) (8 * memoryWords) 1 = true := by rw [← (shape_ok (h.shape bw) _ _).2, ← (shape_ok (u1.2.1 _) _ _).2]; exact r2
  have oo (z : k ≠ 0) : m.room (ptrOf o) k 1 = true := by rw [← (shape_ok (h.shape (lo z).2) _ _).2, ← (shape_ok (u1.2.1 _) _ _).2, ← (shape_ok (u2.2.1 _) _ _).2]; exact r3 z
  refine ⟨⟨s3, fun b hb => ⟨sh hb, fun i hi => ?_⟩, .inr ⟨_, ew, (shape_ok (sh bw) _ _).1 ▸ ((Mem.room_iff ..).1 ow).1, fun i hi => ?_⟩, ?_⟩, .inr ⟨_, ew, ow⟩, (em (k = 0)).imp_right fun z => ⟨_, (lo z).1, oo z⟩⟩
  · rw [cell hb, u3.2.2 _ _ fun q => hi (.inr ⟨_, (lo (by omega)).1, q⟩), u2.2.2 _ _ fun q => hi (.inl ⟨_, ew, q⟩), u1.2.2 _ _ (by omega), h.cell hb]
  · rw [cell bw, u3.2.2 _ _ fun q => ?_, l2 i hi]
    rcases ap with z | z | ⟨p, p', e, e', s⟩
    · omega
    · omega
    · rw [e, e'] at q; rw [e] at *
      simp only [ptrOf, Val.place, Option.getD_some, Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at q s; omega
  · exact (em (k = 0)).imp_right fun z => ⟨_, (lo z).1, (shape_ok (sh (lo z).2) _ _).1 ▸ ((Mem.room_iff ..).1 (oo z)).1, fun i hi => (cell (lo z).2 _).trans (l3 i hi)⟩

theorem distinct_nodup : ∀ {l s}, distinct l s = true → l.Nodup ∧ ∀ x ∈ l, s.testBit x = false
  | [], _, _ => ⟨.nil, nofun⟩
  | a :: l, s, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨p, q⟩ := distinct_nodup h.2
    simp only [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow] at q
    exact ⟨List.nodup_cons.2 ⟨fun k => by simpa using (q a k).2, p⟩, List.forall_mem_cons.2 ⟨h.1, fun x hx => (q x hx).1⟩⟩

theorem post_ret {e Q} {A : Val → Prop} (h : Reads (eval c n e) v m A) (k : ∀ x, A x → Q (.error (.ret x)) v m) : Post (eval c n (.ret e)) v m Q := by
  rw [eval]; exact h.bind fun x a => post_throw (k x a)

structure Fine (r : Run) : Prop where
  memIn : ∀ k ∈ r.memIn, k < memoryWords
  memOut : ∀ k ∈ r.memOut, k < memoryWords
  consts : ∀ e ∈ r.consts, e.1 < memoryWords
  nodup : r.memOut.Nodup
  sizes : r.prog.length ≤ 2 ^ 20 ∧ r.tables ≤ 2 ^ 20 ∧ r.in0 ≤ 2 ^ 20 ∧ r.in1 ≤ 2 ^ 20 ∧ r.out ≤ 2 ^ 20
  prog : r.prog ≠ []

theorem fits_memory {r : Run} {mem} (A : Args v pr w t a b o) (d : Demanded r free v m pr w t a b o) (k : ∀ e ∈ r.consts, e.1 < memoryWords) (h : Has m w (8 * memoryWords) mem) :
    (mem.getD 119 0).toNat ∈ Paces.of r ∧ ∀ e ∈ asked r free, (mem.getD e.1 0).toNat = e.2 := by
  have := big
  rcases h with h | ⟨q, rfl, -, h⟩
  · omega
  obtain ⟨y, hy, p⟩ := d.pace
  exact ⟨p.eq A.2.1 h (by omega) ▸ hy, fun e he => (d.consts e he).eq A.2.1 h (k e (List.mem_filter.1 he).1)⟩

theorem post_perform {i} (hi : i ∈ reach D) (F : Fine (D.runOf i)) (lf : ∀ x, (f i x).length = (D.runOf i).results) (lj : ∀ x, (J i x).length = memoryWords)
    (hc : Outer c (strict D f J control) "fastp_control") (hm : Outer c (strict D f J control) s!"fastp_machine{i}") (hl : Outer c (strict D f J control) s!"fastp_left{i}")
    (A : Args v pr w t a b o) (P : Has m pr (8 * (D.runOf i).prog.length) ((D.runOf i).prog.map (.ofNat 64))) :
    Post (eval c n (perform i (D.runOf i) free)) v m fun x _ m' => ∃ z, x = .error (.ret (.int z)) ∧ ∃ x : Handed, x.In m pr w t a b o ∧ x.Fits (D.runOf i) free ∧
      z = ((f i (x.all (D.runOf i) control)).headD 0).toNat ∧
      Becomes m m' w o x.n (after (D.runOf i) free x.mem (f i (x.all (D.runOf i) control)) (J i (x.all (D.runOf i) control))) (f i (x.all (D.runOf i) control)).tail := by
  have hm' {p q M x M'} (h : strict D f J control s!"fastp_machine{i}" [.ptr p, .ptr q] M = some (x, M')) := strict_machine hi h
  have hl' {p q M x M'} (h : strict D f J control s!"fastp_left{i}" [.ptr p, .ptr q] M = some (x, M')) := strict_left hi h
  generalize D.runOf i = r at *
  have := big
  refine reads_seq (reads_demands A) fun _ d => post_within fun v' M W => ?_
  obtain ⟨n7, n8, n9, h7, h8, h9, r8, r9⟩ := W.ptrs
  obtain ⟨lw, lt, la, lb, lo⟩ := d.lives
  have arg {j : ℕ} {u k} (hj : j < 7) (e : v[j]? = some u) (l : Lives m u k) (z : k ≠ 0) : v'[j]? = some (.ptr (ptrOf u)) ∧ (ptrOf u).blk < m.size := ⟨by rw [W.args j hj, e, ← (l z).1], (l z).2⟩
  have a1 := arg (by omega) A.2.1 lw one_ne_zero
  simp only [perform, List.cons_append, List.nil_append, seqs_cons, List.append_assoc]
  refine keep_seq (gives_gathers hc h7 ⟨a1.1, a1.2.ne⟩ (fun z => (arg (by omega) A.2.2.1 lt z).imp_right ne_of_lt) (fun z => (arg (by omega) A.2.2.2.1 la z).imp_right ne_of_lt)
    (fun z => (arg (by omega) A.2.2.2.2.1 lb z).imp_right ne_of_lt) fun z => (arg (by omega) A.2.2.2.2.2 lo z).imp_right ne_of_lt) fun M1 G => ?_
  refine post_seq (Q := fun _ v2 M2 => ∃ x, v2 = v'.setIfInBounds 10 x ∧ 10 < v'.size ∧ strict D f J control s!"fastp_machine{i}" [.ptr ⟨m.size, 0, n7, 0⟩, .ptr ⟨m.size + 1, 0, n8, 0⟩] M1 = some (x, M2))
    (by rw [eval]; exact Gives.bind (gives_call h7 h8 (hm _ _ _)) fun x _ _ ⟨e, h⟩ => e ▸ (gives_assign _ _).bind fun _ _ _ ⟨a, b, d⟩ => post_pure ⟨_, rfl, x, b, a, d ▸ h⟩) fun _ v2 M2 ⟨_, ev, l10, h⟩ => ?_
  obtain ⟨num, e⟩ := hm' h
  cases e
  generalize hy : wordsAt M1 ⟨m.size, 0, n7, 0⟩ r.all = y at *
  have ly : y.length = r.nArg + 1 + memoryWords + cellsOf r.out := by rw [← hy]; simp [wordsAt, Run.all]
  have L : Lie M1 m.size 0 (8 * (r.nArg + 1 + memoryWords + cellsOf r.out)) y := hy ▸ num.lie
  have g {j : ℕ} (hj : j < 10) : v2[j]? = v'[j]? := by rw [ev, Array.getElem?_setIfInBounds_ne (by omega)]
  have g10 : v2[10]? = some (.int ((f i y).headD 0).toNat) := by rw [ev, Array.getElem?_setIfInBounds_self_of_lt l10]
  have lt' : (f i y).tail.length = cellsOf r.out + r.memOut.length := by rw [List.length_tail, lf, Run.results]; omega
  obtain ⟨u2, L2⟩ := lie_cells (m := M1) (p := ⟨m.size + 1, 0, n8, 0⟩) (l := (f i y).tail) (by rw [lt', (shape_ok (G.upd.2.1 _) _ _).2]; exact r8)
  generalize M1.write _ _ = M2 at *
  replace h7 := (g (by omega)).trans h7; replace h8 := (g (by omega)).trans h8; replace h9 := (g (by omega)).trans h9
  have b1 := (g (by omega)).trans a1.1
  refine keep_seq (gives_call h7 h9 ((hl _ _ _).mono fun x _ M3 h => ⟨h.1, (⟨x, h.2⟩ : ∃ x, _ = some (x, M3))⟩)) fun M3 ⟨_, h⟩ => ?_
  obtain ⟨-, e⟩ := hl' h
  cases e
  rw [wordsAt_congr (m := M1) fun _ => u2.2.2 _ _ (by dsimp only; omega), hy] at *
  obtain ⟨u3, L3⟩ := lie_cells (m := M2) (p := ⟨m.size + 2, 0, n9, 0⟩) (l := J i y) (by rw [lj, (shape_ok (u2.2.1 _) _ _).2, (shape_ok (G.upd.2.1 _) _ _).2]; exact r9)
  generalize M2.write _ _ = M3 at *
  have pl {j x} : (∃ e ∈ placed (Text.spans r.memOut) (cellsOf r.out), ∃ t < e.2.2, x = e.1 + t ∧ j = e.2.1 + t) ↔ cellsOf r.out ≤ j ∧ r.memOut[j - cellsOf r.out]? = some x := by rw [mem_placed, expand_spans]
  rw [seqs_append]
  refine keep_seq (gives_moves (α := ℕ × ℕ) (d := (·.1)) (s := (·.1)) (k := (·.2)) (Text.spans (kept r free)) h9 b1 (by dsimp only; omega) fun _ _ _ _ _ _ _ _ q => q) fun M4 ⟨u4, w4⟩ => ?_
  rw [seqs_append]
  refine keep_seq (gives_moves (α := ℕ × ℕ × ℕ) (d := (·.1)) (s := (·.2.1)) (k := (·.2.2)) (placed (Text.spans r.memOut) (cellsOf r.out)) h9 h8 (by dsimp only; omega) fun e he e' he' t ht t' ht' q => ?nd) fun M5 ⟨u5, w5⟩ => ?_
  case nd =>
    obtain ⟨a, b⟩ := pl.1 ⟨e, he, t, ht, rfl, rfl⟩
    obtain ⟨a', b'⟩ := pl.1 ⟨e', he', t', ht', q, rfl⟩
    have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 b).1 F.nodup).1 (b.trans b'.symm)
    omega
  simp only [seqs_cons]
  dsimp only at u2 u3 u4 u5 w4 w5 L2 L3
  have far : Upd M M5 fun k _ => m.size ≤ k := (((G.upd.mono fun _ _ q => by omega).trans (u2.mono fun _ _ q => by omega)).trans (u3.mono fun _ _ q => by omega)).trans (u4.mono fun _ _ q => by omega)
    |>.trans (u5.mono fun _ _ q => by omega)
  refine keep_seq (gives_move' b1 fun _ => h9) fun M6 ⟨u6, w6, k6⟩ => keep_seq (gives_unpack (l := (f i y).tail) (p := ptrOf o)
    (fun z => ⟨(g (by omega)).trans (arg (by omega) A.2.2.2.2.2 lo z).1, by have := (lo z).2; dsimp only; omega⟩) h8 fun j hj => ?res) fun M7 ⟨u7, L7, k7⟩ => ?_
  case res =>
    dsimp only
    rw [u6.2.2 _ _ (by omega), u5.2.2 _ _ (by omega), u4.2.2 _ _ (by omega), u3.2.2 _ _ (by omega), L2 j (by omega)]
  rw [eval]
  refine Post.bind' (post_ret (Q := fun x v3 m3 => x = .error (.ret (.int ((f i y).headD 0).toNat)) ∧ m3 = M7) (reads_get 10) fun x e => ⟨by cases g10.symm.trans e.1; rfl, rfl⟩)
    (fun _ _ _ q => nomatch q.1) fun _ _ _ ⟨e, e'⟩ => ⟨_, e, ?_, fun m3 s3 e3 => ?_⟩
  · rw [e', u7.1, u6.1, far.1]
  subst e'
  have e0 : r.in0At = r.tableAt + r.tables := rfl
  have e1 : r.in1At = r.in0At + cellsOf r.in0 := rfl
  have e2 : r.nArg = r.in1At + cellsOf r.in1 := rfl
  have e4 : r.tableAt = r.memIn.length := rfl
  have c0 (k) : k ≤ 8 * cellsOf k := by unfold cellsOf; omega
  have Hm : Has m w (8 * memoryWords) (part y (r.nArg + 1) memoryWords) := has_part W (lives_memory lw) L G.memory.1 (fun _ => G.memory.2) le_rfl (by omega)
  have Lm (k) (hk : k < 8 * memoryWords) : M.cell (ptrOf w).blk ((ptrOf w).off + k) = .byte ⟨byteOf (part y (r.nArg + 1) memoryWords) k⟩ := by
    have := L (8 * (r.nArg + 1) + k) (by omega)
    rw [Nat.zero_add] at this
    rw [← G.memory.1 k hk, this, byteOf_part hk]
  let x : Handed := ⟨r.prog, part y (r.nArg + 1) memoryWords, part y r.tableAt r.tables, part y r.in0At (cellsOf r.in0), part y r.in1At (cellsOf r.in1), part y (r.nArg + 1 + memoryWords) (cellsOf r.out), r.in0, r.in1, r.out⟩
  have lt2 : x.tables.length = r.tables := part_length (by omega)
  have all : x.all r control = y := by
    have s0 : words x.mem r.memIn = part y 0 r.tableAt := List.ext_getElem (by rw [part_length (by omega)]; simp [words, e4]) fun j h1 h2 => by
      have hj : j < r.memIn.length := by simpa [words] using h1
      have := word_of_bytes (l := x.mem) (l' := y) (i := r.memIn[j]) (i' := j) fun s hs => byte_inj (by
        have := F.memIn _ (List.getElem_mem hj)
        have q := L (8 * j + s) (by omega)
        rw [Nat.zero_add] at q
        rw [← Lm _ (by omega), ← G.cells j _ (List.getElem?_eq_getElem hj) s hs, q])
      simpa [words, part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < y.length by omega)] using this
    have s1 : part y r.nArg 1 = [control] := by
      have := word_of_bytes (l := y) (l' := [control]) (i := r.nArg) (i' := 0) fun s hs => byte_inj (by
        have q := L (8 * r.nArg + s) (by omega)
        rw [Nat.zero_add] at q
        rw [← q, G.control s hs, Nat.mul_zero, Nat.zero_add])
      rw [part, List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero, ← List.getD_eq_getElem _ 0, this]; rfl
    conv_rhs => rw [← List.drop_zero (l := y), cut y 0 r.tableAt, Nat.zero_add, cut y _ r.tables, ← e0, cut y _ (cellsOf r.in0), ← e1, cut y _ (cellsOf r.in1), ← e2, cut y _ 1, cut y _ memoryWords,
      cut y _ (cellsOf r.out), List.drop_of_length_le ly.le, s1]
    simp only [Handed.all, s0, x, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have L6 : Lie M6 (ptrOf w).blk (ptrOf w).off (8 * memoryWords) (after r free x.mem (f i y) (J i y)) := fun k hk => by
    have q := w6 k hk
    simp only [Nat.add_zero, Nat.zero_add] at q
    have hk8 : k / 8 < memoryWords := by omega
    have m8 : k % 8 < 8 := by omega
    rw [q, ← Nat.div_add_mod k 8, byteOf_at _ _ _ m8, after, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk8, Option.map_some, Option.getD_some]
    generalize k / 8 = s at *; generalize k % 8 = j at *
    split
    · rename_i z e
      obtain ⟨lt, e, -⟩ := List.idxOf?_eq_some_iff.1 e
      obtain ⟨p, hp, u, hu, rfl, q⟩ := (pl (j := cellsOf r.out + z) (x := s)).2 ⟨by omega, by rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem lt, e]⟩
      have := w5 p hp u hu j m8
      simp only [Nat.zero_add] at this
      have q2 := L2 (8 * (cellsOf r.out + z) + j) (by omega)
      rw [Nat.zero_add] at q2
      rw [this, ← q, u4.2.2 _ _ (by omega), u3.2.2 _ _ (by omega), q2, byteOf_at _ _ _ m8, Nat.add_assoc, Nat.add_comm 1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_tail]
    · rename_i e
      have no : s ∉ r.memOut := List.idxOf?_eq_none_iff.1 e
      rw [u5.2.2 _ _ fun ⟨_, p, hp, u, hu, j', hj', q⟩ => no (List.mem_of_getElem? (pl.1 ⟨p, hp, u, hu, by omega, rfl⟩).2)]
      split <;> rename_i kp
      · obtain ⟨p, hp, u, hu, rfl⟩ := mem_spans.2 kp
        have := w4 p hp u hu j m8
        simp only [Nat.zero_add] at this
        rw [this, u3.2.2 _ _ (by omega), u2.2.2 _ _ (by omega), G.upd.2.2 _ _ a1.2.ne, Nat.add_assoc, Lm _ (by omega), byteOf_at _ _ _ m8]
      · have q3 := L3 (8 * s + j) (by rw [lj]; omega)
        rw [Nat.zero_add] at q3
        rw [u4.2.2 _ _ fun ⟨_, p, hp, u, hu, j', hj', q⟩ => kp (mem_spans.1 ⟨p, hp, u, hu, by omega⟩), q3, byteOf_at _ _ _ m8]
  obtain ⟨bc, ow, oo⟩ := becomes W lw lo (d.memory (o, r.out) (by simp)) far u6 L6 (k6 (by omega)).1 u7 L7 k7 s3 e3
  obtain ⟨pc, cs⟩ := fits_memory A d F.consts Hm
  refine ⟨x, ⟨⟨part_length (by omega), F.sizes.1, lt2 ▸ F.sizes.2.1, F.sizes.2.2.1, F.sizes.2.2.2.1, F.sizes.2.2.2.2⟩, ⟨P, Hm, ?_⟩,
    ⟨has_part W la L G.in0.1 G.in0.2 (c0 _) (by omega), has_part W lb L G.in1.1 G.in1.2 (c0 _) (by omega), has_part W lo L G.out.1 G.out.2 (c0 _) (by omega)⟩, ⟨ow, oo⟩, lt2 ▸ d.memory, lt2 ▸ d.output⟩,
    ⟨rfl, ⟨lt2, rfl, rfl, rfl, part_length (by omega), part_length (by omega), part_length (by omega)⟩, pc, cs⟩, by rw [all], all ▸ bc⟩
  rw [lt2]; exact has_part W (fun z => lt (by omega)) L G.tables.1 (fun z => G.tables.2 (by omega)) le_rfl (by omega)

theorem post_wipe {i} (hi : i ∈ reach D) (F : Fine (D.runOf i)) (lj : ∀ x, (J i x).length = memoryWords) (hl : Outer c (strict D f J control) s!"fastp_left{i}")
    (A : Args v pr w t a b o) (P : Has m pr (8 * [256].length) ([256].map (.ofNat 64))) :
    Post (eval c n (wipe i (D.runOf i) free)) v m fun x _ m' => ∃ z, x = .error (.ret (.int z)) ∧ ∃ x : Handed, x.In m pr w t a b o ∧
      x.Fits { prog := [256], consts := (D.runOf i).consts, secret := true } free ∧ z = 0 ∧ Becomes m m' w o 0 (wiped x.mem) [] := by
  have hl' {p q M x M'} (h : strict D f J control s!"fastp_left{i}" [.ptr p, .ptr q] M = some (x, M')) := strict_left hi h
  generalize D.runOf i = r at *
  have := big
  refine reads_seq (reads_demands A) fun _ d => post_within fun v' M W => ?_
  obtain ⟨n7, n8, n9, h7, h8, h9, r8, r9⟩ := W.ptrs
  have lw := d.lives.1
  have bw := (lw one_ne_zero).2
  have b1 : v'[1]? = some (.ptr (ptrOf w)) := by rw [W.args 1 (by omega), A.2.1, ← (lw one_ne_zero).1]
  simp only [seqs_cons]
  refine keep_seq (gives_fill _ _) fun M0 ⟨p, e, r0, e0⟩ => keep_seq (gives_move' h7 fun _ => b1) fun M1 ⟨u1, w1, k1⟩ =>
    keep_seq (gives_call h7 h9 ((hl _ _ _).mono fun x _ M2 h => ⟨h.1, (⟨x, h.2⟩ : ∃ x, _ = some (x, M2))⟩)) fun M2 ⟨_, h⟩ => keep_seq (gives_move' h9 fun _ => b1) fun M3 ⟨u3, w3, _⟩ =>
    keep_seq (gives_fill _ _) fun M4 ⟨p', e', r4, e4⟩ => keep_seq (gives_move' b1 fun _ => h9) fun M5 ⟨u5, w5, k5⟩ => ?_
  cases ptr_eq h7 e; cases ptr_eq h9 e'
  obtain ⟨u0, -⟩ := wrote (l := .replicate _ (.byte 0)) (by rw [List.length_replicate]; exact r0)
  obtain ⟨u4, w4⟩ := wrote (l := .replicate _ (.byte 0)) (by rw [List.length_replicate]; exact r4)
  obtain ⟨num, e⟩ := hl' h
  obtain ⟨u2, -⟩ := lie_cells (m := M1) (p := ⟨m.size + 2, 0, n9, 0⟩) (l := J i (wordsAt M1 ⟨m.size, 0, n7, 0⟩ r.all)) (by
    rw [lj, (shape_ok (u1.2.1 _) _ _).2, e0, (shape_ok (u0.2.1 _) _ _).2]; exact r9)
  rw [← (Prod.mk.inj e).2] at u2
  rw [← e0] at u0; rw [← e4, List.length_replicate] at u4 w4
  have L := num.lie
  generalize hy : wordsAt M1 ⟨m.size, 0, n7, 0⟩ r.all = y at *
  have ly : y.length = r.nArg + 1 + memoryWords + cellsOf r.out := by rw [← hy]; simp [wordsAt, Run.all]
  simp only [Nat.zero_add, Nat.add_zero, Run.all] at u0 u1 u2 u3 u4 u5 w1 w3 w4 w5 L
  have far : Upd M M4 fun k _ => m.size ≤ k := (((u0.mono fun _ _ q => by omega).trans (u1.mono fun _ _ q => by omega)).trans (u2.mono fun _ _ q => by omega)).trans (u3.mono fun _ _ q => by omega)
    |>.trans (u4.mono fun _ _ q => by omega)
  have cp (k) (hk : k < 8 * memoryWords) : M1.cell m.size (8 * (r.nArg + 1) + k) = M.cell (ptrOf w).blk ((ptrOf w).off + k) := by rw [w1 k hk, u0.2.2 _ _ (by omega)]
  have Hm : Has m w (8 * memoryWords) (part y (r.nArg + 1) memoryWords) := has_part W (lives_memory lw) L cp (fun _ => (shape_ok (u0.2.1 _) _ _).1 ▸ (k1 (by omega)).2) le_rfl (by omega)
  have L5 : Lie M5 (ptrOf w).blk (ptrOf w).off (8 * memoryWords) (wiped (part y (r.nArg + 1) memoryWords)) := fun k hk => by
    have hk8 : k / 8 < memoryWords := by omega
    have q := byteOf_at (wiped (part y (r.nArg + 1) memoryWords)) (k / 8) (k % 8) (by omega)
    have q' := byteOf_at (part y (r.nArg + 1) memoryWords) (k / 8) (k % 8) (by omega)
    rw [Nat.div_add_mod] at q q'
    rw [w5 k hk, q, wiped, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk8, Option.map_some, Option.getD_some]
    split
    · rw [w4 k (by omega), List.getD_eq_getElem _ _ (by simp; omega)]; simp
    · have := L (8 * (r.nArg + 1) + k) (by omega)
      rw [Nat.zero_add] at this
      rw [u4.2.2 _ _ (by omega), w3 k hk, u2.2.2 _ _ (by omega), u1.2.2 _ _ (by omega), u0.2.2 _ _ (by omega), ← cp k hk, this, ← q', byteOf_part hk]
  rw [eval]
  refine Post.bind' (post_ret (Q := fun x v3 m3 => x = .error (.ret (.int 0)) ∧ m3 = M5) (reads_num 0) fun x e => ⟨e ▸ rfl, rfl⟩)
    (fun _ _ _ q => nomatch q.1) fun _ _ _ ⟨e, e'⟩ => ⟨_, e, by rw [e', u5.1, far.1], fun m3 s3 e3 => ?_⟩
  subst e'
  obtain ⟨bc, ow, oo⟩ := becomes (out := []) W lw (fun z => absurd rfl z) (.inr (.inl rfl)) far u5 L5 (k5 (by omega)).1 .refl nofun (fun z => absurd rfl z) s3 e3
  obtain ⟨pc, cs⟩ := fits_memory A d F.consts Hm
  exact ⟨⟨[256], part y (r.nArg + 1) memoryWords, [], [], [], [], 0, 0, 0⟩, ⟨⟨part_length (by omega), show 1 ≤ 2 ^ 20 by decide, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, ⟨P, Hm, .inl rfl⟩, ⟨.inl rfl, .inl rfl, .inl rfl⟩,
    ⟨ow, oo⟩, d.memory, d.output⟩, ⟨rfl, ⟨rfl, rfl, rfl, rfl, show 0 = cellsOf 0 by decide, show 0 = cellsOf 0 by decide, show 0 = cellsOf 0 by decide⟩, pc, cs⟩, rfl, bc⟩

theorem fine_elim {runs} (h : fine runs = true) : runs ≠ [] ∧ ∀ e ∈ runs, Fine e.2 := by
  simp only [fine, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, List.forall_mem_cons] at h
  exact ⟨h.1, fun e he => let ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, s⟩, p⟩ := h.2 e he; ⟨a, b, c, (distinct_nodup d).1, ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩, p⟩⟩

theorem outer {P : Program} {Y g} (h : P.funcs.lookup g = none) : Outer (run P Y n) Y g := fun args v m s r v' m' s' e => by
  cases n with
  | zero => cases e
  | succ n =>
    rw [run_none h, Option.map_eq_some_iff] at e
    obtain ⟨x, a, e⟩ := e
    cases e; exact ⟨_, rfl, rfl, a⟩

/-- STATUS: a call of the stand-in that has ended has done one of the runs, on objects that hold what the machine asks for. -/
theorem stand_does {P : Program} {symbol runs args x m'} {rest : Option ℕ} (fi : fine runs = true) (un : unnamed P symbol runs = true) (of : ∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1)
    (lf : ∀ i ∈ reach D, ∀ x, (f i x).length = (D.runOf i).results) (lj : ∀ i x, (J i x).length = memoryWords)
    (h : Edge.Ran (P.with symbol (stand runs free rest)) (strict D f J control) symbol args m x m') :
    ∃ pr w t a b o, args = [pr, w, t, a, b, o] ++ rest.toList.map .int ∧ Does runs free f J control pr w t a b o m x m' := by
  obtain ⟨ne, F⟩ := fine_elim fi
  simp only [unnamed, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, List.forall_mem_cons, List.forall_mem_flatMap] at un
  obtain ⟨⟨u0, u1, u2⟩, u3, u4⟩ := un
  have out {g n} (a : P.funcs.lookup g = none) (b : g ≠ symbol) : Outer (run (P.with symbol (stand runs free rest)) (strict D f J control) n) (strict D f J control) g :=
    outer (by simp [Program.with, List.lookup_append, a, List.lookup, beq_false_of_ne b])
  obtain ⟨seen, h⟩ := h
  obtain ⟨k, h⟩ := runs_iff.1 h
  obtain _ | k := k
  · cases h
  rw [run_some (F := stand runs free rest) (by simp [Program.with, List.lookup_append, u0])] at h
  split at h <;> [skip; cases h]
  rename_i len
  obtain ⟨⟨r1, v1, m1, s1⟩, e, e'⟩ := Option.map_eq_some_iff.1 h
  generalize hv : args.toArray ++ Array.replicate _ Val.unset = v at e
  obtain ⟨pr, w, t, a, b, o, more, rfl⟩ : ∃ pr w t a b o more, args = pr :: w :: t :: a :: b :: o :: more := by
    have : 6 ≤ args.length := by have := len.1; simp only [stand] at this; split at this <;> omega
    match args, this with | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  have A : Args v pr w t a b o := by subst hv; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Array.getElem?_append_left (by simp)] <;> rfl
  let Q (z : ℕ) (m' : Mem) := Does runs free f J control pr w t a b o m (.int z) m' ∧ m'.size = m.size
  have choose : ∀ l : List (ℕ × Run), (∀ e ∈ l, e ∈ runs) → Post (eval (run (P.with symbol (stand runs free rest)) (strict D f J control) k) k
      (seqs (l.map (fun x => ifProgram x.2.prog (perform x.1 x.2 free)) ++ [.stop]))) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m' := by
    intro l; induction l with
    | nil => exact fun _ => by simp only [List.map_nil, List.nil_append, seqs_cons]; rw [eval]; exact Post.bind' (Q := fun _ _ _ => False) reads_stop nofun nofun
    | cons y l ih =>
      intro hl
      obtain ⟨i, r⟩ := y
      have hy := hl _ (.head _)
      obtain ⟨hi, e⟩ := of _ hy
      dsimp only at hi e; subst e
      simp only [List.map_cons, List.cons_append, seqs_cons]; rw [eval]
      refine Post.bind' (post_ifProgram (Q := Q) fun g => (post_perform hi (F _ hy) (lf i hi) (lj i) (out u1 u3) (out (u2 _ hy).1 (u4 _ hy).1) (out (u2 _ hy).2.1 (u4 _ hy).2.1) A
        (has_program (F _ hy).prog A.1 g)).mono fun _ _ _ ⟨z, e, x, p, q, s, u⟩ => ⟨z, e, ⟨x, p, .inr ⟨_, hy, q, s ▸ rfl, u⟩⟩, u.1⟩) (fun _ _ _ q => ?_) fun _ _ _ q => ?_
      · rcases q with ⟨_, -, rfl, rfl⟩ | ⟨_, q, -⟩ <;> [exact ih fun e he => hl e (.tail _ he); cases q]
      · rcases q with ⟨_, q, -⟩ | q <;> [cases q; exact q]
  have main : Post (eval (run (P.with symbol (stand runs free rest)) (strict D f J control) k) k (seqs (ifProgram [256] (wipe (runs.headD default).1 (runs.headD default).2 free) ::
      runs.map (fun x => ifProgram x.2.prog (perform x.1 x.2 free)) ++ [.stop]))) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m' := by
    have hy : runs.headD default ∈ runs := by cases runs <;> [exact absurd rfl ne; exact .head _]
    obtain ⟨hi, e⟩ := of _ hy
    simp only [List.cons_append, seqs_cons]; rw [eval, e]
    refine Post.bind' (post_ifProgram (Q := Q) fun g => (post_wipe hi (e ▸ F _ hy) (lj _) (out (u2 _ hy).2.1 (u4 _ hy).2.1) A (has_program (by simp) A.1 g)).mono
      fun _ _ _ ⟨z, e1, x, p, q, s, u⟩ => ⟨z, e1, ⟨x, p, .inl ⟨e ▸ q, s ▸ rfl, u⟩⟩, u.1⟩) (fun _ _ _ q => ?_) fun _ _ _ q => ?_
    · rcases q with ⟨_, -, rfl, rfl⟩ | ⟨_, q, -⟩ <;> [exact choose _ fun _ h => h; cases q]
    · rcases q with ⟨_, q, -⟩ | q <;> [cases q; exact q]
  have whole : Post (eval (run (P.with symbol (stand runs free rest)) (strict D f J control) k) k (stand runs free rest).body) v m
      fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m' ∧ more = rest.toList.map .int := by
    cases rest with
    | none => exact main.mono fun _ _ _ ⟨z, a, b⟩ => ⟨z, a, b, by simpa [stand] using len.1⟩
    | some y =>
      obtain ⟨u, rfl⟩ : ∃ u, more = [u] := List.length_eq_one_iff.1 (by simpa [stand] using len.1)
      have g6 : v[6]? = some u := by subst hv; rw [Array.getElem?_append_left (by simp)]; rfl
      refine reads_seq (Q := fun _ => u = .int y) ?_ fun _ e => main.mono fun _ _ _ ⟨z, a, b⟩ => ⟨z, a, b, e ▸ rfl⟩
      unfold Across.must
      refine post_ite (reads_bin (reads_get 6) (reads_num y)) (fun _ ⟨p, _, s, a, b, e, r⟩ tr => reads_unset.mono fun _ _ => ?_) fun _ _ _ => reads_stop
      cases b; cases e; subst r; cases g6.symm.trans a.1
      by_cases q : p = y <;> [rw [q]; simp [Val.truth, q] at tr]
  simp only [body, tryCatch_run, bind_run] at e
  rcases ey : eval _ k (stand runs free rest).body ⟨v, m, _⟩ with _ | ⟨r2, v2, m2, s2⟩ <;> rw [ey] at e
  · cases e
  obtain ⟨z, rfl, ⟨q, sz⟩, rfl⟩ := whole _ _ _ _ _ ey
  cases e; cases e'
  exact ⟨pr, w, t, a, b, o, rfl, by rw [Mem.shrink_of_le _ _ sz.le]; exact q⟩

end NistP.Small.Across
