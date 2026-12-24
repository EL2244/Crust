import NistP.Small.Across.Backward
import NistP.Small.Across.QuietStand
/-! # A call of the quiet stand-in, read backwards -/
namespace NistP.Small.Across
variable [Paces]
open NistP.Edge
open Isa (W)
open Isa.Core (byteOf)
set_option maxHeartbeats 400000
attribute [local irreducible] memoryWords touch apart Across.must move pack unpack demands within kept
variable {c : String → List Val → M Val} {n : ℕ} {v : Array Val} {m : Mem} {D : Dump} {f J : ℕ → List W → List W} {control : W} {free : List ℕ} {pr w t a b o : Val}

/-- Word j of those that a program on secrets is handed is hidden. -/
def hidden (r : Run) (j : ℕ) : Prop := j < r.nArg ∨ r.nArg + 1 + memoryWords ≤ j ∨ ∃ k ∈ r.memIn, j = r.nArg + 1 + k
open Classical in
noncomputable def mask (i : ℕ) (r : Run) (y : List W) : List W := if r.secret && i < 100 then y.mapIdx fun j x => if hidden r j then 0 else x else y
theorem mask_length (i r y) : (mask i r y).length = y.length := by unfold mask; split <;> simp

theorem words_lie {p : Ptr} {k l} (h : Numbers m p k) (e : l.length = k) (L : Lie m p.blk p.off (8 * k) l) : wordsAt m p k = l :=
  List.ext_getElem (by simp [wordsAt, e]) fun j h1 h2 => by
    have := word_of_bytes (l := wordsAt m p k) (l' := l) (i := j) (i' := j) fun s hs => byte_inj ((h.lie _ (by omega)).symm.trans (L _ (by omega)))
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem gives_zeros {s N} (h7 : v[7]? = some (.ptr ⟨s, 0, N, 0⟩)) : ∀ (l : List (ℕ × ℕ)) (m : Mem), Gives (eval c n (seqs (l.map fun e => zeros e.1 e.2))) v m fun _ v' m' => v' = v ∧
    Upd m m' (fun k i => k = s ∧ ∃ e ∈ l, 8 * e.1 ≤ i ∧ i < 8 * (e.1 + e.2)) ∧ ∀ e ∈ l, ∀ i, 8 * e.1 ≤ i → i < 8 * (e.1 + e.2) → m'.cell s i = .byte 0
  | [], m => Gives.mono reads_unset fun _ _ _ ⟨a, b, _⟩ => ⟨a, b ▸ .refl, nofun⟩
  | e :: l, m => by
    rw [List.map_cons, seqs_cons]
    refine keep_seq (Q := fun m1 => Upd m m1 (fun k i => k = s ∧ 8 * e.1 ≤ i ∧ i < 8 * (e.1 + e.2)) ∧ ∀ i, 8 * e.1 ≤ i → i < 8 * (e.1 + e.2) → m1.cell s i = .byte 0) ?_
      fun m1 ⟨u1, z1⟩ => (gives_zeros h7 l m1).mono fun _ _ m2 ⟨ev, u2, z2⟩ => ⟨ev, (u1.mono fun _ _ q => ⟨q.1, e, .head _, q.2⟩).trans (u2.mono fun _ _ ⟨q, e', he, r⟩ => ⟨q, e', .tail _ he, r⟩), ?_⟩
    · rw [zeros, eval]
      refine (reads_at 7 _).bind fun _ ⟨p, h, ep⟩ => ep ▸ (reads_must _).bind fun p' e0 => (reads_num 0).bind fun _ e1 => e1 ▸ (reads_must _).bind fun _ e2 =>
        (reads_num _).bind fun _ e3 => e3 ▸ (reads_must _).bind fun _ e4 => (gives_put _ _ _).bind fun _ _ _ ⟨a, r, b⟩ => ?_
      cases ptr_eq h7 h; cases e0; cases e2; cases e4
      obtain ⟨u, z⟩ := wrote r
      simp only [List.length_replicate, shift, Nat.zero_add] at u z b
      refine post_pure ⟨_, rfl, a, b ▸ u.mono fun _ _ q => by omega, fun i lo hi => ?_⟩
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le lo
      rw [b, z t (by omega), List.getD_eq_getElem _ _ (by simp; omega)]; simp
    · refine List.forall_mem_cons.2 ⟨fun i lo hi => ?_, z2⟩
      by_cases q : ∃ e ∈ l, 8 * e.1 ≤ i ∧ i < 8 * (e.1 + e.2)
      · obtain ⟨e', he, a, b⟩ := q; exact z2 e' he i a b
      · rw [u2.2.2 _ _ fun x => q x.2, z1 i lo hi]

theorem gives_hide {i r s N y} (h7 : v[7]? = some (.ptr ⟨s, 0, N, 0⟩)) (ly : y.length = r.nArg + 1 + memoryWords + cellsOf r.out) (mi : ∀ k ∈ r.memIn, k < memoryWords)
    (L : Lie m s 0 (8 * (r.nArg + 1 + memoryWords + cellsOf r.out)) y) :
    Gives (eval c n (hide i r)) v m fun _ v' m' => v' = v ∧ Upd m m' (fun k _ => k = s) ∧ Lie m' s 0 (8 * (r.nArg + 1 + memoryWords + cellsOf r.out)) (mask i r y) := by
  unfold hide mask
  split
  · have := gives_zeros (c := c) (n := n) h7 ((0, r.nArg) :: (r.nArg + 1 + memoryWords, cellsOf r.out) :: (Text.spans r.memIn).map fun e => (r.nArg + 1 + e.1, e.2)) m
    simp only [List.map_cons, List.map_map] at this
    refine this.mono fun _ _ m' ⟨ev, u, z⟩ => ⟨ev, u.mono fun _ _ q => q.1, fun t ht => ?_⟩
    have m8 : t % 8 < 8 := by omega
    have lt : t / 8 < y.length := by omega
    have key : hidden r (t / 8) ↔ ∃ e ∈ (0, r.nArg) :: (r.nArg + 1 + memoryWords, cellsOf r.out) :: (Text.spans r.memIn).map fun e => (r.nArg + 1 + e.1, e.2), 8 * e.1 ≤ t ∧ t < 8 * (e.1 + e.2) := by
      simp only [hidden, List.exists_mem_cons_iff]
      refine or_congr (by omega) (or_congr (by omega) ⟨fun ⟨k, hk, e⟩ => ?_, fun ⟨_, he, a, b⟩ => ?_⟩)
      · obtain ⟨e', he, u, hu, rfl⟩ := mem_spans.2 hk
        exact ⟨_, List.mem_map_of_mem he, by dsimp only; omega, by dsimp only; omega⟩
      · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        dsimp only at a b
        exact ⟨t / 8 - (r.nArg + 1), mem_spans.1 ⟨e, he', t / 8 - (r.nArg + 1) - e.1, by omega, by omega⟩, by omega⟩
    rw [Nat.zero_add, ← Nat.div_add_mod t 8, byteOf_at _ _ _ m8, List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_mapIdx, Nat.div_add_mod]
    split <;> rename_i hd
    · obtain ⟨e, he, a, b⟩ := key.1 hd
      rw [z e he t a b]; simp
    · have := L t ht
      rw [Nat.zero_add] at this
      rw [u.2.2 _ _ fun x => hd (key.2 x.2), this, ← List.getD_eq_getElem _ 0 lt, ← byteOf_at _ _ _ m8, Nat.div_add_mod]
  · exact Gives.mono reads_unset fun _ _ _ ⟨a, b, _⟩ => ⟨a, b ▸ .refl, b ▸ L⟩

attribute [local irreducible] hide
theorem post_quiet {i} (hi : i ∈ reach D) (F : Fine (D.runOf i)) (lf : ∀ x, (f i x).length = (D.runOf i).results) (lj : ∀ x, (J i x).length = memoryWords)
    (hc : Outer c (strict D f J control) "fastp_control") (hm : Outer c (strict D f J control) s!"fastp_machine{i}") (hl : Outer c (strict D f J control) s!"fastp_left{i}")
    (A : Args v pr w t a b o) (P : Has m pr (8 * (D.runOf i).prog.length) ((D.runOf i).prog.map (.ofNat 64))) :
    Post (eval c n (performQuiet i (D.runOf i) free)) v m fun x _ m' => ∃ z, x = .error (.ret (.int z)) ∧ ∃ x : Handed, x.In m pr w t a b o ∧ x.Fits (D.runOf i) free ∧
      z = ((f i (x.all (D.runOf i) control)).headD 0).toNat ∧
      Becomes m m' w o x.n (after (D.runOf i) free x.mem (f i (x.all (D.runOf i) control)) (J i (mask i (D.runOf i) (x.all (D.runOf i) control)))) (f i (x.all (D.runOf i) control)).tail := by
  have hm' {p q M x M'} (h : strict D f J control s!"fastp_machine{i}" [.ptr p, .ptr q] M = some (x, M')) := strict_machine hi h
  have hl' {p q M x M'} (h : strict D f J control s!"fastp_left{i}" [.ptr p, .ptr q] M = some (x, M')) := strict_left hi h
  generalize D.runOf i = r at *
  have := big
  refine reads_seq (reads_demands A) fun _ d => post_within fun v' M W => ?_
  obtain ⟨n7, n8, n9, h7, h8, h9, r8, r9⟩ := W.ptrs
  obtain ⟨lw, lt, la, lb, lo⟩ := d.lives
  have arg {j : ℕ} {u k} (hj : j < 7) (e : v[j]? = some u) (l : Lives m u k) (z : k ≠ 0) : v'[j]? = some (.ptr (ptrOf u)) ∧ (ptrOf u).blk < m.size := ⟨by rw [W.args j hj, e, ← (l z).1], (l z).2⟩
  have a1 := arg (by omega) A.2.1 lw one_ne_zero
  simp only [performQuiet, List.cons_append, List.nil_append, seqs_cons, List.append_assoc]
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
  refine keep_seq (gives_hide (y := y) h7 ly F.memIn fun k hk => (u2.2.2 _ _ (by dsimp only; omega)).trans (L k hk)) fun M2' ⟨uh, Lh⟩ => ?_
  refine keep_seq (gives_call h7 h9 ((hl _ _ _).mono fun x _ M3 h => ⟨h.1, (⟨x, h.2⟩ : ∃ x, _ = some (x, M3))⟩)) fun M3 ⟨_, h⟩ => ?_
  obtain ⟨num', e⟩ := hl' h
  cases e
  rw [words_lie num' (by rw [mask_length, ly]; rfl) Lh] at *
  obtain ⟨u3', L3⟩ := lie_cells (m := M2') (p := ⟨m.size + 2, 0, n9, 0⟩) (l := J i (mask i r y)) (by rw [lj, (shape_ok (uh.2.1 _) _ _).2, (shape_ok (u2.2.1 _) _ _).2, (shape_ok (G.upd.2.1 _) _ _).2]; exact r9)
  generalize M2'.write _ _ = M3 at *
  have u3 : Upd M2 M3 fun k _ => k = m.size ∨ k = m.size + 2 := (uh.mono fun _ _ q => .inl q).trans (u3'.mono fun _ _ q => .inr q)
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
  dsimp only at u2 u4 u5 w4 w5 L2 L3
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
  have L6 : Lie M6 (ptrOf w).blk (ptrOf w).off (8 * memoryWords) (after r free x.mem (f i y) (J i (mask i r y))) := fun k hk => by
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

/-- STATUS: the same for the quiet stand-in, where what a program on secrets leaves is told from the masked words. -/
theorem quiet_does {P : Program} {symbol runs args x m'} {rest : Option ℕ} (fi : fine runs = true) (un : unnamed P symbol runs = true) (of : ∀ e ∈ runs, e.1 ∈ reach D ∧ e.2 = D.runOf e.1)
    (lf : ∀ i ∈ reach D, ∀ x, (f i x).length = (D.runOf i).results) (lj : ∀ i x, (J i x).length = memoryWords)
    (h : Edge.Ran (P.with symbol (quiet runs free rest)) (strict D f J control) symbol args m x m') :
    ∃ pr w t a b o, args = [pr, w, t, a, b, o] ++ rest.toList.map .int ∧ Does runs free f (fun i y => J i (mask i (D.runOf i) y)) control pr w t a b o m x m' := by
  obtain ⟨ne, F⟩ := fine_elim fi
  simp only [unnamed, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, List.forall_mem_cons, List.forall_mem_flatMap] at un
  obtain ⟨⟨u0, u1, u2⟩, u3, u4⟩ := un
  have out {g n} (a : P.funcs.lookup g = none) (b : g ≠ symbol) : Outer (run (P.with symbol (quiet runs free rest)) (strict D f J control) n) (strict D f J control) g :=
    outer (by simp [Program.with, List.lookup_append, a, List.lookup, beq_false_of_ne b])
  obtain ⟨seen, h⟩ := h
  obtain ⟨k, h⟩ := runs_iff.1 h
  obtain _ | k := k
  · cases h
  rw [run_some (F := quiet runs free rest) (by simp [Program.with, List.lookup_append, u0])] at h
  split at h <;> [skip; cases h]
  rename_i len
  obtain ⟨⟨r1, v1, m1, s1⟩, e, e'⟩ := Option.map_eq_some_iff.1 h
  generalize hv : args.toArray ++ Array.replicate _ Val.unset = v at e
  obtain ⟨pr, w, t, a, b, o, more, rfl⟩ : ∃ pr w t a b o more, args = pr :: w :: t :: a :: b :: o :: more := by
    have : 6 ≤ args.length := by have := len.1; simp only [quiet] at this; split at this <;> omega
    match args, this with | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => exact ⟨_, _, _, _, _, _, _, rfl⟩
  have A : Args v pr w t a b o := by subst hv; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Array.getElem?_append_left (by simp)] <;> rfl
  let Q (z : ℕ) (m' : Mem) := Does runs free f (fun i y => J i (mask i (D.runOf i) y)) control pr w t a b o m (.int z) m' ∧ m'.size = m.size
  have choose : ∀ l : List (ℕ × Run), (∀ e ∈ l, e ∈ runs) → Post (eval (run (P.with symbol (quiet runs free rest)) (strict D f J control) k) k
      (seqs (l.map (fun x => ifProgram x.2.prog (performQuiet x.1 x.2 free)) ++ [.stop]))) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m' := by
    intro l; induction l with
    | nil => exact fun _ => by simp only [List.map_nil, List.nil_append, seqs_cons]; rw [eval]; exact Post.bind' (Q := fun _ _ _ => False) reads_stop nofun nofun
    | cons y l ih =>
      intro hl
      obtain ⟨i, r⟩ := y
      have hy := hl _ (.head _)
      obtain ⟨hi, e⟩ := of _ hy
      dsimp only at hi e; subst e
      simp only [List.map_cons, List.cons_append, seqs_cons]; rw [eval]
      refine Post.bind' (post_ifProgram (Q := Q) fun g => (post_quiet hi (F _ hy) (lf i hi) (lj i) (out u1 u3) (out (u2 _ hy).1 (u4 _ hy).1) (out (u2 _ hy).2.1 (u4 _ hy).2.1) A
        (has_program (F _ hy).prog A.1 g)).mono fun _ _ _ ⟨z, e, x, p, q, s, u⟩ => ⟨z, e, ⟨x, p, .inr ⟨_, hy, q, s ▸ rfl, u⟩⟩, u.1⟩) (fun _ _ _ q => ?_) fun _ _ _ q => ?_
      · rcases q with ⟨_, -, rfl, rfl⟩ | ⟨_, q, -⟩ <;> [exact ih fun e he => hl e (.tail _ he); cases q]
      · rcases q with ⟨_, q, -⟩ | q <;> [cases q; exact q]
  have main : Post (eval (run (P.with symbol (quiet runs free rest)) (strict D f J control) k) k (seqs (ifProgram [256] (wipe (runs.headD default).1 (runs.headD default).2 free) ::
      runs.map (fun x => ifProgram x.2.prog (performQuiet x.1 x.2 free)) ++ [.stop]))) v m fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m' := by
    have hy : runs.headD default ∈ runs := by cases runs <;> [exact absurd rfl ne; exact .head _]
    obtain ⟨hi, e⟩ := of _ hy
    simp only [List.cons_append, seqs_cons]; rw [eval, e]
    refine Post.bind' (post_ifProgram (Q := Q) fun g => (post_wipe hi (e ▸ F _ hy) (lj _) (out (u2 _ hy).2.1 (u4 _ hy).2.1) A (has_program (by simp) A.1 g)).mono
      fun _ _ _ ⟨z, e1, x, p, q, s, u⟩ => ⟨z, e1, ⟨x, p, .inl ⟨e ▸ q, s ▸ rfl, u⟩⟩, u.1⟩) (fun _ _ _ q => ?_) fun _ _ _ q => ?_
    · rcases q with ⟨_, -, rfl, rfl⟩ | ⟨_, q, -⟩ <;> [exact choose _ fun _ h => h; cases q]
    · rcases q with ⟨_, q, -⟩ | q <;> [cases q; exact q]
  have whole : Post (eval (run (P.with symbol (quiet runs free rest)) (strict D f J control) k) k (quiet runs free rest).body) v m
      fun r _ m' => ∃ z, r = .error (.ret (.int z)) ∧ Q z m' ∧ more = rest.toList.map .int := by
    cases rest with
    | none => exact main.mono fun _ _ _ ⟨z, a, b⟩ => ⟨z, a, b, by simpa [quiet] using len.1⟩
    | some y =>
      obtain ⟨u, rfl⟩ : ∃ u, more = [u] := List.length_eq_one_iff.1 (by simpa [quiet] using len.1)
      have g6 : v[6]? = some u := by subst hv; rw [Array.getElem?_append_left (by simp)]; rfl
      refine reads_seq (Q := fun _ => u = .int y) ?_ fun _ e => main.mono fun _ _ _ ⟨z, a, b⟩ => ⟨z, a, b, e ▸ rfl⟩
      unfold Across.must
      refine post_ite (reads_bin (reads_get 6) (reads_num y)) (fun _ ⟨p, _, s, a, b, e, r⟩ tr => reads_unset.mono fun _ _ => ?_) fun _ _ _ => reads_stop
      cases b; cases e; subst r; cases g6.symm.trans a.1
      by_cases q : p = y <;> [rw [q]; simp [Val.truth, q] at tr]
  simp only [body, tryCatch_run, bind_run] at e
  rcases ey : eval _ k (quiet runs free rest).body ⟨v, m, _⟩ with _ | ⟨r2, v2, m2, s2⟩ <;> rw [ey] at e
  · cases e
  obtain ⟨z, rfl, ⟨q, sz⟩, rfl⟩ := whole _ _ _ _ _ ey
  cases e; cases e'
  exact ⟨pr, w, t, a, b, o, rfl, by rw [Mem.shrink_of_le _ _ sz.le]; exact q⟩

end NistP.Small.Across
