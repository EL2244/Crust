import Refine.Gyre.Proof.LeadNew
/-! # coordinator.rs: books and deliveries -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)

/-- The objections of two books, each once. -/
def unionOf (A B : List Bytes) : List Bytes := A.merge (B.filter fun r => r.take 2 ∉ A.map (·.take 2)) fun x y => ¬ y.take 2 < x.take 2
def Long (l : List Bytes) : Prop := ∀ r ∈ l, 2 ≤ r.length
theorem Rising.long {l : List Bytes} (h : Rising l) : Long l := fun r hr => by rw [h.1 r hr]; omega
theorem Rising.tail {x} {l : List Bytes} (h : Rising (x :: l)) : Rising l ∧ (∀ r ∈ l, keyOf x < keyOf r) ∧ 2 ≤ x.length :=
  ⟨⟨fun r hr => h.1 r (List.mem_cons_of_mem _ hr), h.2.of_cons⟩, fun _ hr => List.rel_of_pairwise_cons h.2 hr, h.long x (List.mem_cons_self ..)⟩
theorem union_left {x} {A B : List Bytes} (hx : 2 ≤ x.length) (hB : Long B) (h : ∀ r ∈ B, keyOf x < keyOf r) :
    unionOf (x :: A) B = x :: unionOf A B := by
  unfold unionOf
  have e : (B.filter fun r => r.take 2 ∉ (x :: A).map (·.take 2)) = B.filter fun r => r.take 2 ∉ A.map (·.take 2) :=
    List.filter_congr fun r hr => by
      have : r.take 2 ≠ x.take 2 := fun c => (h r hr).ne' ((take_two_eq (hB r hr) hx).1 c)
      simp only [List.map_cons, List.mem_cons, this, false_or]
  rw [e]
  cases e2 : B.filter fun r => r.take 2 ∉ A.map (·.take 2) with
  | nil => simp
  | cons y F =>
    have hy : y ∈ B := List.mem_of_mem_filter (e2 ▸ List.mem_cons_self ..)
    exact List.cons_merge_cons_pos _ _ _ (decide_eq_true fun c => (h y hy).not_gt ((take_two_lt (hB y hy) hx).1 c))
theorem union_both {x y} {A B : List Bytes} (hx : 2 ≤ x.length) (hy : 2 ≤ y.length) (h : keyOf x = keyOf y) :
    unionOf (x :: A) (y :: B) = unionOf (x :: A) B := by
  unfold unionOf
  rw [List.filter_cons_of_neg (by simp [(take_two_eq hx hy).2 h])]
theorem union_right {y} {A B : List Bytes} (hy : 2 ≤ y.length) (hA : Long A) (h : ∀ r ∈ A, keyOf y < keyOf r) :
    unionOf A (y :: B) = y :: unionOf A B := by
  unfold unionOf
  rw [List.filter_cons_of_pos (by
    refine decide_eq_true fun c => ?_
    obtain ⟨r, hr, e⟩ := List.mem_map.1 c
    exact (h r hr).ne' ((take_two_eq (hA r hr) hy).1 e))]
  cases A with
  | nil => simp
  | cons x A => exact List.cons_merge_cons_neg _ _ _ (by
      simpa using (take_two_lt hy (hA x (List.mem_cons_self ..))).2 (h x (List.mem_cons_self ..)))
/-- The code of the first record, or a number above all codes. -/
def firstKey : List Bytes → ℕ | [] => 65536 | x :: _ => keyOf x
theorem Rising.first {l : List Bytes} (h : Rising l) : ∀ r ∈ l, firstKey l ≤ keyOf r := by
  obtain _ | ⟨x, l⟩ := l
  · nofun
  exact fun r hr => (List.mem_cons.1 hr).elim (fun e => e ▸ le_rfl) fun m => (h.tail.2.1 r m).le
/-- One step of the merge. -/
theorem union_step {A B : List Bytes} (hA : Rising A) (hB : Rising B) :
    (∀ x A', A = x :: A' → firstKey A < firstKey B → unionOf A B = x :: unionOf A' B) ∧
    (∀ x A' y B', A = x :: A' → B = y :: B' → firstKey A = firstKey B → unionOf A B = x :: unionOf A' B') ∧
    ∀ y B', B = y :: B' → firstKey B < firstKey A → unionOf A B = y :: unionOf A B' := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x A' rfl h
    exact union_left hA.tail.2.2 hB.long fun r hr => h.trans_le (hB.first r hr)
  · rintro x A' y B' rfl rfl h
    rw [union_both hA.tail.2.2 hB.tail.2.2 h]
    exact union_left hA.tail.2.2 hB.tail.1.long fun r hr => (show keyOf x = keyOf y from h) ▸ hB.tail.2.1 r hr
  · rintro y B' rfl h
    exact union_right hB.tail.2.2 hA.long fun r hr => h.trans_le (hA.first r hr)
theorem union_mem {A B : List Bytes} {r} (h : r ∈ unionOf A B) : r ∈ A ∨ r ∈ B := (List.mem_merge.1 h).imp_right List.mem_of_mem_filter
theorem Rising.cons {x} {l : List Bytes} (h : Rising l) (hx : x.length = 2 + Party.sigBytes) (k : ∀ r ∈ l, keyOf x < keyOf r) :
    Rising (x :: l) := ⟨fun r hr => (List.mem_cons.1 hr).elim (· ▸ hx) (h.1 r), .cons k h.2⟩
theorem union_rising : ∀ (A B : List Bytes), Rising A → Rising B → Rising (unionOf A B)
  | [], B, _, hB => by simpa [unionOf] using hB
  | A, [], hA, _ => by simpa [unionOf] using hA
  | x :: A, y :: B, hA, hB => by
    obtain ⟨s1, s2, s3⟩ := union_step hA hB
    have a := hA.tail; have b := hB.tail
    rcases lt_trichotomy (keyOf x) (keyOf y) with h | h | h
    · rw [s1 _ _ rfl h]
      exact (union_rising A (y :: B) a.1 hB).cons (hA.1 x (List.mem_cons_self ..)) fun r hr =>
        (union_mem hr).elim (a.2.1 r) fun m => h.trans_le (hB.first r m)
    · rw [s2 _ _ _ _ rfl rfl h]
      exact (union_rising A B a.1 b.1).cons (hA.1 x (List.mem_cons_self ..)) fun r hr => (union_mem hr).elim (a.2.1 r) fun m => h ▸ b.2.1 r m
    · rw [s3 _ _ rfl h]
      exact (union_rising (x :: A) B hA b.1).cons (hB.1 y (List.mem_cons_self ..)) fun r hr =>
        (union_mem hr).elim (fun m => h.trans_le (hA.first r m)) (b.2.1 r)
termination_by A B => A.length + B.length

variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}
theorem strings_drop (v : alloc.vec.Vec Str) {k : ℕ} (h : k < v.val.length) :
    (strings v).drop k = bytes v.val[k].val :: (strings v).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [strings] using h)]; simp [strings]
theorem code_at_spec (v : alloc.vec.Vec Str) (h : Long (strings v)) (k : Usize) :
    coordinator.code_at v.deref k ⦃ r => r.val = firstKey ((strings v).drop k.val) ⦄ := by
  unfold coordinator.code_at
  dsimp only
  split
  · rename_i g
    have g : k.val < v.val.length := by simpa [UScalar.lt_equiv] using g
    have l := h _ (List.mem_map_of_mem (List.getElem_mem g))
    rw [strings_drop v g]
    refine spec_bind (slice_get _ k (by rwa [deref_val])) fun x ex => ?_
    obtain rfl : x = v.val[k.val] := by simpa using ex
    refine spec_bind (pair_read _ l).1 fun i ei => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (slice_get _ k (by rwa [deref_val])) fun x ex => ?_
    obtain rfl : x = v.val[k.val] := by simpa using ex
    refine spec_bind (pair_read _ l).2 fun j ej => ?_
    exact spec_mono (code_spec _ _ (by simpa using i.hBounds) (by simpa using j.hBounds)) fun r er => by rw [er, ei.2, ej.2]; rfl
  · rename_i g
    rw [List.drop_eq_nil_of_le (by simpa [strings, UScalar.lt_equiv] using g)]
    exact (spec_ok _).2 rfl
theorem merge_objections (v : alloc.vec.Vec Str) (other : coordinator.Book) (hA : Rising (strings v)) (hB : Rising (strings other.objections)) :
    coordinator.Book.take_in_loop1 v other (alloc.vec.Vec.new _) 0#usize 0#usize ⦃ r => strings r = unionOf (strings v) (strings other.objections) ⦄ := by
  unfold coordinator.Book.take_in_loop1
  have la : v.val.length ≤ 65536 := by simpa [strings] using hA.length
  have lb : other.objections.val.length ≤ 65536 := by simpa [strings] using hB.length
  have big := @usize_big
  refine loop.spec_decr_nat (fun s : alloc.vec.Vec Str × Usize × Usize => v.val.length - s.2.1.val + (other.objections.val.length - s.2.2.val))
    (fun s => s.2.1.val ≤ v.val.length ∧ s.2.2.val ≤ other.objections.val.length ∧ s.1.val.length ≤ s.2.1.val + s.2.2.val ∧
      strings s.1 ++ unionOf ((strings v).drop s.2.1.val) ((strings other.objections).drop s.2.2.val) =
        unionOf (strings v) (strings other.objections)) _ _ _ ?_ ⟨by simp, by simp, by simp, by simp [strings]⟩
  rintro ⟨out, a, b⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  have ra : Rising ((strings v).drop a.val) := ⟨fun r hr => hA.1 r (List.mem_of_mem_drop hr), hA.2.sublist (List.drop_sublist ..)⟩
  have rb : Rising ((strings other.objections).drop b.val) :=
    ⟨fun r hr => hB.1 r (List.mem_of_mem_drop hr), hB.2.sublist (List.drop_sublist ..)⟩
  obtain ⟨s1, s2, s3⟩ := union_step ra rb
  have top (w : alloc.vec.Vec Str) (k : ℕ) : (k < w.val.length → firstKey ((strings w).drop k) < 65536) ∧
      (firstKey ((strings w).drop k) < 65536 → k < w.val.length) :=
    ⟨fun g => by rw [strings_drop w g]; exact keyOf_lt _, fun g => by
      by_contra n; rw [List.drop_eq_nil_of_le (by simpa [strings] using n)] at g; exact absurd g (lt_irrefl _)⟩
  have go (some : a.val < v.val.length ∨ b.val < other.objections.val.length) : (do
      let mine ← coordinator.code_at v.deref a
      let theirs ← coordinator.code_at other.objections.deref b
      let (out1, a1) ← if mine ≤ theirs then do
          let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Str) v a
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
          let out2 ← alloc.vec.Vec.push out v2
          let a2 ← a + 1#usize
          ok (out2, a2)
        else do
          let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Str) other.objections b
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
          let out2 ← alloc.vec.Vec.push out v2
          ok (out2, a)
      if theirs ≤ mine then do
        let b1 ← b + 1#usize
        ok (cont (out1, a1, b1))
      else ok (cont (out1, a1, b)) : Result (ControlFlow (alloc.vec.Vec Str × Usize × Usize) (alloc.vec.Vec Str))) ⦃ r =>
      ∃ s, r = cont s ∧ (s.2.1.val ≤ v.val.length ∧ s.2.2.val ≤ other.objections.val.length ∧ s.1.val.length ≤ s.2.1.val + s.2.2.val ∧
        strings s.1 ++ unionOf ((strings v).drop s.2.1.val) ((strings other.objections).drop s.2.2.val) =
          unionOf (strings v) (strings other.objections)) ∧
        v.val.length - s.2.1.val + (other.objections.val.length - s.2.2.val) < v.val.length - a.val + (other.objections.val.length - b.val) ⦄ := by
    refine spec_bind (code_at_spec v hA.long a) fun x ex => spec_bind (code_at_spec _ hB.long b) fun y ey => ?_
    have ta := top v a.val; have tb := top other.objections b.val
    have push (w : Str) {o : alloc.vec.Vec Str} (e : o.val = out.val ++ [w]) : strings o = strings out ++ [bytes w.val] := by simp [strings, e]
    by_cases g : x ≤ y
    · have g' : x.val ≤ y.val := g
      have ha : a.val < v.val.length := some.elim id fun m => ta.2 (by have := tb.1 m; omega)
      rw [if_pos g]
      simp only [bind_assoc_eq]
      refine spec_bind (vec_get v a ha) fun w ew => ?_
      rw [vec_clone, bind_tc_ok]
      refine spec_bind (vec_push out w (by omega)) fun o eo => ?_
      have lo : o.val.length = out.val.length + 1 := by simp [eo]
      step as ⟨a', ea⟩
      split
      · rename_i g2
        have g2 : y.val ≤ x.val := g2
        have hb : b.val < other.objections.val.length := tb.2 (by have := ta.1 ha; omega)
        step as ⟨b', eb⟩
        refine ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, by dsimp only; omega⟩
        dsimp only
        rw [← h4, s2 _ _ _ _ (strings_drop v ha) (strings_drop _ hb) (by omega), push w eo, ew, ea, eb]; simp
      · rename_i g2
        have g2 : ¬ y.val ≤ x.val := g2
        refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, h2, by dsimp only; omega, ?_, by dsimp only; omega⟩
        dsimp only
        rw [← h4, s1 _ _ (strings_drop v ha) (by omega), push w eo, ew, ea]; simp
    · have g' : ¬ x.val ≤ y.val := g
      have hb : b.val < other.objections.val.length := tb.2 (by
        have : x.val ≤ 65536 := by rw [ex]; generalize (strings v).drop a.val = l; cases l; exacts [le_rfl, (keyOf_lt _).le]
        omega)
      rw [if_neg g]
      simp only [bind_assoc_eq]
      refine spec_bind (vec_get _ b hb) fun w ew => ?_
      rw [vec_clone, bind_tc_ok]
      refine spec_bind (vec_push out w (by omega)) fun o eo => ?_
      have lo : o.val.length = out.val.length + 1 := by simp [eo]
      simp only [bind_tc_ok, Std.uncurry_apply_pair]
      rw [if_pos (show y ≤ x from (by omega : y.val ≤ x.val))]
      step as ⟨b', eb⟩
      refine ⟨_, rfl, h1, by dsimp only; omega, by dsimp only; omega, ?_, by dsimp only; omega⟩
      dsimp only
      rw [← h4, s3 _ _ (strings_drop _ hb) (by omega), push w eo, ew, eb]; simp
  show coordinator.Book.take_in_loop1.body v other out a b ⦃ _ ⦄
  unfold coordinator.Book.take_in_loop1.body
  dsimp only
  split
  · rename_i g
    exact spec_mono (go (.inl (by simpa [UScalar.lt_equiv] using g))) fun r ⟨s, e, h⟩ => e ▸ h
  split
  · rename_i g
    exact spec_mono (go (.inr (by simpa [UScalar.lt_equiv] using g))) fun r ⟨s, e, h⟩ => e ▸ h
  · rename_i g1 g2
    rw [List.drop_eq_nil_of_le (by simpa [strings, UScalar.lt_equiv] using g1),
      List.drop_eq_nil_of_le (by simpa [strings, UScalar.lt_equiv] using g2)] at h4
    exact (spec_ok _).2 (by simpa [unionOf] using h4)
/-- The marks `x`, with the first `k` of them joined by `||` with those of `y`. -/
def marked (x y : List Bool) (k : ℕ) : List Bool := List.zipWith (· || ·) (x.take k) (y.take k) ++ x.drop k
theorem marked_next {x y : List Bool} {k : ℕ} (hx : k < x.length) (hy : k < y.length) : (marked x y k).length = x.length ∧
    (marked x y k).getD k false = x[k] ∧ (marked x y k).set k (x[k] || y[k]) = marked x y (k + 1) := by
  obtain ⟨A, a, B, e1, e2, e3, e4, e5, e6⟩ := split_at x hx
  obtain ⟨C, b, -, f1, f2, -, -, f5, f6⟩ := split_at y hy
  have l : (List.zipWith (· || ·) A C).length = k := by simp [e6, f6]
  have lx : x.length = k + (B.length + 1) := by rw [← List.take_append_drop k x, e1, e3]; simp [e6]
  unfold marked
  rw [e1, e2, e3, e4, e5, f1, f2, f5, List.zipWith_append (by omega), List.set_append_right _ _ l.le, List.getD_eq_getElem?_getD,
    List.getElem?_append_right l.le]
  simp [l, lx, e6, f6]
theorem merge_marks (v w u : alloc.vec.Vec Bool) (other : coordinator.Book) {n : ℕ} (h1 : v.val.length = n) (h2 : w.val.length = n)
    (h3 : other.lied.val.length = n) (h4 : other.silent.val.length = n) (h5 : u.val.length = n) (h6 : other.gone.val.length = n) :
    coordinator.Book.take_in_loop0 ⟨0#usize, v.len⟩ v w u other ⦃ v' w' u' o => v'.val = List.zipWith (· || ·) v.val other.lied.val ∧
      w'.val = List.zipWith (· || ·) w.val other.silent.val ∧ u'.val = List.zipWith (· || ·) u.val other.gone.val ∧ o = other ⦄ := by
  unfold coordinator.Book.take_in_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec Bool × coordinator.Book) =>
    s.1.val = marked v.val other.lied.val k ∧ s.2.1.val = marked w.val other.silent.val k ∧ s.2.2.1.val = marked u.val other.gone.val k ∧
    s.2.2.2 = other) _ _ _ _ (by simp) ⟨by simp [marked], by simp [marked], by simp [marked], rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, y, z, o⟩ hk e ⟨e1, e2, e4, e3⟩
    replace hk : k.val < n := by simpa [h1] using hk
    dsimp only at e1 e2 e3 e4
    subst e3
    obtain ⟨a1, a2, a3⟩ := marked_next (x := v.val) (y := o.lied.val) (k := k.val) (by omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := marked_next (x := w.val) (y := o.silent.val) (k := k.val) (by omega) (by omega)
    obtain ⟨c1, c2, c3⟩ := marked_next (x := u.val) (y := o.gone.val) (k := k.val) (by omega) (by omega)
    simp only [coordinator.Book.take_in_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_getD x k false (by rw [e1]; omega)) fun p ep => ?_
    rw [e1, a2] at ep
    refine spec_bind (Pₘ := fun r : coordinator.Book × Bool => r = (o, v.val[k.val] || o.lied.val[k.val])) ?_ fun _ er => ?_
    · split
      · rename_i g; exact (spec_ok _).2 (by rw [← ep, g]; rfl)
      · rename_i g; exact spec_bind (vec_get _ k (by omega)) fun q eq => (spec_ok _).2 (by rw [← ep, eq, Bool.eq_false_iff.2 g]; rfl)
    subst er
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (vec_set x k (by rw [e1]; omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => spec_bind (vec_getD y k false (by rw [e2]; omega)) fun q eq => ?_
    rw [e2, b2] at eq
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec Bool × coordinator.Book × Bool =>
      r = (back (v.val[k.val] || o.lied.val[k.val]), o, w.val[k.val] || o.silent.val[k.val])) ?_ fun _ er => ?_
    · split
      · rename_i g; exact (spec_ok _).2 (by rw [← eq, g]; rfl)
      · rename_i g; exact spec_bind (vec_get _ k (by omega)) fun t et => (spec_ok _).2 (by rw [← eq, et, Bool.eq_false_iff.2 g]; rfl)
    subst er
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (vec_set y k (by rw [e2]; omega)) fun ⟨_, back'⟩ ⟨_, hb'⟩ => spec_bind (vec_getD z k false (by rw [e4]; omega)) fun s es => ?_
    rw [e4, c2] at es
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec Bool × coordinator.Book × Bool =>
      r = (back' (w.val[k.val] || o.silent.val[k.val]), o, u.val[k.val] || o.gone.val[k.val])) ?_ fun _ er => ?_
    · split
      · rename_i g; exact (spec_ok _).2 (by rw [← es, g]; rfl)
      · rename_i g; exact spec_bind (vec_get _ k (by omega)) fun t et => (spec_ok _).2 (by rw [← es, et, Bool.eq_false_iff.2 g]; rfl)
    subst er
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (vec_set z k (by rw [e4]; omega)) fun ⟨_, back''⟩ ⟨_, hb''⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, rfl⟩
    · exact (hb _).trans (e1 ▸ a3)
    · exact (hb' _).trans (e2 ▸ b3)
    · exact (hb'' _).trans (e4 ▸ c3)
  · rintro it it' ⟨x, y, z, o⟩ e ⟨e1, e2, e4, e3⟩
    simp only [coordinator.Book.take_in_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, e3⟩
    · simpa [marked, h1, List.take_of_length_le h1.le, List.take_of_length_le h3.le, List.drop_eq_nil_of_le h1.le] using e1
    · simpa [marked, h1, List.take_of_length_le h2.le, List.take_of_length_le h4.le, List.drop_eq_nil_of_le h2.le] using e2
    · simpa [marked, h1, List.take_of_length_le h5.le, List.take_of_length_le h6.le, List.drop_eq_nil_of_le h5.le] using e4
theorem made_by_spec (v : alloc.vec.Vec Str) (h : Long (strings v)) (p : Usize) :
    coordinator.made_by v.deref p ⦃ n => n.val = (strings v).countP fun r => (r.getD 0 0).val = p.val ⦄ := by
  unfold coordinator.made_by coordinator.made_by_loop
  have := v.property
  have ll : (strings v).length = v.val.length := by simp [strings]
  refine index_loop _ (fun k (n : Usize) => n.val = ((strings v).take k).countP fun r => (r.getD 0 0).val = p.val) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' n hj e hn
    have hj : j.val < v.val.length := by simpa [deref_val] using hj
    have le : n.val ≤ j.val := hn ▸ List.countP_le_length.trans (List.length_take_le ..)
    have hl := h _ (List.mem_map_of_mem (f := fun x : Str => bytes x.val) (List.getElem_mem hj))
    simp only [coordinator.made_by_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_get _ j (by rwa [deref_val])) fun x ex => ?_
    obtain rfl : x = v.val[j.val] := by simpa using ex
    refine spec_bind (pair_read _ hl).1 fun a ha => ?_
    have c : ((bytes v.val[j.val].val).getD 0 0).val = p.val ↔ UScalar.cast .Usize a = p := by
      have : (UScalar.cast .Usize a).val = a.val := by scalar_tac
      rw [UScalar.eq_equiv, this, ha.1]; rfl
    have b : ∀ q : Bool, (UScalar.cast_fromBool .Usize q).val = if q then 1 else 0 := fun q => by
      cases q
      exacts [Nat.zero_mod _, Nat.mod_eq_of_lt (Nat.one_lt_two_pow UScalarTy.Usize.numBits_nonzero)]
    have := b (decide (UScalar.cast .Usize a = p))
    refine spec_bind (Usize.add_spec (by split at this <;> omega)) fun m hm => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hm, this, hn, take_succ_getD _ [] (ll ▸ hj), strings_getD _ hj, List.countP_append, List.countP_singleton]
    simp only [c]
  · rintro it it' n e h
    simp only [coordinator.made_by_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll, deref_val])] at h⟩
theorem merge_names (v : alloc.vec.Vec Bool) (out : alloc.vec.Vec Str) (h : Long (strings out)) (f : Usize) :
    coordinator.Book.take_in_loop2 ⟨0#usize, v.len⟩ v out f ⦃ r =>
      r.val = v.val.mapIdx fun k x => x || f.val < (strings out).countP fun r => (r.getD 0 0).val = k + 1 ⦄ := by
  unfold coordinator.Book.take_in_loop2
  have := v.property
  refine index_loop _ (fun j (r : alloc.vec.Vec Bool) => r.val = v.val.mapIdx fun k x =>
    x || (k < j ∧ f.val < (strings out).countP fun r => (r.getD 0 0).val = k + 1)) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact List.ext_getElem (by simp) fun k _ _ => by simp
  · rintro j it it' r hj e hr
    have hj : j.val < v.val.length := by simpa using hj
    simp only [coordinator.Book.take_in_loop2.body, e, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i ei => spec_bind (made_by_spec out h i) fun n en => ?_
    rw [show i.val = j.val + 1 by simpa using ei] at en
    split <;> rename_i q
    · refine spec_bind (vec_set r j (by rw [hr]; simpa using hj)) fun ⟨_, back⟩ ⟨_, hb⟩ => (spec_ok _).2 ⟨_, rfl, (hb _).trans ?_⟩
      have q : f.val < n.val := by scalar_tac
      rw [hr]
      refine List.ext_getElem (by simp) fun k _ _ => ?_
      simp only [List.getElem_set, List.getElem_mapIdx]
      split <;> rename_i g
      · subst g; rw [← en]; simp [q]
      · simp only [show k < j.val + 1 ↔ k < j.val by omega]
    · have q : ¬ f.val < n.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, hr.trans (List.ext_getElem (by simp) fun k _ _ => ?_)⟩
      simp only [List.getElem_mapIdx]
      by_cases g : j.val = k
      · subst g; rw [← en]; simp [q]
      · simp only [show k < j.val + 1 ↔ k < j.val by omega]
  · rintro it it' r e hr
    simp only [coordinator.Book.take_in_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hr.trans (List.ext_getElem (by simp) fun k hk _ => ?_)⟩
    simp only [List.getElem_mapIdx, show k < (alloc.vec.Vec.len v).val by simpa using hk, true_and]
theorem take_in_spec (b c : coordinator.Book) (f : Usize) {n} (hb : (book b).Fits n) (hc : (book c).Fits n) :
    coordinator.Book.take_in b c f ⦃ r => r.record = b.record ∧ r.f = b.f ∧ book r = (book b).merge (book c) f.val ∧ (book r).Fits n ⦄ := by
  unfold coordinator.Book.take_in
  have rb := rising_iff.2 hb.2.2.2; have rc := rising_iff.2 hc.2.2.2
  refine spec_bind (merge_marks b.lied b.silent b.gone c hb.1 hb.2.1 hc.1 hc.2.1 hb.2.2.1 hc.2.2.1) fun ⟨v, w, u, o⟩ ⟨e1, e2, e4, e3⟩ => ?_
  subst e3
  refine spec_bind (merge_objections _ _ rb rc) fun r er => ?_
  refine spec_bind (merge_names v r (er ▸ (union_rising _ _ rb rc).long) f) fun v' e5 => (spec_ok _).2 ?_
  have e : book ⟨b.record, b.f, v', w, u, r⟩ = (book b).merge (book o) f.val := by simp only [book, e5, e1, e2, e4, er]; rfl
  refine ⟨rfl, rfl, e, e ▸ ⟨?_, ?_, ?_, rising_iff.1 (union_rising _ _ rb rc)⟩⟩
  · have := hb.1; have := hc.1; simp only [Party.Book.merge, List.length_mapIdx, List.length_zipWith]; omega
  · have := hb.2.1; have := hc.2.1; simp only [Party.Book.merge, List.length_zipWith]; omega
  · have := hb.2.2.1; have := hc.2.2.1; simp only [Party.Book.merge, List.length_zipWith]; omega
theorem beside_spec (b c : coordinator.Book) : coordinator.Book.beside b c ⦃ r => r = true ↔ Beside b c ⦄ := by
  unfold coordinator.Book.beside
  rw [array_eq, bind_tc_ok]
  split <;> rename_i q
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (decide_eq_true h.1) q⟩
  split <;> rename_i q'
  · exact spec_mono (fits_spec c _) fun r h => h.trans ⟨fun g => ⟨of_decide_eq_true q, q', by simpa using g⟩, fun g => by simpa using g.2.2⟩
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.2.1 q'⟩
theorem books : Books := by
  refine ⟨fun record n f _ => ?_, fun b c => ?_⟩
  · unfold coordinator.Book.new
    step as ⟨v, hv⟩
    have c : alloc.vec.CloneVec.clone core.clone.CloneBool v = ok v := by
      obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneBool.clone) (s := v.slice) fun _ _ => rfl)
      simp [alloc.vec.CloneVec.clone, e, ← h]
    simp only [c, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, by simp [book, hv, strings]⟩
  unfold coordinator.Book.merge
  refine spec_bind (fits_spec b _) fun x hx => ?_
  rw [vec_len_val] at hx
  split <;> rename_i q
  swap
  · exact (spec_ok _).2 ⟨fun s => absurd (hx.2 s.1.2.2) q, fun _ => ⟨rfl, rfl⟩⟩
  refine spec_bind (beside_spec b c) fun y hy => ?_
  split <;> rename_i q'
  swap
  · exact (spec_ok _).2 ⟨fun s => absurd (hy.2 s.2) q', fun _ => ⟨rfl, rfl⟩⟩
  exact spec_bind (take_in_spec b c b.f (hx.1 q) (hy.1 q').2.2) fun r hr => (spec_ok _).2
    ⟨fun _ => ⟨rfl, ⟨hr.1, hr.2.1, hr.2.2.2⟩, hr.2.2.1⟩, fun n => absurd ⟨⟨rfl, rfl, hx.1 q⟩, hy.1 q'⟩ n⟩

/-- The room that an entry takes. -/
def entryCost (e : Party.Entry) : ℕ := 8 + e.common.length + (e.own.map List.length).sum
theorem frame_le (d : Party.Lead) {k : ℕ} (hk : k < d.log.length) (i : ℕ) : (d.frame k i).length ≤ entryCost d.log[k] := by
  have : (d.log[k].own.getD (d.members.idxOf i) []).length ≤ (d.log[k].own.map List.length).sum := by
    rw [List.getD_eq_getElem?_getD]
    cases e : d.log[k].own[d.members.idxOf i]? with
    | none => simp
    | some b => exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? e))
  simp only [Party.Lead.frame, List.getElem?_eq_getElem hk, Option.elim_some, List.length_append, Party.word, List.length_map,
    List.length_range, entryCost]
  omega
theorem outgoing_spec (hW : Words64) (h : CInv O c d) (hr : Room d) : Coordinator.outgoing c ⦃ r => deliveries r = d.outgoing ⦄ := by
  have hi := h.is; have hf := h.tidy.toFirm
  have big := links_max hW
  unfold Coordinator.outgoing Party.Lead.outgoing
  rw [lead_side_eq, bind_tc_ok, ← hi.side]
  split
  · rw [show c.side = .Attest from of_decide_eq_true ‹_›]
    unfold Coordinator.requests_to_attest Coordinator.requests_to_attest_loop
    obtain ⟨-, v1, v2, -⟩ := hi.vouched
    have l1 : c.vouched.senders.val.length = d.vouched.2.1.length := by simpa using congrArg List.length v1
    have l2 : c.vouched.statements.val.length = d.vouched.2.1.length := by simpa using congrArg List.length v2
    have few : d.vouched.2.1.length ≤ 128 := by have := hf.senders.length_le; have := hf.few; simp at *; omega
    refine index_loop _ (fun k (o : alloc.vec.Vec (U32 × Str)) => deliveries o =
      (d.vouched.2.1.take k).map fun x => (x.1, [255, 255, 255, 255, 65, 0, 0, 0, 13] ++ x.2)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' o hk e ho
      have hk : k.val < d.vouched.2.1.length := by simpa [l1] using hk
      simp only [Coordinator.requests_to_attest_loop.body, e, lift, bind_tc_ok]
      refine spec_bind (vec_get _ k (by omega)) fun a ea => spec_bind (Rust.extend_spec _ _ (by simp [alloc.slice.Slice.into_vec, Array.make]; omega))
        fun m em => spec_bind (vec_get _ k (by omega)) fun i ei => ?_
      have lo : o.val.length ≤ k.val := by have := congrArg List.length ho; simp [deliveries] at this; omega
      refine spec_bind (vec_push _ _ (by omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have x1 : i.val = d.vouched.2.1[k.val].1 := by rw [ei, ← nats_get _ (by omega)]; simp [v1]
      have x2 : bytes a.val = d.vouched.2.1[k.val].2 := by have := congrArg (·[k.val]?) v2; simpa [l2, hk, ← ea] using this
      rw [take_next _ hk, List.map_append, ← ho]
      simp only [deliveries, eo, List.map_append, List.map_cons, List.map_nil, em, bytes_append, x1, ← x2, Array.val_to_slice]
      unfold message.ATTEST; rfl
    · intro it it' o e ho
      simp only [Coordinator.requests_to_attest_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp [l1])]; rfl⟩
  rename_i g
  have ns : d.side ≠ .attest := by rw [← hi.side]; revert g; cases c.side <;> simp [side]
  rw [hi.side, if_neg (by revert ns; cases d.side <;> simp)]
  refine spec_bind (served_spec hi hf) fun sv es => ?_
  have among := (served_members hf ns).1
  have ls : sv.val.length = d.served.length := by rw [← es]; simp
  have few := among.length_le; have := hf.small
  unfold Coordinator.outgoing_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec (U32 × Str)) => deliveries o = (d.served.take k).map fun i => (i, if d.away.getD (d.place i) false
    then [] else (List.range' (d.seen.getD (d.place i) 0) (d.log.length - d.seen.getD (d.place i) 0)).flatMap (d.frame · i))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' o hk e ho
    have hk : k.val < d.served.length := by simpa [ls] using hk
    have lo : o.val.length ≤ k.val := by have := congrArg List.length ho; simp [deliveries] at this; omega
    have ep : (sv.val[k.val]'(by omega)).val = d.served[k.val] := by rw [← nats_get _ (by omega)]; simp [es]
    have mem := among.2 _ (List.getElem_mem hk)
    have pl := hf.place (hf.members.2 _ mem)
    have fin (m : Str) (em : bytes m.val = if d.away.getD (d.place d.served[k.val]) false then [] else
        (List.range' (d.seen.getD (d.place d.served[k.val]) 0) (d.log.length - d.seen.getD (d.place d.served[k.val]) 0)).flatMap
          (d.frame · d.served[k.val])) : (do
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) sv k
        let o' ← alloc.vec.Vec.push o (i, m)
        ok (cont (it', o')) : Result (ControlFlow _ (alloc.vec.Vec (U32 × Str)))) ⦃ r => ∃ s, r = cont (it', s) ∧ deliveries s =
          (d.served.take (k.val + 1)).map fun i => (i, if d.away.getD (d.place i) false then [] else
            (List.range' (d.seen.getD (d.place i) 0) (d.log.length - d.seen.getD (d.place i) 0)).flatMap (d.frame · i)) ⦄ :=
      spec_bind (vec_get _ k (by omega)) fun i ei => spec_bind (vec_push _ _ (by omega)) fun o' eo => (spec_ok _).2 ⟨_, rfl, by
        rw [take_next _ hk, List.map_append, ← ho]; simp only [deliveries, eo, List.map_append, List.map_cons, List.map_nil, ei, ep, em]⟩
    simp only [Coordinator.outgoing_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ k (by omega)) fun p e1 => spec_bind (place_listed hi.batch hf p) fun j ej => ?_
    rw [e1, ep] at ej
    refine spec_bind (vec_getD _ j false (by rw [hi.away, hf.away]; omega)) fun aw ea => ?_
    rw [hi.away, ej] at ea
    split
    · rename_i g; exact fin _ (by rw [← ea, if_pos g]; rfl)
    rename_i g
    have l3 : c.seen.val.length = d.batch.listed.length := by rw [← hf.seen, ← hi.seen]; simp
    refine spec_bind (vec_get _ j (by omega)) fun s0 e0 => ?_
    have es0 : s0.val = d.seen.getD (d.place d.served[k.val]) 0 := by rw [← hi.seen, ← ej, List.getD_eq_getElem _ _ (by simp; omega), nats_get _ (by omega), e0]
    refine spec_bind (Pₘ := fun m : Str => bytes m.val = (List.range' s0.val (d.log.length - s0.val)).flatMap (d.frame · d.served[k.val])) ?_
      fun m em => fin m (by rw [← ea, if_neg g, ← es0, em])
    unfold Coordinator.outgoing_loop0_loop0
    have ll := hi.length
    refine span_loop stepsSize _ (fun t (m : Str) => bytes m.val = (List.range' s0.val (t - s0.val)).flatMap (d.frame · d.served[k.val]) ∧
      m.val.length ≤ ((d.log.take t).map entryCost).sum) _ _ _ _ ⟨by simp, by simp⟩ ?_ ?_
    · intro t it it' m h0 ht e ⟨h1, h2⟩
      have ht : t.val < d.log.length := by simpa [ll] using ht
      have up : ((d.log.take (t.val + 1)).map entryCost).sum ≤ (d.log.map entryCost).sum :=
        ((List.take_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
      have room : (d.log.map entryCost).sum < 2 ^ 60 := hr.1
      have fl := frame_le d ht d.served[k.val]
      rw [take_next _ ht, List.map_append, List.sum_append] at up ⊢
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at up ⊢
      simp only [Coordinator.outgoing_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (vec_get _ k (by omega)) fun q eq => spec_bind (lead_frame_spec (c := c) hi hf m t ht q (by rw [eq, ep]; exact mem)
        (by rw [eq, ep]; omega)) fun m' em => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩)
      · rw [em, h1, eq, ep, show t.val + 1 - s0.val = t.val - s0.val + 1 by omega, List.range'_concat, List.flatMap_append]
        simp [show s0.val + (t.val - s0.val) = t.val by omega]
      · have := congrArg List.length em
        rw [eq, ep] at this; simp only [List.length_append, bytes_length] at this; omega
    · intro it it' m e ⟨h1, _⟩
      simp only [Coordinator.outgoing_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h1]; congr 2
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ll]; omega
  · intro it it' o e ho
    simp only [Coordinator.outgoing_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp [ls])]⟩
end Refine.Gyre
