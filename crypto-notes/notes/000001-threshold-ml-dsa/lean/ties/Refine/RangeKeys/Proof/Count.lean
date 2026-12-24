import Refine.RangeKeys.Proof.Shown
/-! # The coordinator: from the verdicts to the first decision -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem zipIdx_filter_succ (p : ℕ → Bool) (k : ℕ) : ((List.range' 1 (k + 1)).filter p).zipIdx = ((List.range' 1 k).filter p).zipIdx ++
    if p (k + 1) then [(k + 1, ((List.range' 1 k).filter p).length)] else [] := by
  rw [upto_succ, List.filter_append, List.zipIdx_append]
  by_cases c : p (k + 1) <;> simp [c]
theorem filter_upto_le (p : ℕ → Bool) {k n : ℕ} (h : k ≤ n) :
    ((List.range' 1 k).filter p).length ≤ ((List.range' 1 n).filter p).length :=
  ((List.range'_sublist_right.2 h).filter p).length_le
theorem byte_two (x : U8) : byte x = 2 ↔ x = keygen.COMPLAINT := by
  rw [← byte_injective.eq_iff (b := keygen.COMPLAINT)]; unfold keygen.COMPLAINT; rfl
theorem set_true {l : List Bool} {i j : ℕ} (h : i < l.length) : (l.set i true)[j]! = true ↔ l[j]! = true ∨ j = i := by
  rw [set_get! _ _ _ h]; split <;> simp [*]
theorem supdate (s : Slice Bool) (i : Usize) (h : i.val < s.val.length) :
    Slice.update s i true ⦃ r => r.val = s.val.set i.val true ⦄ := by
  step as ⟨r, hr⟩
  simp [hr]

theorem complaints_spec (h : GroupIs grp g) (v : Slice U8) (hl : g.n ≤ v.val.length) : coordinator.complaints grp v ⦃ n =>
    n.val = (g.parties.filter fun i => (bytes v.val)[i - 1]! = 2).length ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  unfold coordinator.complaints coordinator.complaints_loop
  refine index_loop _ (fun k (n : Usize) => n.val = ((List.range' 1 k).filter fun i => (bytes v.val)[i - 1]! = 2).length) _
    0#usize grp.n _ (by simp) rfl ?_ ?_
  · intro i it it' n hi e h1
    have l2 : n.val ≤ i.val := h1 ▸ (List.length_filter_le _ _).trans (by simp)
    have ek : (bytes v.val)[i.val + 1 - 1]! = byte v.val[i.val]! := bytes_get _ _
    unfold coordinator.complaints_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget v rfl (show i.val < _ by omega)]
    rw [upto_succ, List.filter_append, List.length_append, ← h1]
    split
    · apply spec_bind (uadd n 1#usize (by scalar_tac))
      intro m hm
      exact (spec_ok _).2 ⟨_, rfl, by rw [one_yes (by exact decide_eq_true (ek.trans ((byte_two _).2 ‹_›)))]; exact hm⟩
    · exact (spec_ok _).2 ⟨_, rfl, by
        rw [one_no (by exact fun c => ‹¬ _› ((byte_two _).1 (ek.symm.trans (of_decide_eq_true c))))]; rfl⟩
  · intro it it' n e h1
    unfold coordinator.complaints_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn] at h1; exact h1⟩

/-- The marks after the complaints E of party l. -/
def Judged (g : Group) (C : ℕ → Bytes → Prop) (S : ℕ → Prop) (l : ℕ) (E : List (ℕ × Bytes)) (u n d o : List Bool) : Prop :=
  d.length = g.n ∧ o.length = g.n ∧ ∀ i, 1 ≤ i → (d[i - 1]! = true ↔ u[i - 1]! = true ∨ ∃ e ∈ E, e.1 = i ∧ C i e.2) ∧
    (o[i - 1]! = true ↔ n[i - 1]! = true ∨ (∃ e ∈ E, e.1 = i ∧ C i e.2) ∨ i = l ∧ ∃ e ∈ E, ¬ C e.1 e.2 ∧ S e.1)

section
variable {C : ℕ → Bytes → Prop} {S : ℕ → Prop} {l : ℕ} {E : List (ℕ × Bytes)} {u n a b : List Bool}
theorem Judged.yes (h : Judged g C S l E u n a b) {k : ℕ} (hk : k < g.n) {s : Bytes} (hc : C (k + 1) s) :
    Judged g C S l (E ++ [(k + 1, s)]) u n (a.set k true) (b.set k true) := by
  obtain ⟨h2, h3, h4⟩ := h
  refine ⟨by simp [h2], by simp [h3], fun i i1 => ?_⟩
  rw [set_true (by omega), set_true (by omega), (h4 i i1).1, (h4 i i1).2]
  have : k + 1 = i ∧ C i s ↔ k + 1 = i := ⟨fun z => z.1, fun z => ⟨z, z ▸ hc⟩⟩
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, hc, not_true, false_and, or_false,
    show i - 1 = k ↔ k + 1 = i by omega, this]
  simp only [or_assoc, or_comm, or_left_comm, and_self]
theorem Judged.no (h : Judged g C S l E u n a b) (l1 : 1 ≤ l) (l2 : l ≤ g.n) {k : ℕ} {s : Bytes} (hc : ¬ C k s) (hs : S k) :
    Judged g C S l (E ++ [(k, s)]) u n a (b.set (l - 1) true) := by
  obtain ⟨h2, h3, h4⟩ := h
  refine ⟨h2, by simp [h3], fun i i1 => ?_⟩
  rw [set_true (by omega), (h4 i i1).1, (h4 i i1).2]
  have : ¬ (k = i ∧ C i s) := fun z => hc (z.1 ▸ z.2)
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, hc, hs, not_false_eq_true, and_self, or_true,
    and_true, show i - 1 = l - 1 ↔ i = l by omega, this, or_false, true_and, or_assoc]
  exact or_congr_right (or_congr_right ⟨fun z => z.elim (·.1) id, Or.inr⟩)
theorem Judged.skip (h : Judged g C S l E u n a b) {k : ℕ} {s : Bytes} (hc : ¬ C k s) (hs : ¬ S k) :
    Judged g C S l (E ++ [(k, s)]) u n a b := by
  obtain ⟨h2, h3, h4⟩ := h
  refine ⟨h2, h3, fun i i1 => ?_⟩
  rw [(h4 i i1).1, (h4 i i1).2]
  have : ¬ (k = i ∧ C i s) := fun z => hc (z.1 ▸ z.2)
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, hs, and_false, this, or_false, and_self]
end
/-- The marks after the complaints of the first k parties. -/
def Marks (g : Group) (C : ℕ → ℕ → Bytes → Prop) (S : ℕ → ℕ → Prop) (E : ℕ → List (ℕ × Bytes)) (k : ℕ) (a b : List Bool) : Prop :=
  a.length = g.n ∧ b.length = g.n ∧ ∀ i, 1 ≤ i → (a[i - 1]! = true ↔ ∃ l ∈ List.range' 1 k, ∃ e ∈ E l, e.1 = i ∧ C i l e.2) ∧
    (b[i - 1]! = true ↔ (∃ l ∈ List.range' 1 k, ∃ e ∈ E l, e.1 = i ∧ C i l e.2) ∨ i ≤ k ∧ ∃ e ∈ E i, ¬ C e.1 i e.2 ∧ S e.1 i)
theorem Marks.next {C S E k a b a' b'} (h : Marks g C S E k a b)
    (j : Judged g (fun i => C i (k + 1)) (fun i => S i (k + 1)) (k + 1) (E (k + 1)) a b a' b') : Marks g C S E (k + 1) a' b' := by
  refine ⟨j.1, j.2.1, fun i i1 => ?_⟩
  rw [(j.2.2 i i1).1, (j.2.2 i i1).2, (h.2.2 i i1).1, (h.2.2 i i1).2]
  have : (i = k + 1 ∧ ∃ e ∈ E (k + 1), ¬ C e.1 (k + 1) e.2 ∧ S e.1 (k + 1)) ↔ i = k + 1 ∧ ∃ e ∈ E i, ¬ C e.1 i e.2 ∧ S e.1 i :=
    and_congr_right fun z => by rw [z]
  have e : (∃ l ∈ List.range' 1 (k + 1), ∃ e ∈ E l, e.1 = i ∧ C i l e.2) ↔
      (∃ l ∈ List.range' 1 k, ∃ e ∈ E l, e.1 = i ∧ C i l e.2) ∨ ∃ e ∈ E (k + 1), e.1 = i ∧ C i (k + 1) e.2 := by
    simp only [upto_succ, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  rw [e, this, show i ≤ k + 1 ↔ i ≤ k ∨ i = k + 1 by omega, or_and_right]
  exact ⟨Iff.rfl, or_or_or_comm⟩

theorem whole_spec (h : GroupIs grp g) (v : Slice U8) : coordinator.whole grp v ⦃ b => b = true ↔ Whole g (bytes v.val) ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  unfold coordinator.whole Whole
  rw [bytes_length]
  dsimp only
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun c => by scalar_tac⟩
  apply spec_bind (complaints_spec h v (by scalar_tac))
  intro m hm
  have lm : m.val ≤ g.n := hm ▸ (inside_filter _).2.1
  rw [← hm]
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  exact decide_eq_true_iff.trans (by scalar_tac)
theorem heard_spec (h : GroupIs grp g) (rs : Strings) : coordinator.heard grp rs ⦃ n =>
    n.val = (g.parties.filter fun l => Whole g (owned rs.val)[l - 1]!).length ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  unfold coordinator.heard coordinator.heard_loop
  refine index_loop _ (fun k (n : Usize) => n.val = ((List.range' 1 k).filter fun l => Whole g (owned rs.val)[l - 1]!).length) _
    0#usize grp.n _ (by simp) rfl ?_ ?_
  · intro i it it' n hi e h1
    have l2 : n.val ≤ i.val := h1 ▸ (List.length_filter_le _ _).trans (by simp)
    unfold coordinator.heard_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [upto_succ, List.filter_append, List.length_append, ← h1]
    split
    swap
    · have c : ¬ Whole g (owned rs.val)[i.val + 1 - 1]! := by
        rw [owned_out (by scalar_tac), Whole, List.length_nil]; omega
      exact (spec_ok _).2 ⟨_, rfl, by rw [one_no (by exact fun k => c (of_decide_eq_true k))]; rfl⟩
    simp only [sget rs rfl (show i.val < _ by scalar_tac), bind_tc_ok]
    apply spec_bind (whole_spec h _)
    intro b hb
    rw [deref_val, ← owned_get] at hb
    split
    · apply spec_bind (uadd n 1#usize (by scalar_tac))
      intro m hm
      exact (spec_ok _).2 ⟨_, rfl, by rw [one_yes (by exact decide_eq_true (hb.1 ‹_›))]; exact hm⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [one_no (by exact fun c => ‹¬ b = true› (hb.2 (of_decide_eq_true c)))]; rfl⟩
  · intro it it' n e h1
    unfold coordinator.heard_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at h1⟩
theorem judge_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Checking) (hx : (checkingOf x).Ok g) (l : Usize)
    (v : Slice U8) (c n : Slice Bool) (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) (hc : c.val.length = g.n) (hn' : n.val.length = g.n) :
    coordinator.Checking.judge x grp l v c n ⦃ c' n' => Judged g (fun i => (checkingOf x).Convicts O g i l.val)
      (fun i => (checkingOf x).Shows i l.val) l.val
      (complaints g (bytes v.val)) c.val n.val c'.val n'.val ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have big := usize_big
  generalize hS : complaints g _ = S
  unfold complaints at hS
  dsimp only at hS
  rw [bytes_length] at hS
  unfold coordinator.Checking.judge coordinator.Checking.judge_loop
  apply spec_bind (whole_spec U.group v)
  intro b hb
  rw [Whole, bytes_length] at hb
  split
  swap
  · rw [← no hS (mt hb.2 ‹_›)]
    exact (spec_ok _).2 ⟨hc, hn', by simp⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (g.parties.filter fun i => (bytes v.val)[i - 1]! = 2).length := ⟨_, rfl⟩
  have hv : v.val.length = g.n + 64 * m := hm ▸ hb.1 ‹_›
  rw [yes hS (hm ▸ hv)]
  step as ⟨e, he⟩
  let p (i : ℕ) : Bool := (bytes v.val)[i - 1]! = 2
  let f (e : ℕ × ℕ) : ℕ × Bytes := (e.1, cut (bytes v.val) (g.n + 64 * e.2) 64)
  refine party_loop _ (fun k (s : Slice Bool × Slice Bool × Usize) => s.2.2.val = g.n + 64 * ((List.range' 1 k).filter p).length ∧
    Judged g (fun i => (checkingOf x).Convicts O g i l.val)
      (fun i => (checkingOf x).Shows i l.val) l.val (((List.range' 1 k).filter p).zipIdx.map f) c.val n.val
      s.1.val s.2.1.val) _ g.n e _ (by omega) ⟨by simpa using hn, hc, hn', by simp⟩ ?_ ?_
  · rintro i k it it' ⟨a, b, t⟩ hi hk e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    obtain ⟨j, ej, hj⟩ := less i hi
    obtain ⟨u, eu, hu⟩ := less l (k := l.val - 1) (by omega)
    have ek : (bytes v.val)[k + 1 - 1]! = byte v.val[k]! := bytes_get _ _
    have mono : ((List.range' 1 (k + 1)).filter p).length ≤ m := hm ▸ filter_upto_le p hk
    unfold coordinator.Checking.judge_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, eu, sget v hj (by omega)]
    rw [zipIdx_filter_succ]
    rw [upto_succ, List.filter_append, List.length_append] at mono ⊢
    split
    swap
    · have c0 : ¬ p (k + 1) = true := fun c => ‹¬ _› ((byte_two _).1 (ek.symm.trans (of_decide_eq_true c)))
      rw [one_no c0, if_neg c0, List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4⟩
    have c0 : p (k + 1) = true := decide_eq_true (ek.trans ((byte_two _).2 ‹_›))
    rw [one_yes c0, List.length_singleton] at mono ⊢
    rw [if_pos c0, List.map_append, List.map_singleton]
    apply spec_bind (digest_from_spec v t (by omega))
    intro sd hsd
    apply spec_bind (convicts_spec U x hx i l sd (by omega) (by omega) l1 l2)
    intro z hz
    rw [hsd, h1, hi] at hz
    refine spec_bind (Pₘ := fun y : Slice Bool × Slice Bool × core.ops.range.Range Usize => y.2.2 = it' ∧ Judged g (fun i => (checkingOf x).Convicts O g i l.val)
      (fun i => (checkingOf x).Shows i l.val) l.val
      (((List.range' 1 k).filter p).zipIdx.map f ++ [f (k + 1, ((List.range' 1 k).filter p).length)]) c.val n.val y.1.val y.2.1.val) ?_ ?_
    · split
      · have cv := hz.1 ‹_›
        apply spec_bind (supdate a j (by omega))
        intro a' ha'
        apply spec_bind (supdate b j (by omega))
        intro b' hb'
        refine (spec_ok _).2 ⟨rfl, ?_⟩
        dsimp only
        rw [ha', hb', hj]
        exact Judged.yes ⟨h2, h3, h4⟩ hk cv
      · have cv := mt hz.2 ‹_›
        apply spec_bind (shows_spec U.group.ok x hx i l (by omega) (by omega) l1 l2)
        intro sh hsh
        rw [hi] at hsh
        split
        · apply spec_bind (supdate b u (by omega))
          intro b' hb'
          refine (spec_ok _).2 ⟨rfl, ?_⟩
          dsimp only
          rw [hb', hu]
          exact Judged.no ⟨h2, h3, h4⟩ l1 l2 cv (hsh.1 ‹_›)
        · simp only [bind_tc_ok]
          exact (spec_ok _).2 ⟨rfl, Judged.skip ⟨h2, h3, h4⟩ cv (mt hsh.2 ‹_›)⟩
    rintro ⟨a', b', it2⟩ ⟨rfl, hy⟩
    simp only [uncurry_apply_pair]
    apply spec_bind (uadd t 64#usize (by scalar_tac))
    intro t' ht'
    exact (spec_ok _).2 ⟨_, rfl, by scalar_tac, hy⟩
  · rintro it it' ⟨a, b, t⟩ e' h'
    unfold coordinator.Checking.judge_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h'.2⟩

theorem marked_spec (m : Slice Bool) (h : m.val.length ≤ 128) :
    coordinator.marked m ⦃ r => nats r.val = (List.range' 1 m.val.length).filter fun i => m.val[i - 1]! ⦄ := by
  have big := usize_big
  unfold coordinator.marked coordinator.marked_loop
  refine spec_mono (filter_loop _ (fun x : U8 => x.val) (fun j => m.val[j]!) (· + 1) m.len ?_ ?_) fun r hr => ?_
  · intro i it it' v hi e hv
    have hi' : i.val < m.val.length := by simpa using hi
    have ci := small_cast8 i (by omega)
    unfold coordinator.marked_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget m rfl hi', lift]
    split
    · step as ⟨y, hy⟩
      apply spec_bind (vpush v y (by omega))
      rintro v1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, rfl, Or.inl ⟨‹_›, y, b1, by omega⟩⟩
    · exact (spec_ok _).2 ⟨_, rfl, Or.inr ⟨Bool.eq_false_iff.2 ‹_›, rfl⟩⟩
  · intro it it' v e
    unfold coordinator.marked_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rw [upto_eq, List.filter_map]; exact hr
theorem byteList_nats (l : List U8) : byteList (nats l) = bytes l := by
  simp only [byteList, nats, bytes, List.map_map]
  exact List.map_congr_left fun x _ => Fin.ext (Nat.mod_eq_of_lt (byte x).isLt)
theorem rising_filter (p : ℕ → Bool) : g.Rising (g.parties.filter p) :=
  ⟨(List.pairwise_lt_range' 1).filter _, (inside_filter p).2.2⟩

theorem count_spec [X : Ext] (U : Under X O grp g) (rs : Strings) (x : coordinator.Checking) (barred : Slice U8) (salt : A32)
    (on : bytes x.opened.group.val = g.mark) (hx : (checkingOf x).Ok g) : coordinator.Checking.count x grp rs barred salt ⦃ r =>
      Goes x countedOf (fun y => (countedOf y).Ok g) r
        ((checkingOf x).count O g (owned rs.val) (nats barred.val) (bytes salt.val)) ⦄ := by
  obtain ⟨s1, s2, -, -, s5, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have hf' := U.group.f
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have hf : (shapeOf x.opened.shape).Fits g := hx.1.1
  have lp : x.places.val.length = g.n := by simpa [checkingOf] using hx.2.1.1
  have lo : x.out.val.length = g.n := hx.2.1.2.1
  obtain ⟨-, b2, b3, b4, -⟩ := bodyAt_facts U.group.ok hf
  obtain ⟨e, ee, he⟩ := more grp.n (by omega)
  generalize hS : Checking.count O g _ _ _ _ = S
  unfold Checking.count at hS
  dsimp only at hS
  unfold coordinator.Checking.count coordinator.Checking.count_loop0 coordinator.Checking.count_loop1
  rw [on_yes U.group on, bind_tc_ok]
  dsimp only
  simp only [ee, bind_tc_ok, lift]
  apply spec_bind (heard_spec U.group rs)
  intro hd hhd
  apply spec_bind (quorum_spec U.group)
  intro qu hqu
  rw [← hhd, ← hqu] at hS
  split
  · exact stops (yes hS (by scalar_tac))
  replace hS := no hS (by scalar_tac)
  apply spec_bind (vfill _ _ grp.n rfl)
  intro c0 hc0
  apply spec_bind (vfill _ _ grp.n rfl)
  intro n0 hn0
  let A (k i : ℕ) : Prop := ∃ l ∈ List.range' 1 k, ∃ e ∈ complaints g (owned rs.val)[l - 1]!, e.1 = i ∧ (checkingOf x).Convicts O g i l e.2
  let L (l : ℕ) : Prop := ∃ e ∈ complaints g (owned rs.val)[l - 1]!, ¬ (checkingOf x).Convicts O g e.1 l e.2 ∧ (checkingOf x).Shows e.1 l
  let I (k : ℕ) (s : alloc.vec.Vec Bool × alloc.vec.Vec Bool) : Prop :=
    Marks g ((checkingOf x).Convicts O g) (checkingOf x).Shows (fun l => complaints g (owned rs.val)[l - 1]!) k s.1.val s.2.val
  have z : ∀ i : ℕ, (List.replicate grp.n.val false)[i]! = false := fun i => by
    by_cases c : i < grp.n.val <;> simp [c]
  apply spec_bind (party_loop _ I (I g.n) g.n e (c0, n0) (by omega)
    ⟨by simp [hc0, hn], by simp [hn0, hn], fun i i1 => by simp only [hc0, hn0, z]; simp; omega⟩ ?_ ?_)
  rotate_left
  · rintro l k it it' ⟨c, n⟩ hl hk e' hm
    have h1 : c.val.length = g.n := hm.1
    have h2 : n.val.length = g.n := hm.2.1
    obtain ⟨j, ej, hj⟩ := less l hl
    unfold coordinator.Checking.count_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, lift, alloc.vec.Vec.deref_mut]
    split
    · simp only [sget rs hj (by scalar_tac), bind_tc_ok]
      apply spec_bind (judge_spec U x hx l _ c.slice n.slice (by omega) (by omega) h1 h2)
      rintro ⟨c', n'⟩ hy
      rw [deref_val, ← owned_get, hl] at hy
      exact (spec_ok _).2 ⟨_, rfl, Marks.next hm hy⟩
    · refine (spec_ok _).2 ⟨_, rfl, Marks.next hm ?_⟩
      rw [owned_out (by scalar_tac), complaints, if_neg (by simp; omega)]
      exact ⟨h1, h2, by simp⟩
  · rintro it it' ⟨c, n⟩ e' h
    unfold coordinator.Checking.count_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨c, n⟩ ⟨c1, n1, cn⟩
  dsimp only at c1 n1 cn
  simp only [uncurry_apply_pair]
  let G (i : ℕ) : Prop := (checkingOf x).places[i - 1]! ≠ [] ∧ (checkingOf x).out[i - 1]! = false ∧ ¬ A g.n i ∧ i ∉ nats barred.val
  let J (k : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8) : Prop :=
    nats s.1.val = (List.range' 1 k).filter (G ·) ∧ owned s.2.1.val = (List.range' 1 k).map (fun i =>
      if G i then (checkingOf x).replies[i - 1]!.take ((checkingOf x).places[i - 1]!)[0]! else []) ∧
    bytes s.2.2.val = ((List.range' 1 k).filter (G ·)).flatMap (fun i =>
      headerDig O (checkingOf x).opened.sid i ((checkingOf x).replies[i - 1]!.take g.headerLen)) ∧ s.2.2.val.length ≤ 64 * k
  apply spec_bind (party_loop _ J (fun y => y.1 = x.opened ∧ J g.n y.2) g.n e (_, _, _) (by omega) ⟨rfl, rfl, rfl, by simp⟩ ?_ ?_)
  · rintro ⟨y, ds, dl, hd⟩ ⟨hy, h1, h2, h3, h4⟩
    obtain rfl : x.opened = y := hy.symm
    dsimp only at h1 h2 h3 h4
    simp only [uncurry_apply_pair]
    replace h1 : nats ds.val = g.parties.filter (G ·) := h1
    have ld : ds.val.length ≤ g.n := by rw [← nats_length, h1]; exact (inside_filter _).2.1
    have mem : ∀ i ∈ g.parties, i ∈ nats ds.val ↔ G i := fun i hi => by
      rw [h1, List.mem_filter, decide_eq_true_eq]; exact and_iff_right hi
    have ed : ∀ p : ℕ → Bool, (∀ i, p i = true ↔ G i) → g.parties.filter p = nats ds.val := fun p hp =>
      (List.filter_congr fun i _ => by rw [Bool.eq_iff_iff, hp, decide_eq_true_eq]).trans h1.symm
    rw [ed _ (by exact fun i => decide_eq_true_iff), nats_length, byteList_nats] at hS
    rw [show List.filter (G ·) (List.range' 1 g.n) = _ from h1.symm] at h3
    apply spec_bind (marked_spec _ (by rw [deref_val]; omega))
    intro nm hnm
    rw [deref_val, n1] at hnm
    have en : ∀ p : ℕ → Bool, (∀ i, p i = true ↔ A g.n i ∨ L i) → g.parties.filter p = nats nm.val := fun p hp =>
      (List.filter_congr fun i hi => by
        rw [Bool.eq_iff_iff, hp, (cn i (mem_upto.1 hi).1).2, and_iff_right (mem_upto.1 hi).2]).trans hnm.symm
    rw [en _ (by exact fun i => decide_eq_true_iff)] at hS
    step as ⟨i3, hi3⟩
    split
    · exact stops (yes hS (by scalar_tac))
    replace hS := no hS (by scalar_tac)
    apply spec_bind (label_deal_spec U.runs _ salt _ _ U.wide (by rw [deref_val]; omega) (by rw [deref_val]; omega))
    intro d hd'
    apply spec_bind (to_vec_spec _)
    intro r0 hr0
    apply spec_bind (dext r0 ds (by rw [hr0, alen]; scalar_tac))
    rintro r1 ⟨hr1, -⟩
    refine (spec_ok _).2 ⟨⟨?_, hx.1, (h1 ▸ rising_filter _ : g.Rising (nats ds.val)), fun i hi => ?_⟩, nofun⟩
    · rw [← hS]
      simp only [countedOf, h2, hd', deref_val, h3, hr1, hr0, to_slice_val]
      rw [List.map_congr_left fun i hi => if_congr (mem i hi) rfl rfl]
      rfl
    · replace hi : i ∈ nats ds.val := hi
      have m := (h1 ▸ inside_filter _ : Inside g (nats ds.val)).2.2 i hi
      have gi := (mem i (mem_upto.2 m)).1 hi
      obtain ⟨-, -, e2, e1, e3, -⟩ := passed U.group.ok hx m.1 m.2 fun z => gi.1 (by rw [places_get hx m.1 m.2, z]; rfl)
      have := e3 0 _ (Nat.zero_le _) le_rfl
      simp only [countedOf, h2, upto_get _ m.1 m.2, if_pos gi, List.length_take, places_get hx m.1 m.2, nats_get, e1,
        show (checkingOf x).replies[i - 1]!.length = _ from (congrArg List.length (owned_get ..)).trans ((bytes_length _).trans e2)]
      exact min_eq_left (e1 ▸ this)
  · rintro i k it it' ⟨ds, dl, hd⟩ hi hk e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have l1 : ds.val.length ≤ k := by rw [← nats_length, h1]; exact (List.length_filter_le _ _).trans (by simp)
    have l2 : dl.val.length = k := by simpa using congrArg List.length h2
    obtain ⟨j, ej, hj⟩ := less i hi
    have ci := small_cast8 i (by omega)
    have pg : (checkingOf x).places[k + 1 - 1]! = nats (x.places.val[k]!).val := places_get hx (by omega) (by omega)
    have skip (c : ¬ G (k + 1)) : (do
        let d1 ← alloc.vec.Vec.push dl (alloc.vec.Vec.new U8)
        ok (cont (it', ds, d1, hd)) : Result (ControlFlow _ (coordinator.Opened × alloc.vec.Vec U8 ×
          alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8))) ⦃ r => ∃ s', r = cont (it', s') ∧ J (k + 1) s' ⦄ := by
      apply spec_bind (vpush dl _ (by omega))
      rintro d1 ⟨b1, -⟩
      have c' := one_no (p := fun i => decide (G i)) (mt of_decide_eq_true c)
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, by dsimp only; omega⟩ <;> rw [upto_succ]
      · rw [List.filter_append, c', List.append_nil]; exact h1
      · rw [List.map_append, List.map_singleton, if_neg c, b1, owned_snoc, h2]; rfl
      · rw [List.filter_append, c', List.append_nil]; exact h3
    unfold coordinator.Checking.count_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, lift, vget x.places hj (by omega), vget c hj (by omega),
      vget x.out hj (by omega), vempty, decide_eq_true_eq]
    by_cases ne : (x.places.val[k]!).val = []
    · simp only [ne, if_true, bind_tc_ok, uncurry_apply_pair]
      exact skip fun z => z.1 (by rw [pg, ne]; rfl)
    simp only [ne, if_false]
    by_cases ou : x.out.val[k]! = true
    · simp only [ou, if_true, bind_tc_ok, uncurry_apply_pair]
      exact skip fun z => by have : x.out.val[k]! = false := z.2.1; rw [ou] at this; cases this
    by_cases nc : c.val[k]! = true
    · simp only [ou, nc, Bool.false_eq_true, if_false, if_true, bind_tc_ok, uncurry_apply_pair]
      exact skip fun z => z.2.2.1 ((cn (k + 1) (by omega)).1.1 nc)
    simp only [ou, nc, Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (Refine.Nilas.place_of_spec barred _)
    rintro o ⟨ho, -⟩
    rw [ci, hi] at ho
    split
    · exact skip fun z => by rename_i y; rw [ho.2 z.2.2.2] at y; simp at y
    have gi : G (k + 1) := ⟨by rw [pg]; simpa [nats] using ne, Bool.eq_false_iff.2 ou, fun z => nc ((cn (k + 1) (by omega)).1.2 z),
      ho.1 (by rename_i y; cases o <;> simp at y ⊢)⟩
    obtain ⟨p1, p2, p3, p0, p5, p6, -⟩ := passed U.group.ok hx (i := k + 1) (by omega) (by omega) ne
    have d1 : bodyAt g (shapeOf x.opened.shape) 0 ≤ bodyAt g (shapeOf x.opened.shape) ((shapeOf x.opened.shape).lots g) :=
      ((bodyAt_facts U.group.ok hx.1.1).2.2.2.2.2 _ le_rfl).1
    have d2 := p5 0 _ (Nat.zero_le _) le_rfl
    rw [Nat.add_sub_cancel] at p1 p2 p3 p0 d2
    simp only [vget x.replies hj p1, vget (x.places.val[k]!) (i := 0#usize) (k := 0) rfl (by omega), bind_tc_ok]
    apply spec_bind (header_len_spec U.group)
    intro a ha
    apply spec_bind (vto _ a (by omega))
    rintro s ⟨hs, ls⟩
    apply spec_bind (label_header_spec U.runs _ _ s U.wide (by omega))
    intro d hd'
    apply spec_bind (aext 64 hd d (by omega))
    rintro hd1 ⟨b1, q1⟩
    apply spec_bind (vto _ _ (by omega))
    rintro t ⟨ht, -⟩
    apply spec_bind (to_vec_spec t)
    intro u hu
    apply spec_bind (vpush dl u (by omega))
    rintro dl1 ⟨b2', -⟩
    apply spec_bind (vpush ds _ (by omega))
    rintro ds1 ⟨b3', -⟩
    have c' := one_yes (p := fun i => decide (G i)) (decide_eq_true gi)
    have er : (checkingOf x).replies[k + 1 - 1]! = bytes (x.replies.val[k]!).val := owned_get _ _
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, by dsimp only; omega⟩ <;> rw [upto_succ]
    · rw [List.filter_append, c', b3', nats_append, h1, ← hi, ← ci]; rfl
    · rw [List.map_append, List.map_singleton, if_pos gi, b2', owned_snoc, h2, hu, ht, bytes_take, er, pg, nats_get]
    · rw [List.filter_append, c', List.flatMap_append, List.flatMap_singleton, b1, h3, hd', ci, hi, hs, bytes_take, ha, er]; rfl
  · rintro it it' ⟨ds, dl, hd⟩ e' h
    unfold coordinator.Checking.count_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

end Refine.RangeKeys
