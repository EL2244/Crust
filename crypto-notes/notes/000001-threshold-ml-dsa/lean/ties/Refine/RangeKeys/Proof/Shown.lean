import Refine.RangeKeys.Proof.Cut
/-! # The coordinator: what each party is shown, and the complaints -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem places_get {x : coordinator.Checking} (hx : (checkingOf x).Ok g) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ g.n) :
    (checkingOf x).places[i - 1]! = nats (x.places.val[i - 1]!).val := by
  have lp : x.places.val.length = g.n := by simpa [checkingOf] using hx.2.1.1
  simp [checkingOf, show i - 1 < x.places.val.length by omega]
/-- What the invariant gives on a dealing that passed. -/
theorem passed (hg : g.Ok) {x : coordinator.Checking} (hx : (checkingOf x).Ok g) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ g.n)
    (h : (x.places.val[i - 1]!).val ≠ []) : let p := (x.places.val[i - 1]!).val; let sh := shapeOf x.opened.shape
    i - 1 < x.replies.val.length ∧ p.length = g.n + 1 ∧ (x.replies.val[i - 1]!).val.length = (p[g.n]!).val ∧
      (p[0]!).val = bodyAt g sh (sh.lots g) ∧ (∀ l m, l ≤ m → m ≤ g.n → (p[l]!).val ≤ (p[m]!).val) ∧
      (∀ l ≤ g.n, (p[l]!).val ≤ 2 ^ 28 + 2 ^ 26 * l) ∧ ∀ l, 1 ≤ l → l ≤ g.n → (p[l]!).val = (p[l - 1]!).val ∨
        (checkingOf x).opened.keys[l - 1]! ≠ [] ∧ (p[l]!).val = (p[l - 1]!).val + parcelLen g sh i l := by
  intro p sh
  obtain ⟨h1, h2, h3, h4⟩ := hx.2.2 i (mem_upto.2 ⟨i1, i2⟩) (by rw [places_get hx i1 i2]; simpa [nats] using h)
  simp only [places_get hx i1 i2, nats_get, nats_length] at h1 h2 h3 h4
  have st : ∀ l, 1 ≤ l → l ≤ g.n → (p[l]!).val = (p[l - 1]!).val ∨
      (checkingOf x).opened.keys[l - 1]! ≠ [] ∧ (p[l]!).val = (p[l - 1]!).val + parcelLen g sh i l :=
    fun l a b => (h4 l (mem_upto.2 ⟨a, b⟩)).imp id (·.2)
  have mono : ∀ l m, l ≤ m → m ≤ g.n → (p[l]!).val ≤ (p[m]!).val := fun l m a => by
    induction a with
    | refl => exact fun _ => le_rfl
    | @step m _ ih =>
      intro b
      refine (ih (by omega)).trans ?_
      rcases st (m + 1) (by omega) b with e | ⟨-, e⟩ <;> rw [e, Nat.add_sub_cancel]
      exact Nat.le_add_right ..
  refine ⟨?_, h1, by rw [← bytes_length, ← owned_get]; exact h3, h2, mono, fun l => ?_, st⟩
  · by_contra c
    rw [show (checkingOf x).replies[i - 1]! = [] from owned_out (by omega)] at h3
    have := (h2.symm.trans_le (mono 0 _ (Nat.zero_le _) le_rfl)).trans_eq h3.symm
    simp only [bodyAt, cmsAt, List.length_nil] at this
    omega
  · induction l with
    | zero => exact fun _ => h2 ▸ ((bodyAt_facts hg hx.1.1).2.2.2.2.2 _ le_rfl).2
    | succ l ih =>
      intro b
      have := ih (by omega)
      have : parcelLen g sh i (l + 1) ≤ 2 ^ 26 := (shownLen_le hg hx.1.1 i (l + 1)).2.2.1
      rcases st (l + 1) (by omega) b with e | ⟨-, e⟩ <;> rw [e, Nat.add_sub_cancel] <;> omega

theorem holds_iff {x : coordinator.Checking} (hx : (checkingOf x).Ok g) {i l : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ g.n) :
    (checkingOf x).Holds i l ↔ ((x.places.val[i - 1]!).val[l - 1]!).val < ((x.places.val[i - 1]!).val[l]!).val := by
  rw [Checking.Holds, places_get hx i1 i2, nats_get, nats_get]
theorem slot_lt {n i l : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) (l1 : 1 ≤ l) (l2 : l ≤ n) : n * (i - 1) + l - 1 < n * n := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have := Nat.mul_le_mul_left n i2
  rw [Nat.mul_succ] at this
  rw [Nat.add_sub_cancel]; omega
/-- The place of a parcel that came apart lies in the table. -/
theorem slot_spec (hg : g.Ok) {x : coordinator.Checking} (hx : (checkingOf x).Ok g) (n i l j : Usize) (hn : n.val = g.n)
    (hj : j.val = i.val - 1) (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.n) (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) :
    ∃ a b c : Usize, (n * j : Result Usize) = ok a ∧ (a + l : Result Usize) = ok b ∧ (b - 1#usize : Result Usize) = ok c ∧
      c.val = (checkingOf x).slot i.val l.val ∧ (checkingOf x).slot i.val l.val < x.apart.val.length := by
  obtain ⟨-, s2, -⟩ := group_sizes hg
  have big := usize_big
  have la : x.apart.val.length = g.n * g.n := by simpa [checkingOf, owned] using hx.2.1.2.2.1
  have lt := slot_lt i1 i2 l1 l2
  have sq : g.n * g.n ≤ 128 * 128 := Nat.mul_le_mul s2 s2
  obtain ⟨a, ea, ha⟩ := times n g.n j (by rw [hj]; omega) hn
  rw [hj] at ha
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (uadd a l (by omega))
  obtain ⟨c, ec, hc⟩ := less b (k := g.n * (i.val - 1) + l.val - 1) (by omega)
  have e : (checkingOf x).slot i.val l.val = g.n * (i.val - 1) + l.val - 1 := by rw [Checking.slot, hx.2.1.1]
  exact ⟨a, b, c, ea, eb, ec, hc.trans e.symm, by omega⟩
theorem shows_any (hg : g.Ok) (x : coordinator.Checking) (hx : (checkingOf x).Ok g) (i l : Usize) :
    coordinator.Checking.shows x i l ⦃ b =>
      b = true ↔ i.val ∈ g.parties ∧ l.val ∈ g.parties ∧ (checkingOf x).Shows i.val l.val ⦄ := by
  have lp : x.places.val.length = g.n := by simpa [checkingOf] using hx.2.1.1
  have off : ∀ {P : Prop}, ¬ P → (ok false : Result Bool) ⦃ b => b = true ↔ P ⦄ := fun n =>
    (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd c n⟩
  unfold coordinator.Checking.shows
  dsimp only
  split
  · exact off fun c => by have := mem_upto.1 c.1; scalar_tac
  split
  · exact off fun c => by have := mem_upto.1 c.1; scalar_tac
  split
  · exact off fun c => by have := mem_upto.1 c.2.1; scalar_tac
  have i1 : 1 ≤ i.val := by scalar_tac
  have i2 : i.val ≤ g.n := by scalar_tac
  have l1 : 1 ≤ l.val := by scalar_tac
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨m, em, hm⟩ := less l (k := l.val - 1) (by omega)
  simp only [ej, em, bind_tc_ok, vget x.places hj (by omega)]
  split
  · refine off fun c => ?_
    have := (passed hg hx i1 i2 fun z => c.2.2.1 (by rw [places_get hx i1 i2, z]; rfl)).2.1
    have := mem_upto.1 c.2.1
    scalar_tac
  have ll : l.val < (x.places.val[i.val - 1]!).val.length := by scalar_tac
  have ne : (x.places.val[i.val - 1]!).val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have l2 : l.val ≤ g.n := by have := (passed hg hx i1 i2 ne).2.1; omega
  have ne' : (checkingOf x).places[i.val - 1]! ≠ [] := by rw [places_get hx i1 i2]; simpa [nats] using ne
  simp only [vget (x.places.val[i.val - 1]!) rfl ll, vget (x.places.val[i.val - 1]!) hm (by omega), bind_tc_ok]
  split
  · exact (spec_ok _).2 ⟨fun _ => ⟨mem_upto.2 ⟨i1, i2⟩, mem_upto.2 ⟨l1, l2⟩, ne', .inl ((holds_iff hx i1 i2).2 (by scalar_tac))⟩,
      fun _ => rfl⟩
  have nh : ¬ (checkingOf x).Holds i.val l.val := fun c => by have := (holds_iff hx i1 i2).1 c; scalar_tac
  obtain ⟨a, b, c, ea, eb, ec, hc, lc⟩ := slot_spec hg hx (alloc.vec.Vec.len x.places) i l j (by scalar_tac) hj i1 i2 l1 l2
  simp only [ea, eb, ec, bind_tc_ok, vget x.apart hc lc, vempty]
  have ap : (checkingOf x).apart[(checkingOf x).slot i.val l.val]! = bytes (x.apart.val[(checkingOf x).slot i.val l.val]!).val :=
    owned_get ..
  refine (spec_ok _).2 ?_
  simp only [decide_eq_true_eq]
  exact ⟨fun c => ⟨mem_upto.2 ⟨i1, i2⟩, mem_upto.2 ⟨l1, l2⟩, ne', .inr fun z => c (bytes_eq_nil.1 (ap.symm.trans z))⟩,
    fun c z => c.2.2.2.elim nh fun y => y (ap.trans (bytes_eq_nil.2 z))⟩
theorem shows_spec (hg : g.Ok) (x : coordinator.Checking) (hx : (checkingOf x).Ok g) (i l : Usize) (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.n)
    (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) :
    coordinator.Checking.shows x i l ⦃ b => b = true ↔ (checkingOf x).Shows i.val l.val ⦄ :=
  spec_mono (shows_any hg x hx i l) fun _ h =>
    h.trans ((and_iff_right (mem_upto.2 ⟨i1, i2⟩)).trans (and_iff_right (mem_upto.2 ⟨l1, l2⟩)))

/-- The dealing behind a parcel at hand, and the keys of its receiver. -/
theorem shown_front (hg : g.Ok) {x : coordinator.Checking} (hx : (checkingOf x).Ok g) {i l : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ g.n)
    (l1 : 1 ≤ l) (l2 : l ≤ g.n) (h : (checkingOf x).Shows i l) :
    i - 1 < x.replies.val.length ∧ bodyAt g (shapeOf x.opened.shape) 0 ≤ (x.replies.val[i - 1]!).val.length ∧
      (x.opened.keys.val[l - 1]!).val.length = 64 * g.n := by
  obtain ⟨p1, p2, p3, p4, p5, -, p7⟩ := passed hg hx i1 i2 fun z => h.1 (by rw [places_get hx i1 i2, z]; rfl)
  have d1 := ((bodyAt_facts hg hx.1.1).2.2.2.2.2 _ le_rfl).1
  refine ⟨p1, p3 ▸ (d1.trans_eq p4.symm).trans (p5 0 _ (Nat.zero_le _) le_rfl), key_length hx.1 l1 l2 (h.2.elim (fun c => ?_) fun c => ?_)⟩
  · have := (holds_iff hx i1 i2).1 c
    exact ((p7 l l1 l2).resolve_left (by omega)).1
  · exact (hx.2.1.2.2.2 i (mem_upto.2 ⟨i1, i2⟩) l (mem_upto.2 ⟨l1, l2⟩) c).2.1
theorem co_parcel_spec (hg : g.Ok) (x : coordinator.Checking) (hx : (checkingOf x).Ok g) (i l : Usize) (i1 : 1 ≤ i.val)
    (i2 : i.val ≤ g.n) (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) (h : (checkingOf x).Shows i.val l.val) :
    coordinator.Checking.parcel x i l ⦃ s =>
      bytes s.val = (checkingOf x).parcel i.val l.val ∧ 1568 ≤ s.val.length ∧ s.val.length ≤ 2 ^ 26 ⦄ := by
  have lp : x.places.val.length = g.n := by simpa [checkingOf] using hx.2.1.1
  obtain ⟨p1, p2, p3, p4, p5, -, p7⟩ := passed hg hx i1 i2 fun z => h.1 (by rw [places_get hx i1 i2, z]; rfl)
  obtain ⟨-, b2, b3, -⟩ := shownLen_le hg hx.1.1 i.val l.val
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨m, em, hm⟩ := less l (k := l.val - 1) (by omega)
  unfold coordinator.Checking.parcel Checking.parcel
  simp only [ej, em, bind_tc_ok, vget x.places hj (by omega), vget (x.places.val[i.val - 1]!) hm (by omega),
    vget (x.places.val[i.val - 1]!) rfl (show l.val < _ by omega)]
  split
  · have lt : ((x.places.val[i.val - 1]!).val[l.val - 1]!).val < ((x.places.val[i.val - 1]!).val[l.val]!).val := by scalar_tac
    obtain ⟨-, d8⟩ := (p7 _ l1 l2).resolve_left (by omega)
    rw [if_pos ((holds_iff hx i1 i2).2 lt)]
    simp only [vget x.replies hj p1, bind_tc_ok]
    refine spec_mono (vrange _ _ _ _ (Nat.add_sub_cancel' lt.le).symm (p3 ▸ p5 _ _ l2 le_rfl)) fun s hs => ⟨?_, ?_, ?_⟩
    · rw [hs.1, between, places_get hx i1 i2, nats_get, nats_get, bytes_cut, ← owned_get]; rfl
    · rw [hs.2, d8, Nat.add_sub_cancel_left]; exact b2
    · rw [hs.2, d8, Nat.add_sub_cancel_left]; exact b3
  have nh : ¬ (checkingOf x).Holds i.val l.val := fun c => by have := (holds_iff hx i1 i2).1 c; scalar_tac
  obtain ⟨a, b, c, ea, eb, ec, hc, lc⟩ := slot_spec hg hx (alloc.vec.Vec.len x.places) i l j (by scalar_tac) hj i1 i2 l1 l2
  simp only [ea, eb, ec, bind_tc_ok, vget x.apart hc lc]
  have ap : (checkingOf x).apart[(checkingOf x).slot i.val l.val]! = bytes (x.apart.val[(checkingOf x).slot i.val l.val]!).val :=
    owned_get ..
  have len := (hx.2.1.2.2.2 _ (mem_upto.2 ⟨i1, i2⟩) _ (mem_upto.2 ⟨l1, l2⟩) (h.2.resolve_left nh)).2.2
  rw [ap, bytes_length] at len
  rw [if_neg nh]
  exact (spec_ok _).2 ⟨by rw [deref_val, ap], by rw [deref_val, len]; exact b2, by rw [deref_val, len]; exact b3⟩
theorem checking_new_spec (h : GroupIs grp g) (x : coordinator.Opened) (vs : alloc.vec.Vec (alloc.vec.Vec U8))
    (pl : alloc.vec.Vec (alloc.vec.Vec Usize)) : coordinator.Checking.new grp x vs pl ⦃ y => ∃ ap ou, y = ⟨x, vs, pl, ap, ou⟩ ∧
      owned ap.val = .replicate (g.n * g.n) [] ∧ ou.val = .replicate g.n false ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  have sq : g.n * g.n ≤ 128 * 128 := Nat.mul_le_mul s2 s2
  obtain ⟨a, ea, ha⟩ := times grp.n g.n grp.n (by rw [hn]; omega) hn
  unfold coordinator.Checking.new
  simp only [ea, bind_tc_ok]
  apply spec_bind (vfill _ _ a (vec_clone _))
  intro ap hap
  apply spec_bind (vfill _ _ grp.n rfl)
  intro ou hou
  exact (spec_ok _).2 ⟨ap, ou, rfl, by rw [hap, ha, hn]; simp [owned], by rw [hou, hn]⟩
theorem none_apart {x : Checking} {n k : ℕ} (h : x.apart = .replicate n []) : x.apart[k]! = [] := by
  rw [h]
  by_cases c : k < n
  · rw [getElem!_pos _ k (by simpa using c)]; simp
  · rw [getElem!_neg _ k (by simpa using c)]; rfl

theorem shown_spec (h : GroupIs grp g) (hw : Wide) (x : coordinator.Checking) (hx : (checkingOf x).Ok g) (l : Usize)
    (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) : coordinator.Checking.shown x grp l ⦃ r => let y := checkingOf x
      bytes r.val = (g.parties.map fun i => if y.Shows i l.val then 1 else 0) ++ g.parties.flatMap fun i =>
        if y.Shows i l.val then y.replies[i - 1]!.take (bodyAt g y.opened.shape 0) ++ y.parcel i l.val else [] ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have w : 2 ^ 62 ≤ Usize.max := hw
  have hf : (shapeOf x.opened.shape).Fits g := hx.1.1
  have lp : x.places.val.length = g.n := by simpa [checkingOf] using hx.2.1.1
  have b0 := ((bodyAt_facts h.ok hf).2.2.2.2.2 0 (Nat.zero_le _)).2
  obtain ⟨e, ee, he⟩ := more grp.n (by omega)
  unfold coordinator.Checking.shown coordinator.Checking.shown_loop0 coordinator.Checking.shown_loop1
  simp only [ee, bind_tc_ok]
  apply spec_bind (list_loop _ byte (fun i => if (checkingOf x).Shows i l.val then 1 else 0) 1#usize e g.n (by scalar_tac) ?_ ?_)
  rotate_left
  · intro i it it' o i1 i2 e' ho
    unfold coordinator.Checking.shown_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (shows_spec h.ok x hx i l (by simpa using i1) (by scalar_tac) l1 l2)
    intro b hb
    split
    · apply spec_bind (vpush o _ (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [if_pos (hb.1 ‹_›)]; rfl⟩
    · apply spec_bind (vpush o _ (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [if_neg fun c => ‹¬ _› (hb.2 c)]; rfl⟩
  · intro it it' o e'
    unfold coordinator.Checking.shown_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  intro fl hfl
  have lf : fl.val.length = g.n := by simpa using congrArg List.length hfl
  apply spec_bind (body_at_spec' h _ hf 0#usize (by simp))
  intro c hc
  replace hc : c.val = bodyAt g (shapeOf x.opened.shape) 0 := hc
  refine spec_mono (flat_loop _ _ (2 ^ 29) 1#usize e g.n fl (by scalar_tac) ?_ ?_) fun r hr => by
    rw [hr.1, show bytes fl.val = _ from hfl]; rfl
  · intro i it it' o i1 i2 e' ho
    have i1' : 1 ≤ i.val := by simpa using i1
    have i2' : i.val ≤ g.n := by scalar_tac
    obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
    unfold coordinator.Checking.shown_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (shows_spec h.ok x hx i l i1' i2' l1 l2)
    intro b hb
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun c => ‹¬ _› (hb.2 c), List.append_nil], by omega⟩
    obtain ⟨q1, q3, -⟩ := shown_front h.ok hx i1' i2' l1 l2 (hb.1 ‹_›)
    simp only [ej, bind_tc_ok, vget x.replies hj q1]
    apply spec_bind (vto _ c (by omega))
    rintro s ⟨hs, ls⟩
    apply spec_bind (vext o s (by omega))
    rintro o1 ⟨b1, n1⟩
    apply spec_bind (co_parcel_spec h.ok x hx i l i1' i2' l1 l2 (hb.1 ‹_›))
    rintro t ⟨ht, -, lt⟩
    apply spec_bind (vext o1 t (by omega))
    rintro o2 ⟨b2, n2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [if_pos (hb.1 ‹_›), b2, b1, ht, hs, bytes_take, hc, ← owned_get, List.append_assoc]; rfl
  · intro it it' o e'
    unfold coordinator.Checking.shown_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem co_check_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Opened) (vs : alloc.vec.Vec (alloc.vec.Vec U8))
    (on : bytes x.group.val = g.mark) (hx : (coOpenedOf x).Ok g) : coordinator.Opened.check x grp vs ⦃ r =>
      Keeps (x, vs) (fun y => (checkingOf y.1, owned y.2.val)) (fun y => (checkingOf y.1).Ok g) r
        (enough g ((coOpenedOf x).check O g (owned vs.val))) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have big := usize_big
  obtain ⟨e, ee, he⟩ := more grp.n (by omega)
  unfold coordinator.Opened.check coordinator.Opened.check_loop0 coordinator.Opened.check_loop1
  rw [on_yes U.group on, bind_tc_ok]
  simp only [ee, bind_tc_ok]
  apply spec_bind (list_loop _ (fun p : alloc.vec.Vec Usize => nats p.val)
    (fun i => (coOpenedOf x).cutUp O g i (owned vs.val)[i - 1]!) 1#usize e g.n (by scalar_tac) ?_ ?_)
  rotate_left
  · intro i it it' o i1 i2 e' ho
    have i1' : 1 ≤ i.val := by simpa using i1
    obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
    unfold coordinator.Opened.check_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej]
    split
    · simp only [vget vs hj (by scalar_tac), bind_tc_ok]
      apply spec_bind (cut_spec U x hx i _ i1' (by scalar_tac))
      intro y hy
      apply spec_bind (vpush o y (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [hy, deref_val, owned_get]⟩
    · apply spec_bind (vpush o _ (by omega))
      rintro o1 ⟨b1, -⟩
      refine (spec_ok _).2 ⟨_, _, rfl, b1, ?_⟩
      rw [owned_out (by scalar_tac)]
      refine (if_neg fun c => ?_).symm
      have := c.2.1
      rw [ends_get _ _ le_rfl] at this
      simp only [endAt, bodyAt, cmsAt, List.length_nil] at this
      omega
  · intro it it' o e'
    unfold coordinator.Opened.check_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  intro pl hp
  rw [show (1#usize).val = 1 from rfl] at hp
  apply spec_bind (passed_spec _)
  intro m hm
  apply spec_bind (quorum_spec U.group)
  intro k hk
  rw [deref_val, hp] at hm
  split
  · exact stops (if_pos (by show List.length _ < _; rw [← hk]; exact hm ▸ (by scalar_tac)))
  have few : ¬ m.val < g.quorum := by scalar_tac
  rw [show enough g _ = .ok _ from if_neg (hm ▸ few)]
  apply spec_bind (checking_new_spec U.group x vs pl)
  rintro _ ⟨ap, ou, rfl, hap, hou⟩
  have ey : checkingOf ⟨x, vs, pl, ap, ou⟩ = ((coOpenedOf x).check O g (owned vs.val)).1 := by
    simp only [checkingOf, hp, hap, hou]; rfl
  have good : (checkingOf ⟨x, vs, pl, ap, ou⟩).Ok g := by
    refine ⟨hx, ⟨by simp [checkingOf, hp], by simp [checkingOf, hou], by simp [checkingOf, hap],
      fun _ _ _ _ c => absurd (none_apart hap) c⟩, fun i hi c => ?_⟩
    simp only [checkingOf, hp, upto_get _ (mem_upto.1 hi).1 (mem_upto.1 hi).2] at c ⊢
    unfold Opened.cutUp at c ⊢
    dsimp only at c ⊢
    split at c
    · rename_i z
      rw [if_pos z]
      refine ⟨ends_length .., by rw [ends_get _ _ (Nat.zero_le _)]; simp [endAt], z.2.1, fun l hl => ?_⟩
      obtain ⟨l1, l2⟩ := mem_upto.1 hl
      obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      rw [ends_get _ _ l2, Nat.add_sub_cancel, ends_get _ _ (by omega), endAt_succ]
      split
      · exact .inr ⟨And.left ‹_›, And.right ‹_›, rfl⟩
      · exact .inl rfl
    · exact absurd rfl c
  apply spec_bind (list_loop _ (fun v : alloc.vec.Vec U8 => bytes v.val) _ 1#usize e g.n (by scalar_tac) ?_ ?_)
  · intro qs hq
    exact (spec_ok _).2 ⟨⟨congrArg _ (Prod.ext ey hq).symm, good⟩, nofun⟩
  · intro l it it' o l1 l2 e' ho
    unfold coordinator.Opened.check_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (shown_spec U.group U.wide ⟨x, vs, pl, ap, ou⟩ good l (by simpa using l1) (by scalar_tac))
    intro y hy
    apply spec_bind (vpush o y (by omega))
    rintro o1 ⟨b1, -⟩
    exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [hy, ey]; rfl⟩
  · intro it it' o e'
    unfold coordinator.Opened.check_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem convicts_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Checking) (hx : (checkingOf x).Ok g) (i l : Usize) (seed : A64)
    (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.n) (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) : coordinator.Checking.convicts x grp i l seed ⦃ b =>
      b = true ↔ (checkingOf x).Convicts O g i.val l.val (bytes seed.val) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have big := usize_big
  have hf : (shapeOf x.opened.shape).Fits g := hx.1.1
  have lp : x.places.val.length = g.n := by simpa [checkingOf] using hx.2.1.1
  have lk : x.opened.keys.val.length = g.n := by simpa [checkingOf, coOpenedOf] using hx.1.2.2.2.1
  obtain ⟨-, -, b3, b4, -⟩ := bodyAt_facts U.group.ok hf
  obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
  obtain ⟨m, em, hm⟩ := less l (k := l.val - 1) (by omega)
  obtain ⟨a, ea, ha⟩ := times 64#usize 64 j (by omega)
  unfold coordinator.Checking.convicts Checking.Convicts
  apply spec_bind (shows_spec U.group.ok x hx i l i1 i2 l1 l2)
  intro b hb
  split
  swap
  · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (hb.2 c.1) ‹_›⟩
  have sh := hb.1 ‹_›
  obtain ⟨q1, q3, q7⟩ := shown_front U.group.ok hx i1 i2 l1 l2 sh
  simp only [ej, em, ea, bind_tc_ok, vget x.replies hj q1, vget x.opened.keys hm (by omega)]
  apply spec_bind (U.runs.kemKey seed)
  rintro k ⟨hk, -⟩
  apply spec_bind (label_key_spec U.runs _)
  intro d hd
  apply spec_bind (digest_at_spec _ a d (by rw [deref_val]; omega))
  intro t ht
  rw [hd, deref_val, deref_val, hk, ha, hj, ← owned_get] at ht
  split
  swap
  · exact (spec_ok _).2 ⟨fun c => by simp at c, fun c => absurd (ht.2 c.2.1) ‹_›⟩
  apply spec_bind (header_len_spec U.group)
  intro n hn
  apply spec_bind (vto _ n (by omega))
  rintro hd' ⟨hh, lh⟩
  apply spec_bind (co_parcel_spec U.group.ok x hx i l i1 i2 l1 l2 sh)
  rintro pc ⟨hp, lpc, -⟩
  apply spec_bind (secret_of_spec U.runs seed pc (by omega))
  intro s hs
  apply spec_bind (receive_spec U _ hf _ i l hd' pc s i2 l2 (by omega) (by omega))
  intro r hr
  rw [hs, hp, hh, bytes_take, hn, ← owned_get] at hr
  refine spec_mono (core.result.Result.is_err_spec r) fun z hz => ?_
  rcases r with v | e
  · exact ⟨fun c => by simp [hz] at c, fun c => absurd (congrArg Except.toBool hr.1) c.2.2⟩
  · exact ⟨fun _ => ⟨sh, ht.1 ‹_›, fun c => by
      have := (congrArg Except.toBool hr).symm.trans c; simp [Except.toBool] at this⟩, fun _ => by simp [hz]⟩

end Refine.RangeKeys
