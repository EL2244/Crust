import Refine.Freshet.Proof.Lock.Ballots
/-! # One test of a set of rows, and the sets that are tested -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust freshet Spec Classical
open Refine.RangeKeys (fq Red Wide Gives A64 eq_ok vget sget vempty vpush vmut less more times party_loop upto_succ srange sto vrange
  bytes_cut list_ext!)
open Refine.RangeKeys.Spec (cut lagrange points)
open Refine.QuorumLock (Elem elem Reduced AllReduced Flags get_set get_repeat get_mem count size_spec)
variable {O : Oracles} {s : Setting} {x : setting.Setting}

theorem count_eq {w : Flags} {p : ℕ → Bool} : ∀ n, (∀ k < n, w.val[k]! = true ↔ p (k + 1) = true) →
    count n w = ((List.range' 1 n).filter p).length
  | 0, _ => rfl
  | n + 1, h => by
    rw [upto_succ, List.filter_append, List.length_append, ← count_eq n fun k hk => h k (by omega), count, Finset.sum_range_succ,
      ← count]
    simp only [h n (by omega), List.filter_singleton]
    cases p (n + 1) <;> simp

theorem members_spec (w : Flags) (n : Usize) (hn : n.val ≤ 128) :
    lock.members w n ⦃ r => nats r.val = (List.range' 1 n.val).filter (w.val[· - 1]!) ⦄ := by
  unfold lock.members lock.members_loop
  have := usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => nats v.val = (List.range' 1 k).filter (w.val[· - 1]!)) _ _ _ _ (by simp)
    rfl ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length ≤ i.val := by
      rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [lock.members_loop.body, e, bind_tc_ok, uncurry_apply_pair, flag_get rfl (show i.val < 200 by omega), upto_succ,
      List.filter_append, ← hv]
    split
    · have := word_of i (by omega)
      simp only [lift, bind_tc_ok]
      step as ⟨u, hu⟩
      refine spec_bind (vpush v u (by omega)) fun v' ⟨h', _⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp_all [nats]
    · exact (spec_ok _).2 ⟨_, rfl, by simp_all⟩
  · intro it it' v e hv
    simp only [lock.members_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hv⟩

theorem firstOf_concat (p : ℕ → Prop) (n : ℕ) (l : List ℕ) (i : ℕ) : firstOf p n (l ++ [i]) =
    if (firstOf p n l).length < n ∧ p i ∧ i ∉ firstOf p n l then firstOf p n l ++ [i] else firstOf p n l := by
  simp only [firstOf, List.foldl_concat]; congr
theorem firstOf_holds (p : ℕ → Prop) (n : ℕ) (l : List ℕ) : (firstOf p n l).Nodup ∧ ∀ i ∈ firstOf p n l, p i := by
  induction l using List.reverseRecOn with
  | nil => simp [firstOf]
  | append_singleton l i ih =>
    rw [firstOf_concat]
    split
    · rename_i c
      refine ⟨List.Nodup.append ih.1 (by simp) (by simpa using c.2.2), fun j hj => ?_⟩
      rcases List.mem_append.1 hj with a | a
      exacts [ih.2 j a, List.mem_singleton.1 a ▸ c.2.1]
    · exact ih

variable [Lock]
theorem leading_spec (h : SettingIs x s) {y : lock.Tally} (hy : TallyGood O s y) (order : Slice Usize) :
    y.leading x order ⦃ r => nats r.val = firstOf (tallyOf y).Has s.t (nats order.val) ⦄ := by
  unfold lock.Tally.leading lock.Tally.leading_loop
  have := usize_big; have := h.most; have := h.t; have := h.ok.sizes
  refine index_loop _ (fun k (v : Flags × alloc.vec.Vec U32) => nats v.2.val = firstOf (tallyOf y).Has s.t ((nats order.val).take k) ∧
    ∀ j, v.1.val[j]! = true ↔ j + 1 ∈ nats v.2.val) _ _ _ _ (by simp) ⟨rfl, fun j => by simp only [flag_none]; simp [nats]⟩ ?_ ?_
  · rintro k it it' ⟨seen, v⟩ hk e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hk' : k.val < order.val.length := by simpa using hk
    have ht : (nats order.val).take (k.val + 1) = (nats order.val).take k.val ++ [order.val[k.val]!.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk')]; simp [nats, hk']
    simp only [lock.Tally.leading_loop.body, e, bind_tc_ok, uncurry_apply_pair, sget order rfl hk', has_spec h hy, ht, firstOf_concat,
      ← h1, nats_length]
    generalize order.val[k.val]! = i
    split
    · split
      · rename_i c a
        rw [decide_eq_true_eq] at a
        have := has_mem hy.sound a
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        obtain ⟨j, ej, hj⟩ := less i hm
        simp only [ej, bind_tc_ok, flag_get hj (show m < 200 by omega), flag_put hj (show m < 200 by omega), lift, h2, ← hm]
        split
        · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by simp_all)], h2⟩
        · refine spec_bind (vpush v _ (by scalar_tac)) fun v' ⟨h', _⟩ => (spec_ok _).2 ⟨_, rfl, ?_, fun l => ?_⟩
          · rw [if_pos ⟨by scalar_tac, a, ‹_›⟩, h', nats_append, ← word_of i (by omega)]; rfl
          · rw [flag_set _ hj (by omega), h', nats_append, List.mem_append, ← h2]
            simp only [nats, List.map_singleton, List.mem_singleton, word_of i (by omega), hm]
            split <;> simp_all
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by simp_all)], h2⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun a => by scalar_tac], h2⟩
  · rintro it it' ⟨seen, v⟩ e ⟨h1, -⟩
    simp only [lock.Tally.leading_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1⟩

omit [Lock] in
theorem reduced_of_get {l : List Elem} (h : ∀ i < l.length, Reduced l[i]!) : ∀ a ∈ l, Reduced a := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simpa [hi] using h i hi

theorem add_row_spec {y : lock.Tally} (hy : Sound s y.ballots.val) (sum : Slice Elem) (j w : U32) (hj : j.val ∈ s.parties)
    (hs : AllReduced sum.val (s.f + 1)) (hw : w.val < q) : y.add_row sum j w ⦃ r => AllReduced r.val (s.f + 1) ∧ ∀ e < s.f + 1,
      elem U r.val[e]! = elem U sum.val[e]! + (((tallyOf y).ballot j.val).map (·.row[e]!)).getD 0 * (w.val : F) ⦄ := by
  unfold lock.Tally.add_row lock.Tally.add_row_loop
  rw [mem_parties] at hj
  have hl := hy.length
  obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
  obtain ⟨i, ei, hi⟩ := less (UScalar.cast .Usize j) (k := k) (by scalar_tac)
  simp only [lift, bind_tc_ok, ei, vget y.ballots hi (show k < _ by omega), hk, ballot_succ]
  cases eb : y.ballots.val[k]! with
  | none => simpa using hs
  | some b =>
    obtain ⟨-, ⟨b1, b2⟩, -⟩ := hy.at eb
    refine spec_mono (Refine.RangeKeys.rewrite_loop _
      (fun e v => Reduced v ∧ elem U v = elem U b.row.val[e]! * w.val + elem U sum.val[e]!) sum ?_ ?_) fun r ⟨h1, h2⟩ => ?_
    · intro e it it' z he en hz ez
      have := hs.1
      simp only [lock.Tally.add_row_loop.body, en, bind_tc_ok, uncurry_apply_pair, vget b.row rfl (show e.val < _ by omega),
        sget z rfl (show e.val < _ by omega), ez]
      refine spec_bind (Refine.QuorumLock.scale_add_spec Lock.root _ w _ (b2 _ (get_mem (by omega))) hw (hs.2 _ (get_mem he)))
        fun a ha => ?_
      step as ⟨z', hz'⟩
      exact ⟨a, z', ha.1, ha.2, by simp [hz'], rfl⟩
    · intro it it' z en
      simp [lock.Tally.add_row_loop.body, en]
    · refine ⟨⟨h1.trans hs.1, reduced_of_get fun e he => (h2 e (h1 ▸ he)).1⟩, fun e he => ?_⟩
      rw [(h2 e (hs.1 ▸ he)).2, add_comm, Option.map_some, Option.map_some, Option.getD_some, ballotOf, elems_get _ (by omega)]

/-- The tally after a test of the rows of J. -/
def tried (O : Oracles) (s : Setting) (y : Tally) (J : List ℕ) : Tally :=
  { y with opened := if y.Keeps O s J then y.guess s J else [], tests := y.tests + 1 }

theorem test_spec [X : Ext] (W : Under X O x s) {y : lock.Tally} (hy : TallyGood O s y) (ho : y.opened.val = []) (P : Slice U32)
    (hn : (nats P.val).Nodup) (hP : nats P.val ⊆ s.parties) (ht : y.tests.val < 2 ^ 62) :
    y.test x P ⦃ z => tallyOf z = tried O s (tallyOf y) (nats P.val) ∧ TallyGood O s z ∧ z.lock = y.lock ⦄ := by
  unfold lock.Tally.test lock.Tally.test_loop0 lock.Tally.test_loop1
  have h := W.setting
  have := usize_big; have := h.most; have := h.t; have := h.n; have := h.f; have := h.ok.sizes
  have wide : 2 ^ 62 ≤ Usize.max := W.wide
  refine spec_bind (weights_spec h P 0#u32 hn hP (by decide)) fun w ⟨w1, w2, w3⟩ => ?_
  step as ⟨m, hm⟩
  refine spec_bind (Refine.RangeKeys.vfill _ _ m (elem_clone _)) fun p0 hp0 => ?_
  rw [show m.val = s.f + 1 by omega] at hp0
  refine spec_bind (index_loop _ (fun k (p : alloc.vec.Vec Elem) => AllReduced p.val (s.f + 1) ∧ ∀ e < s.f + 1, elem U p.val[e]! =
      ∑ b ∈ Finset.range k, (((tallyOf y).ballot P.val[b]!.val).map (·.row[e]!)).getD 0 * (w.val[b]!.val : F))
    (fun p => AllReduced p.val (s.f + 1) ∧ elems p.val = (tallyOf y).guess s (nats P.val)) _ _ _ (by simp) ?_ ?_ ?_)
    fun p ⟨p1, p2⟩ => ?_
  · refine ⟨⟨by simp [hp0], fun a ha => List.eq_of_mem_replicate (hp0 ▸ ha) ▸ Refine.QuorumLock.zero_reduced⟩, fun e he => ?_⟩
    simp [hp0, he, Refine.QuorumLock.elem_zero]
  · intro j it it' p hj e ⟨h1, h2⟩
    have hj' : j.val < P.val.length := by simpa using hj
    simp only [lock.Tally.test_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, sget P rfl hj',
      vget w rfl (show j.val < _ by omega)]
    refine spec_bind (add_row_spec hy.sound _ _ _ (hP (List.mem_map_of_mem (get_mem hj'))) h1 (w1.get _)) fun r ⟨r1, r2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, r1, fun e he => ?_⟩
    rw [Finset.sum_range_succ, ← h2 e he]
    exact r2 e he
  · intro it it' p e ⟨h1, h2⟩
    simp only [lock.Tally.test_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h1, list_ext! (by simp [Tally.guess, h1.1]) fun e he => ?_⟩
    rw [elems_length] at he
    rw [elems_get _ he, h2 e (h1.1 ▸ he), Tally.guess, Refine.RangeKeys.range_map_get _ (h1.1 ▸ he), carry,
      show (0 : Fq) = ((0#u32).val : ℕ) by simp, ← w3, Refine.RangeKeys.fq_length, w2]
    refine Finset.sum_congr (by simp) fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [Refine.RangeKeys.fq_get, Refine.RangeKeys.val_cast (w1.get _)]
    simp [nats, hb]
  step as ⟨n1, hn1⟩
  refine spec_bind (party_loop _ (fun k (a : Flags) => ∀ j < k, a.val[j]! = true ↔ (tallyOf y).Passes O (j + 1) (elems p.val))
    (fun a => ∀ j < s.n, a.val[j]! = true ↔ (tallyOf y).Passes O (j + 1) (elems p.val)) s.n _ _ (by omega) (fun _ h => by omega) ?_ ?_)
    fun a ha => ?_
  · intro i k it it' a hi hk e ha
    obtain ⟨j, ej, hj⟩ := less i hi
    simp only [lock.Tally.test_loop1.body, e, bind_tc_ok, uncurry_apply_pair, ej, flag_put hj (show k < 200 by omega),
      passes_spec W hy.sound hi hk p.deref (by simpa using p1.2), deref_val, spec_ok]
    refine ⟨_, rfl, fun l hl => ?_⟩
    rw [flag_set _ hj (by omega)]
    split
    · subst l; exact decide_eq_true_iff
    · exact ha l (by omega)
  · intro it it' a e ha
    simp only [lock.Tally.test_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ha⟩
  step as ⟨t1, ht1⟩
  refine spec_bind (size_spec a x.n (by omega)) fun c hc => ?_
  rw [h.n, count_eq (p := fun i => decide ((tallyOf y).Passes O i (elems p.val))) _ (by simpa using ha)] at hc
  have keeps : c ≥ x.t ↔ (tallyOf y).Keeps O s (nats P.val) := by
    rw [Tally.Keeps, ← p2, Setting.parties, ← hc]; scalar_tac
  have ne : p.val ≠ [] := fun e => by simpa [e] using p1.1
  split
  · rename_i c'
    have fit : ∀ i, (tallyOf { y with opened := p, fits := a, judged := y.present, tests := t1 }).Fits O i ↔
        (tallyOf y).Passes O i (elems p.val) := fun i => and_iff_right fun e => ne ((opened_nil _).1 e)
    refine (spec_ok _).2 ⟨?_, ⟨hy.length, hy.ballots, hy.present, hy.compared, hy.rows, hy.rejects, .inr ⟨p1, ?_⟩, fun i hi => ?_,
      fun i hi b => ⟨ne, (hy.present i hi).1 b⟩⟩, rfl⟩
    · rw [tried, if_pos (keeps.1 c'), ← p2]; simp only [tallyOf, ht1]
    · simp only [fit, p2]; exact keeps.1 c'
    · rw [fit, ha i hi]
      exact ⟨fun b => ⟨(hy.present i hi).2 b.has, b⟩, fun b => b.2⟩
  · rename_i c'
    refine (spec_ok _).2 ⟨?_, ⟨hy.length, hy.ballots, hy.present, hy.compared, hy.rows, hy.rejects, hy.opened, hy.fits, hy.judged⟩, rfl⟩
    rw [tried, if_neg (mt keeps.2 c')]; simp only [tallyOf, ht1, ho]; rfl

end Refine.Freshet
