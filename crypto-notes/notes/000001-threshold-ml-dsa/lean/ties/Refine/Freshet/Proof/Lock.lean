import Refine.Freshet.Proof.Lock.Compare
import Refine.QuorumLock.Proof.Choice
/-! # The search, and the gathering of notarize votes -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust freshet Spec Classical
open Refine.RangeKeys (fq Red Wide Gives A64 eq_ok vget sget vempty vpush vmut less more times party_loop upto_succ srange sto vrange
  bytes_cut list_ext!)
open Refine.RangeKeys.Spec (cut lagrange points)
open Refine.QuorumLock (Elem elem Reduced AllReduced Flags get_set get_repeat get_mem Graph turns trim size_spec plan_spec)
variable {O : Oracles} {s : Setting} {x : setting.Setting}

variable [Lock]
theorem search_spec [X : Ext] (W : Under X O x s) {y : lock.Tally} (hy : TallyGood O s y) (ho : y.opened.val = [])
    (hp : s.t ≤ ((tallyOf y).present s).length) (ht : y.tests.val ≤ 2 ^ 61) :
    y.search x ⦃ z => tallyOf z = (tallyOf y).search O s ∧ TallyGood O s z ∧ z.lock = y.lock ⦄ := by
  unfold lock.Tally.search lock.Tally.search_loop
  have h := W.setting
  have := usize_big; have := h.most; have := h.t; have := h.n; have := h.f; have := h.ok.sizes
  refine spec_bind (compare_all_spec W hy) ?_
  rintro _ ⟨v, c, rfl, hc, hv⟩
  have ec : (tallyOf { y with rejects := v, compared := c }).compared = (tallyOf y).present s := by
    simp only [tallyOf, hy.length]
    refine List.filter_congr fun i hi => ?_
    rw [Refine.RangeKeys.mem_upto] at hi
    rw [Bool.eq_iff_iff, hc _ (by omega), decide_eq_true_eq, show i - 1 + 1 = i by omega]; rfl
  have has : ∀ i, i ∈ (tallyOf y).present s ↔ (tallyOf y).Has i := fun i => by
    rw [Tally.present, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp fun a => mem_parties.2 (has_mem hy.sound a)
  have good : TallyGood O s { y with rejects := v, compared := c } := by
    refine ⟨hy.length, hy.ballots, hy.present, fun i hi => (has i).1 (ec ▸ hi), ?_, fun i r hr j hj => ?_, hy.opened, hy.fits,
      hy.judged⟩
    · rw [ec, if_neg fun e => by rw [e] at hp; simp at hp; omega]; exact hv.1
    · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
      have := hv.2 i (hv.1 ▸ hi) j hj
      rw [getElem!_pos v.val i hi] at this
      rw [this, ec, has, has]
      exact ⟨fun b => ⟨b.2.has.1, b.2.has.2, b.2⟩, fun b => ⟨trivial, b.2.2⟩⟩
  have G : Graph v.deref s.n fun i j : Fin s.n => (tallyOf y).Refuses O (i + 1) (j + 1) :=
    ⟨by simpa using hv.1, by omega, fun i j => by rw [deref_val, hv.2 i i.isLt j j.isLt]; simp⟩
  step as ⟨a, ha⟩
  step as ⟨ρ, hρ⟩
  refine spec_bind (plan_spec G y.present x.t ρ (by omega)) fun sets ⟨hs, hl⟩ => ?_
  have plan : (tallyOf y).plan O s = sets.val.map fun w => (List.range' 1 s.n).filter (w.val[· - 1]!) := by
    rw [h.t, show ρ.val = s.f / 2 + 1 by omega, show Refine.QuorumLock.members s.n y.present =
      Finset.univ.filter fun i : Fin s.n => (tallyOf y).Has (i + 1) from
        Finset.filter_congr fun i _ => hy.present i i.isLt] at hs
    simp only [Tally.plan]
    rw [← hs, List.map_map]
    refine List.map_congr_left fun w _ => List.filter_congr fun i hi => ?_
    rw [mem_parties] at hi
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp only [Refine.QuorumLock.mem_members]
    exact ⟨fun ⟨j, a, b⟩ => by rwa [← b], fun a => ⟨⟨i - 1, by omega⟩, a, by dsimp only; omega⟩⟩
  have len : ((tallyOf y).plan O s).length = sets.val.length := by rw [plan, List.length_map]
  refine loop.spec_decr_nat (fun r => sets.val.length - r.2.val) (fun r => TallyGood O s r.1 ∧ r.1.lock = y.lock ∧
    ((r.2.val ≤ ((tallyOf y).plan O s).findIdx ((tallyOf y).Keeps O s) ∧
      tallyOf r.1 = { tallyOf y with compared := (tallyOf y).present s, tests := y.tests.val + r.2.val }) ∨
    (r.1.opened.val ≠ [] ∧ tallyOf r.1 = (tallyOf y).search O s))) _ _ _ ?_ ⟨good, rfl, .inl ⟨by simp, by rw [← ec]; rfl⟩⟩
  rintro ⟨z, k⟩ ⟨g, l, e⟩
  dsimp only at g l e
  have top := List.findIdx_le_length (xs := (tallyOf y).plan O s) (p := fun J => (tallyOf y).Keeps O s J)
  simp only [lock.Tally.search_loop.body, vempty, bind_tc_ok]
  split
  · have hk : k.val < sets.val.length := by scalar_tac
    split
    · rename_i o
      rw [decide_eq_true_eq] at o
      obtain ⟨e1, e2⟩ := e.resolve_right fun a => a.1 o
      have et : z.tests.val = y.tests.val + k.val := congrArg Tally.tests e2
      simp only [vget sets rfl hk, bind_tc_ok]
      refine spec_bind (members_spec _ x.n (by omega)) fun P hP => ?_
      have eP : nats P.deref.val = ((tallyOf y).plan O s)[k.val]'(by omega) := by simp [plan, hP, h.n, hk]
      refine spec_bind (test_spec W g o P.deref ?_ ?_ (by omega)) fun z' ⟨t1, t2, t3⟩ => ?_
      · rw [deref_val, hP]; exact (List.nodup_range' ..).filter _
      · rw [deref_val, hP, h.n]; exact List.filter_subset_self _
      step as ⟨k', hk'⟩
      refine ⟨t2, t3.trans l, ?_, by omega⟩
      rw [eP, e2] at t1
      by_cases c : (tallyOf y).Keeps O s ((tallyOf y).plan O s)[k.val]
      · have : ((tallyOf y).plan O s).findIdx ((tallyOf y).Keeps O s) = k.val :=
          le_antisymm (not_lt.1 fun a => by simpa [c] using List.not_of_lt_findIdx a) e1
        rw [tried, if_pos (by exact c)] at t1
        refine .inr ⟨fun a => ?_, ?_⟩
        · have := congrArg List.length ((opened_nil z').2 a)
          rw [t1] at this
          simp [Tally.guess] at this
        · rw [t1, Tally.search]
          simp only [this, List.getElem?_eq_getElem (len ▸ hk), min_eq_left (Nat.succ_le_of_lt (len ▸ hk))]
          rfl
      · rw [tried, if_neg (by exact c)] at t1
        refine .inl ⟨hk' ▸ lt_of_le_of_ne e1 fun a => c ?_, ?_⟩
        · simpa [← a] using List.findIdx_getElem (xs := (tallyOf y).plan O s) (p := fun J => (tallyOf y).Keeps O s J) (w := by omega)
        · rw [t1, hk', ← (opened_nil y).2 ho]; rfl
    · rename_i o
      rw [decide_eq_true_eq] at o
      refine (spec_ok _).2 ⟨e.elim (fun a => absurd ((opened_nil z).1 ?_) o) (·.2), g, l⟩
      rw [a.2]; exact (opened_nil y).2 ho
  · refine (spec_ok _).2 ⟨e.elim (fun ⟨e1, e2⟩ => ?_) (·.2), g, l⟩
    have : sets.val.length ≤ k.val := by scalar_tac
    rw [e2, Tally.search]
    have e3 : ((tallyOf y).plan O s).length = k.val := by omega
    simp only [show ((tallyOf y).plan O s).findIdx ((tallyOf y).Keeps O s) = k.val by omega, List.getElem?_eq_none e3.le, e3,
      min_eq_right k.val.le_succ, (opened_nil y).2 ho]
    rfl

@[step] theorem tally_open_spec [X : Ext] (U : Under X O x s) {y : lock.Tally} (hy : TallyGood O s y) (order : Slice Usize)
    (ht : y.tests.val < 2 ^ 61) : lock.Tally.open y x order ⦃ r z => tallyOf z = (tallyOf y).open O s (nats order.val) ∧
      TallyGood O s z ∧ z.lock = y.lock ∧ r.map (·.val) = if z.opened.val = [] then none else some z.opened.val ⦄ := by
  unfold lock.Tally.open
  have h := U.setting
  rw [hy.serves h, bind_tc_ok, if_pos rfl]
  have := h.most; have := h.t; have := h.n; have := h.ok.sizes
  simp only [vempty, bind_tc_ok]
  refine spec_bind (Pₘ := fun z => tallyOf z = (tallyOf y).open O s (nats order.val) ∧ TallyGood O s z ∧ z.lock = y.lock) ?_
    fun z ⟨h1, h2, h3⟩ => ?_
  swap
  · split <;> rename_i o <;> rw [decide_eq_true_eq] at o
    · exact (spec_ok _).2 ⟨h1, h2, h3, by rw [if_pos o]; rfl⟩
    · exact (spec_ok _).2 ⟨h1, h2, h3, by rw [if_neg o, Option.map_some, deref_val]⟩
  simp only [Tally.open, ne_eq, opened_nil]
  split <;> rename_i o <;> rw [decide_eq_true_eq] at o
  swap
  · exact (spec_ok _).2 ⟨by rw [if_pos (.inl o)], hy, rfl⟩
  refine spec_bind (size_spec y.present x.n (by omega)) fun c hc => ?_
  rw [h.n, count_eq (p := fun i => decide ((tallyOf y).Has i)) _ (by simpa using hy.present)] at hc
  replace hc : c.val = ((tallyOf y).present s).length := hc
  split
  swap
  · exact (spec_ok _).2 ⟨by rw [if_pos (.inr (by scalar_tac))], hy, rfl⟩
  have hp : s.t ≤ ((tallyOf y).present s).length := by scalar_tac
  rw [if_neg (by simp [o, hp])]
  refine spec_bind (leading_spec h hy order) fun P hP => ?_
  have none : y.rejects.val = [] ↔ (tallyOf y).compared = [] := by
    rw [← List.length_eq_zero_iff, hy.rows]; split <;> simp [*]; omega
  simp only [← hP, nats_length, ← none]
  by_cases c : P.val.length = s.t ∧ y.rejects.val = []
  · obtain ⟨f1, f2⟩ := hP ▸ firstOf_holds (tallyOf y).Has s.t (nats order.val)
    rw [if_pos c, if_pos (by scalar_tac), if_pos (decide_eq_true c.2)]
    refine spec_bind (test_spec U hy o P.deref (by simpa using f1)
      (fun i hi => mem_parties.2 (has_mem hy.sound (f2 i (by simpa using hi)))) (by omega)) fun z ⟨t1, t2, t3⟩ => ?_
    rw [deref_val, tried] at t1
    by_cases k : (tallyOf y).Keeps O s (nats P.val)
    · rw [if_pos k] at t1 ⊢
      rw [if_neg fun a => ?_]
      · exact (spec_ok _).2 ⟨t1, t2, t3⟩
      · have := congrArg List.length ((opened_nil z).2 (of_decide_eq_true a))
        rw [t1] at this
        simp [Tally.guess] at this
    · rw [if_neg k] at t1 ⊢
      have oz : z.opened.val = [] := (opened_nil z).1 (by rw [t1])
      have tz : z.tests.val = y.tests.val + 1 := congrArg Tally.tests t1
      rw [if_pos (decide_eq_true oz)]
      rw [← (opened_nil y).2 o] at t1
      exact spec_mono (search_spec U t2 oz (by rw [t1]; exact hp) (by omega)) fun r ⟨r1, r2, r3⟩ => ⟨t1 ▸ r1, r2, r3.trans t3⟩
  · have : (if P.len = x.t then if decide (y.rejects.val = []) = true then y.test x P.deref else ok y else ok y) = ok y := by
      split
      · rw [if_neg fun a => c ⟨by scalar_tac, of_decide_eq_true a⟩]
      · rfl
    rw [if_neg c, this, bind_tc_ok, if_pos (decide_eq_true o)]
    exact search_spec U hy o hp ht.le

theorem rows_add_spec (h : SettingIs x s) {y : notarization.Rows} (hy : RowsGood O s y) (i : Usize) (vote : Slice U8) :
    y.add x i vote ⦃ r z => Changes votesOf (RowsGood O s) y r z ((votesOf y).add s i.val (bytes vote.val)) ⦄ := by
  unfold notarization.Rows.add Rows.add
  refine spec_bind (first_len_spec h) fun m hm => ?_
  rw [bytes_length]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have hl : vote.val.length = s.firstLen := by scalar_tac
  rw [if_neg (not_not.2 hl)]
  refine spec_bind (tally_add_spec h hy.2 i vote (by rw [if_pos hy.1, hl]; rfl)) fun ⟨r, t⟩ ht => (spec_ok _).2 ?_
  show Steps _ _ _ _ _ _ (_ <$> ((tallyOf y.tally).add s i.val (bytes vote.val) >>= _))
  revert ht
  generalize (tallyOf y.tally).add s i.val (bytes vote.val) = S
  cases r <;> cases S <;> rintro ⟨a, b⟩ <;> try cases a
  · exact ⟨rfl, (congrArg UScalar.val b.2).trans hy.1, b.1⟩
  · exact ⟨rfl, b ▸ rfl⟩

theorem rows_open_spec [X : Ext] (W : Under X O x s) {y : notarization.Rows} (hy : RowsGood O s y) (order : Slice Usize)
    (ht : y.tally.tests.val < 2 ^ 61) : notarization.Rows.open y x order ⦃ r z =>
      (r.map fun a => (bytes a.1.val, nats a.2.val), votesOf z) = (votesOf y).open O s (nats order.val) ∧ RowsGood O s z ⦄ := by
  unfold notarization.Rows.open notarization.Rows.open_loop
  have h := W.setting
  have := usize_big; have := h.most; have := h.t; have := h.n; have := h.ok.sizes
  refine spec_bind (tally_open_spec W hy.2 order ht) fun ⟨o, t⟩ ⟨h1, h2, h3, h4⟩ => ?_
  have e : (votesOf y).open O s (nats order.val) = (if t.opened.val = [] then none else some (bytes y.tab.val ++
      encs (elems t.opened.val), (s.parties.filter ((tallyOf t).Fits O)).take s.t), ⟨bytes y.tab.val, tallyOf t⟩) := by
    simp only [Rows.open, votesOf, ← h1, opened_nil]; rfl
  rw [e]
  cases o with
  | none =>
    simp only [uncurry_apply_pair, branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact ⟨by rw [if_pos (by_contra fun c => by simp [c] at h4)]; rfl, h3 ▸ hy.1, h2⟩
  | some p =>
    have ne : t.opened.val ≠ [] := fun c => by simp [c] at h4
    have hp : p.val = t.opened.val := by simpa [ne] using h4
    obtain ⟨r1, r2⟩ := (h2.opened.resolve_left ne).1
    simp only [uncurry_apply_pair, branch_some, bind_tc_ok, if_neg ne]
    refine spec_bind (alloc.slice.Slice.to_vec_spec _ p fun a _ => elem_clone a) fun v hv => ?_
    have hv' : v.deref.val = t.opened.val := by rw [deref_val, ← hp, hv]; rfl
    step as ⟨m, hm⟩
    refine spec_bind (party_loop _ (fun k (z : lock.Tally × alloc.vec.Vec Usize) => tallyOf z.1 = tallyOf t ∧ TallyGood O s z.1 ∧
      z.1.lock = t.lock ∧ nats z.2.val = ((List.range' 1 k).filter ((tallyOf t).Fits O)).take s.t)
      (fun z => tallyOf z.1 = tallyOf t ∧ TallyGood O s z.1 ∧ z.1.lock = t.lock ∧
        nats z.2.val = (s.parties.filter ((tallyOf t).Fits O)).take s.t) s.n _ _ (by omega) ⟨rfl, h2, rfl, by simp [nats]⟩ ?_ ?_) ?_
    · rintro i k it it' ⟨z, who⟩ hi hk en ⟨z1, z2, z3, z4⟩
      dsimp only at z1 z2 z3 z4
      have hw := congrArg List.length z4
      rw [nats_length, List.length_take] at hw
      simp only [notarization.Rows.open_loop.body, en, bind_tc_ok, uncurry_apply_pair, upto_succ, List.filter_append]
      split
      · have hw' : who.val.length < s.t := by scalar_tac
        rw [List.take_of_length_le (by omega)] at z4
        refine spec_bind (tally_fits_spec W z2 i (mem_parties.2 (by omega))) fun ⟨b, z'⟩ ⟨f1, f2, f3, f4, _⟩ => ?_
        rw [z1, hi] at f1
        simp only [uncurry_apply_pair, List.filter_singleton, ← f1, Bool.decide_eq_true, ← z4]
        split
        · refine spec_bind (vpush who i (by omega)) fun v' ⟨h', _⟩ => (spec_ok _).2 ⟨_, rfl, f2.trans z1, f3, f4.trans z3, ?_⟩
          subst b
          rw [h', nats_append, List.take_of_length_le (by simp; omega), ← hi]; rfl
        · rename_i c
          refine (spec_ok _).2 ⟨_, rfl, f2.trans z1, f3, f4.trans z3, ?_⟩
          rw [Bool.eq_false_iff.2 c, List.take_of_length_le (by simp; omega)]; simp
      · exact (spec_ok _).2 ⟨_, rfl, z1, z2, z3, by rw [List.take_append_of_le_length (by scalar_tac), z4]⟩
    · rintro it it' ⟨z, who⟩ en hz
      simp only [notarization.Rows.open_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hz⟩
    rintro ⟨z, who⟩ ⟨z1, z2, z3, z4⟩
    dsimp only at z1 z2 z3 z4
    simp only [uncurry_apply_pair, lift, bind_tc_ok, to_vec_eq]
    refine spec_bind (put_elements_spec _ v.deref (hv' ▸ r2) (by rw [hv', r1, vec_mk_val, Refine.RangeKeys.alen64]; omega))
      fun hd ⟨d1, _⟩ => (spec_ok _).2 ⟨?_, congrArg _ z1, (congrArg UScalar.val (z3.trans h3)).trans hy.1, z2⟩
    simp only [Option.map_some, d1, hv', vec_mk_val, to_slice_val, z4]

theorem gathers (O : Oracles) (s : Setting) : Gathers O s := fun x W =>
  ⟨fun l dig => spec_mono (tally_new_spec W.setting l dig) fun _ h => ⟨h.1, h.2.1⟩, fun p i => value_at_spec p i,
    fun y hy => ⟨fun i => by rw [has_spec W.setting hy, spec_ok, decide_eq_true_iff], false_rows_spec W.setting hy,
      fun order ht => spec_mono (tally_open_spec W hy order ht) fun ⟨_, _⟩ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩,
    fun tab M hM => by
      unfold notarization.Rows.new
      refine spec_bind (label_digest_spec W.runs W.wide tab M hM) fun a ha => ?_
      refine spec_bind (tally_new_spec (O := O) W.setting 0#u8 a) fun t ⟨t1, t2, t3⟩ => (spec_ok _).2 ⟨?_, by rw [t3]; rfl, t2⟩
      rw [votesOf, t1, ha]; rfl,
    fun _ hy => ⟨rows_add_spec W.setting hy, rows_open_spec W hy⟩⟩

end Refine.Freshet
