import Refine.Freshet.Proof.HoldingVote
/-! # holding.rs: loading, the marks of plain votes and the two votes -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (branch_ok branch_err residual_err vrange vext aext vidx sidx vget sget vempty zref znew zmut bytes_cut
  party_loop upto_succ list_ext! uadd umul fq_get fq_length ofFn_value)
open Refine.Mldsa (rq)

theorem load_loop_spec (b : zeroize.Zeroizing (alloc.vec.Vec U8)) (n : Usize) (v : alloc.vec.Vec Words) (hv : v.val = [])
    (h : 97 + 736 * n.val ≤ b.val.val.length) : holding.Holding.load_loop ⟨0#usize, n⟩ b ⟨v⟩ ⦃ r => r.val.val.length = n.val ∧
      ∀ g p, r.val.val[g]? = some p → Refine.Mldsa.Red p ∧ rq p = Fips204.ntt (polyAt (bytes b.val.val) (97 + 736 * g)) ⦄ := by
  have big := b.val.property
  have hP := poly_len
  unfold holding.Holding.load_loop
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec Words)) => r.val.val.length = k ∧ ∀ g p, r.val.val[g]? = some p →
    Refine.Mldsa.Red p ∧ rq p = Fips204.ntt (polyAt (bytes b.val.val) (97 + 736 * g))) _ _ _ _ (by simp) ⟨by simp [hv], by simp [hv]⟩ ?_ ?_
  · rintro g it it' r hg e ⟨r1, r2⟩
    unfold holding.Holding.load_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zref, zmut, head_eq]
    step with umul setting.POLY_LEN g (by rw [hP]; omega) as ⟨i, hi⟩
    rw [hP] at hi
    step as ⟨a, ha⟩
    step with poly_at_spec b.val.deref a (by rw [deref_val]; omega) as ⟨p, p1, p2⟩
    step with Refine.RangeKeys.vpush r.val p (by omega) as ⟨w, hw, lw⟩
    apply spec_bind (Refine.RangeKeys.vmut' w g (by omega))
    rintro ⟨u, back⟩ ⟨hu, hb⟩
    rw [hw, Refine.RangeKeys.get_last _ _ r1.symm] at hu
    simp only [uncurry_apply_pair]
    step with Refine.Mldsa.ntt_spec u (hu ▸ p1) as ⟨t, t1, t2⟩
    have e' : (back t).val = r.val.val ++ [t] := by rw [hb, hw, ← r1]; simp
    refine ⟨_, rfl, by simp [e', r1], fun j z hz => ?_⟩
    rw [e', List.getElem?_append] at hz
    split_ifs at hz with c
    · exact r2 j z hz
    · obtain ⟨hj, rfl⟩ : j = g.val ∧ t = z := by
        rw [List.getElem?_singleton] at hz
        split_ifs at hz with d
        exact ⟨by omega, Option.some.inj hz⟩
      exact ⟨t1, by rw [t2, hu, p2, deref_val, ha, hi, hj]⟩
  · rintro it it' r e h
    unfold holding.Holding.load_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem load_spec {T : table.Table} (hT : TableGood T) (b : zeroize.Zeroizing (alloc.vec.Vec U8)) : holding.Holding.load T b ⦃ r =>
    Gives id holdingOf (HoldingGood (tableOf T)) r (load (tableOf T) (bytes b.val.val)) ⦄ := by
  have big := usize_big
  obtain ⟨-, z0, -, -, -, z4, -⟩ := hT.sizes
  obtain ⟨-, z2⟩ := hT.records z0
  have z := hT.setting.ok.sizes
  have hg := hT.setting.groups
  have hn := hT.setting.n
  have hk : T.keys.len.val = (tableOf T).terms.count := by rw [vec_len_val, hT.keys.1]
  have y0 : (tableOf T).recordAt (tableOf T).terms.views =
      97 + (tableOf T).s.shareLen * (tableOf T).terms.count + (tableOf T).s.recordLen * T.terms.views.val := rfl
  have y1 : (tableOf T).s.shareLen * (tableOf T).terms.count = 736 * ((tableOf T).s.groups * (tableOf T).terms.count) :=
    mul_assoc ..
  unfold holding.Holding.load load
  simp only [zref, znew, head_eq, bind_tc_ok, ct.open, lift, arrays_ne, decide_eq_true_eq]
  step with share_len_spec hT.setting as ⟨i, hi⟩
  step with umul i T.keys.len (by rw [hi, hk]; omega) as ⟨i2, h2⟩
  rw [hi, hk] at h2
  step as ⟨rec, h3⟩
  step with record_len_spec hT.setting as ⟨i5, h5⟩
  step with umul i5 T.terms.views (by rw [h5]; omega) as ⟨i6, h6⟩
  rw [h5] at h6
  step as ⟨i7, h7⟩
  rw [bytes_length]
  by_cases c : b.val.val.length ≠ (tableOf T).recordAt (tableOf T).terms.views
  · rw [if_pos (by scalar_tac), if_pos (.inl c)]
    exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac)]
  step as ⟨b0, h0⟩
  step with Refine.RangeKeys.digest_from_spec b.val.deref 1#usize (by simp; omega) as ⟨tab, ht⟩
  have ht : bytes tab.val = cut (bytes b.val.val) 1 64 := by rw [ht, deref_val]
  have hm : (UScalar.cast .Usize b0).val = ((bytes b.val.val)[0]!).val := by
    rw [Refine.RangeKeys.bytes_get, h0]; simp [byte]
  generalize UScalar.cast .Usize b0 = me at hm
  by_cases c1 : me = 0#usize
  · rw [if_pos c1, if_pos (.inr (.inl (Fin.ext (by rw [← hm, c1]; rfl))))]
    exact (spec_ok _).2 rfl
  by_cases c2 : me > T.setting.n
  · rw [if_neg c1, if_pos c2, if_pos (.inr (.inr (by scalar_tac)))]
    exact (spec_ok _).2 rfl
  have m1 : 1 ≤ me.val ∧ me.val ≤ (tableOf T).s.n := by scalar_tac
  rw [if_neg c1, if_neg c2, ← ht, ← hm, if_neg (c := _ ∨ _) (by
    rintro (d | d | d)
    exacts [c d, by rw [d] at hm; exact absurd hm (by simp; omega), by omega])]
  by_cases c3 : bytes tab.val ≠ bytes T.tab.val
  · rw [if_pos c3, if_pos (by exact c3)]
    exact (spec_ok _).2 rfl
  rw [if_neg c3, if_neg (by exact c3)]
  step with umul T.setting.groups T.keys.len (by rw [hg, hk]; omega) as ⟨n, e1⟩
  step with umul T.setting.groups T.keys.len (by rw [hg, hk]; omega) as ⟨n', e2⟩
  rw [hg, hk] at e2
  apply spec_bind (load_loop_spec b n' _ rfl (by omega))
  rintro k ⟨k1, k2⟩
  have fill := Refine.RangeKeys.vfill (core.clone.CloneArray 64#usize core.clone.CloneU8) _ T.terms.views (array_clone holding.BLANK)
  step with fill as ⟨u, hu⟩
  step with fill as ⟨v, hv⟩
  refine ⟨?_, m1, not_not.1 c, by simp only [Table.recordAt]; omega, by simp [hu, tableOf, termsOf], by simp [hv, tableOf, termsOf],
    k1.trans e2, k2⟩
  simp only [holdingOf, hu, hv, arrays, List.map_replicate, blank_bytes, not_not.1 c3]
  rfl

theorem Own.good {T : table.Table} {h : holding.Holding} (o : Own T h) (c : ¬ bytes h.tab.val ≠ bytes T.tab.val) :
    HoldingGood (tableOf T) h := o (Aeneas.Std.Array.ext _ _ (bytes_inj.1 (not_not.1 c)))
theorem on_ok {T : table.Table} {h : holding.Holding} (c : ¬ bytes h.tab.val ≠ bytes T.tab.val) :
    (holdingOf h).on (tableOf T) = .ok () := if_pos (not_not.1 c)
theorem on_error {T : table.Table} {h : holding.Holding} (c : bytes h.tab.val ≠ bytes T.tab.val) :
    (holdingOf h).on (tableOf T) = .error .Table := if_neg c
theorem HoldingGood.set_first {S : Table} {h : holding.Holding} (g : HoldingGood S h) (v : alloc.vec.Vec A64)
    (hv : v.val.length = h.first.val.length) : HoldingGood S { h with first := v } := { g with first := hv.trans g.first }
theorem HoldingGood.set_second {S : Table} {h : holding.Holding} (g : HoldingGood S h) (v : alloc.vec.Vec A64)
    (hv : v.val.length = h.second.val.length) : HoldingGood S { h with second := v } := { g with second := hv.trans g.second }
theorem plain_bytes : bytes holding.PLAIN.val = plain := by
  unfold holding.PLAIN plain
  simp [bytes]
  rfl

theorem pass_spec (hw : Wide) {T : table.Table} {h : holding.Holding} (o : Own T h) (v : U64) :
    h.pass T v ⦃ r y => Changes holdingOf (Own T) h r y ((holdingOf h).pass (tableOf T) v.val) ⦄ := by
  unfold holding.Holding.pass Holding.pass
  simp only [arrays_ne, bind_tc_ok, decide_eq_true_eq, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  split_ifs with c
  · exact (spec_ok _).2 ⟨by rw [on_error c]; rfl, rfl⟩
  have g := o.good c
  apply spec_bind (terms_place_spec hw T.terms v)
  rw [on_ok c, ok_bind, show (tableOf T).terms = termsOf T.terms from rfl]
  rintro (p | k) hp <;> simp only [Gives, id] at hp
  · rcases mark_spec h.first.slice p holding.PLAIN (g.first ▸ hp.2) with ⟨k, e, hm⟩ | ⟨m, e, hm, hl⟩ <;>
      simp only [hp.1, e, bind_tc_ok, uncurry_apply_pair] <;> rw [plain_bytes] at hm
    · exact (spec_ok _).2 ⟨by rw [show mark (holdingOf h).first _ _ = _ from hm]; rfl, rfl⟩
    · exact (spec_ok _).2 ⟨by rw [show mark (holdingOf h).first _ _ = _ from hm]; rfl, fun _ => g.set_first _ hl⟩
  · rw [hp]
    exact (spec_ok _).2 ⟨rfl, o⟩

theorem pass_final_spec (hw : Wide) {T : table.Table} {h : holding.Holding} (o : Own T h) (v : U64) :
    h.pass_final T v ⦃ r y => Changes holdingOf (Own T) h r y ((holdingOf h).passFinal (tableOf T) v.val) ⦄ := by
  unfold holding.Holding.pass_final Holding.passFinal
  simp only [arrays_ne, bind_tc_ok, decide_eq_true_eq, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  split_ifs with c
  · exact (spec_ok _).2 ⟨by rw [on_error c]; rfl, rfl⟩
  have g := o.good c
  apply spec_bind (terms_place_spec hw T.terms v)
  rw [on_ok c, ok_bind, show (tableOf T).terms = termsOf T.terms from rfl]
  rintro (p | k) hp <;> simp only [Gives, id] at hp
  · rcases mark_spec h.second.slice p holding.PLAIN (g.second ▸ hp.2) with ⟨k, e, hm⟩ | ⟨m, e, hm, hl⟩ <;>
      simp only [hp.1, e, bind_tc_ok, uncurry_apply_pair] <;> rw [plain_bytes] at hm
    · exact (spec_ok _).2 ⟨by rw [show mark (holdingOf h).second _ _ = _ from hm]; rfl, rfl⟩
    · exact (spec_ok _).2 ⟨by rw [show mark (holdingOf h).second _ _ = _ from hm]; rfl, fun _ => g.set_second _ hl⟩
  · rw [hp]
    exact (spec_ok _).2 ⟨rfl, o⟩

variable [Lock]
theorem notarize_spec [X : Ext] (hX : Runs X O) (hw : Wide) {T : table.Table} (hT : TableGood T) {h : holding.Holding} (o : Own T h)
    (M : Slice U8) (hM : Short M.val) : h.notarize T M ⦃ r y =>
      Steps (bytes ·.val) holdingOf (Own T) h r y ((holdingOf h).notarize O (tableOf T) (bytes M.val)) ⦄ := by
  unfold holding.Holding.notarize Holding.notarize
  simp only [arrays_ne, bind_tc_ok, decide_eq_true_eq, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, zref, znew, ct.open_slice]
  split_ifs with c
  · exact (spec_ok _).2 ⟨by rw [on_error c]; rfl, rfl⟩
  have g := o.good c
  rw [on_ok c, ok_bind]
  rcases place_of hw hT M with ⟨k, e, hk⟩ | ⟨v, e, ⟨k, e1, hk⟩ | ⟨p, e1, hp, hv⟩⟩
  · simp only [e, hk, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  · simp only [e, e1, hk, branch_ok, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  simp only [e, e1, hp, branch_ok, bind_tc_ok, ok_bind]
  step with label_digest_spec hX hw h.tab M hM as ⟨dig, hd⟩
  rw [show digest O (holdingOf h).tab (bytes M.val) = bytes dig.val from hd.symm]
  apply spec_bind (parts_spec hT g p 0#usize 3#usize hv (by simp))
  rintro (⟨rows, columns⟩ | k) hr <;> simp only [Gives, id] at hr
  swap
  · simp only [show (holdingOf h).parts (tableOf T) p.val 0 3 = _ from hr, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨r1, r2, r3⟩ := hr
  simp only [show (holdingOf h).parts (tableOf T) p.val 0 3 = _ from r1, branch_ok, bind_tc_ok, ok_bind, uncurry_apply_pair]
  rcases mark_spec h.first.slice p dig (g.first ▸ hv) with ⟨k, e2, hm⟩ | ⟨m, e2, hm, hl⟩ <;>
    simp only [e2, show mark (holdingOf h).first _ _ = _ from hm, bind_tc_ok, uncurry_apply_pair, branch_ok, branch_err,
      residual_err, ok_bind]
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  have g' := g.set_first ⟨m⟩ hl
  step with label_multipliers_spec hX dig as ⟨al, ha⟩
  step with mix_spec columns.val.deref al _ _ (by rw [deref_val]; exact r3) ha as ⟨u, u1, u2⟩
  step with mix_spec rows.val.deref al _ _ (by rw [deref_val]; exact r2) ha as ⟨w, w1, w2⟩
  step with ballot_spec hX hw hT g' 0#u8 dig w.deref u.deref (by rw [deref_val]; exact w1) (by rw [deref_val]; exact u1)
    as ⟨out, key, _, b2, _, _⟩
  step
  simp only [deref_val] at b2 u2 w2
  exact ⟨by dsimp only; rw [b2, u2, w2]; rfl, fun _ => g'⟩
theorem finalize_spec [X : Ext] (hX : Runs X O) (hw : Wide) {T : table.Table} (hT : TableGood T) {h : holding.Holding} (o : Own T h)
    (M : Slice U8) (hM : Short M.val) (n : notarization.Opened) (same : n.n.val = (tableOf T).s.n) :
    h.finalize T M n ⦃ r y =>
      Steps (bytes ·.val) holdingOf (Own T) h r y ((holdingOf h).finalize O (tableOf T) (bytes M.val) (openedOf n)) ⦄ := by
  have big := usize_big
  have z := hT.setting.ok.sizes
  have hg := hT.setting.groups
  have hn := hT.setting.ok.2
  unfold holding.Holding.finalize Holding.finalize
  simp only [arrays_ne, bind_tc_ok, decide_eq_true_eq, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, zref, ct.open_slice,
    alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index,
    ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq _ _), Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases c : bytes h.tab.val ≠ bytes T.tab.val
  · rw [if_pos c, on_error c]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  have g := o.good c
  rw [if_neg c, on_ok c, ok_bind]
  by_cases c1 : ¬ n.message.val = M.val
  · rw [if_pos (by exact c1), if_pos (by simpa [openedOf] using c1)]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg (by exact c1), if_neg (by simpa [openedOf] using c1)]
  apply spec_bind (challenge_spec hX hw n hT (not_not.1 c1 ▸ hM) same)
  rintro (ch | k) hc <;> simp only [Gives, id] at hc
  swap
  · simp only [hc, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨c1, ⟨-, c2⟩, hv, -⟩ := hc
  simp only [c1, branch_ok, bind_tc_ok, ok_bind]
  apply spec_bind (parts_spec hT g ch.place 3#usize 1#usize hv (by simp))
  rintro (⟨row, column⟩ | k) hr <;> simp only [Gives, id] at hr
  swap
  · simp only [show (holdingOf h).parts (tableOf T) (challengeOf ch).place 3 1 = _ from hr, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨r1, r2, r3⟩ := hr
  simp only [show (holdingOf h).parts (tableOf T) (challengeOf ch).place 3 1 = _ from r1, branch_ok, bind_tc_ok, ok_bind,
    uncurry_apply_pair]
  rcases mark_spec h.second.slice ch.place ch.mu (g.second ▸ hv) with ⟨k, e2, hm⟩ | ⟨m, e2, hm, hl⟩ <;>
    simp only [e2, show mark (holdingOf h).second (challengeOf ch).place (challengeOf ch).mu = _ from hm, bind_tc_ok,
      uncurry_apply_pair, branch_ok, branch_err, residual_err, ok_bind]
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  have g' := g.set_second ⟨m⟩ hl
  have hme := g.me.2
  step with ballot_spec hX hw hT g' 1#u8 n.dig row.val.deref column.val.deref (by simpa using r2) (by simpa using r3)
    as ⟨out, key, b1, b2, b3, b4⟩
  step as ⟨i, hi⟩
  step with label_pad_spec hX n.dig _ key i b3 as ⟨pd, p1, p2, p3⟩
  step
  step with respond_spec hT g' ch.place hv ch.c _ c2 pd.slice p1 (by rw [Setting.width, ← hg, ← hi]; exact p2) out b1 as ⟨_, r, hr⟩
  step
  simp only [deref_val] at b2 b4
  refine ⟨?_, fun _ => g'⟩
  dsimp only
  rw [hr, b2, show fq pd.slice.val = _ from p3, b4, hi, hg, show (UScalar.cast .U8 h.me).val = h.me.val by scalar_tac]
  rfl

theorem votes (O : Oracles) : Votes O :=
  ⟨fun me tab seed keys hw hk h h' => spec_mono (holding_head_spec hw me tab seed keys hk h h') fun _ h => h.1,
    fun h => ⟨by simp only [holding.Holding.impl.bytes, zref, bind_tc_ok, spec_ok, deref_val]; rfl, rfl⟩,
    fun _ hw hX hT => ⟨load_spec hT, fun _ o => ⟨fun v => ⟨pass_spec hw o v, pass_final_spec hw o v⟩,
      fun M hM => ⟨notarize_spec hX hw hT o M hM, finalize_spec hX hw hT o M hM⟩⟩⟩⟩

end Refine.Freshet
