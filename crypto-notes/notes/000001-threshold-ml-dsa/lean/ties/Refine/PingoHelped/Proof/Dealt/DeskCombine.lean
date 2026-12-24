import Refine.PingoHelped.Proof.Dealt.DeskBase
import Refine.PingoHelped.Proof.Desk.Combine
/-! # Combine on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq q sampleInBall)
open _root_.Pingo
open Refine.Mldsa (Gives read Poly)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)
variable {G : Group} {co : Coordinator} {D : Desk}
open Refine.Pingo.St Refine.Pingo.An
open Refine.Glaze.Ans (get_set)
open _root_.JointTest (offsetVec)
open glaze_helped.dealt (fp.Ext gf.Big)

def IsPair (x : fp.Ext × gf.Big) (y : K × L) : Prop := IsK x.1 y.1 ∧ IsL x.2 y.2
/-- The list holds the values toward 13 keepers. -/
def Pairs (l : List (fp.Ext × gf.Big)) (g : ℕ → K × L) : Prop := l.length = 13 ∧ ∀ m < 13, ∀ x ∈ l[m]?, IsPair x (g m)
def pair : P (K × L) := do pure (← orElse .Malformed (getK (← take 30)), ← orElse .Malformed (getL (← take 32)))
def reply : P (List (K × L) × Common.Vec 5 Fq) := do
  let keys ← many 13 pair
  let v ← orElse .Malformed (getBits (.replicate 1280 23) (← take 3680))
  need (∀ x ∈ v, x < Common.q) .Malformed
  pure (keys, fun i : Fin (5 * 256) => (v[i.val]! : Fq))

variable (hw : Words64)
include hw
theorem pair_reads {r s} (h : Left r s) : Reading IsPair (read_keys r) r pair s := by
  unfold read_keys pair Reading
  simp only [run_bind, run_orElse, run_pure, Option.bind_eq_bind, Option.bind_some]
  refine (array_reads h 30#usize).bind (fun u r1 v s1 b1 e1 l1 _ => ?_) fun e r1 b1 => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨b1, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono ((elements hw).2.2.2.1 u) fun o ho => ?_)
  rw [e1] at ho
  rcases k : getK v with _ | a <;> rw [k] at ho <;> cases ho
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨b1, rfl⟩
  rename_i x hx
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.elim_some]
  refine (array_reads l1 32#usize).bind (fun u2 r2 v2 s2 b2 e2 l2 _ => ?_) fun e r2 b2 => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨b2.trans b1, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono ((binary hw).2.2.2.2.1 u2) fun o ho => ?_)
  rw [e2] at ho
  rcases k : getL v2 with _ | a <;> rw [k] at ho <;> cases ho
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨b2.trans b1, rfl⟩
  rename_i y hy
  simp only [branch_ok, bind_tc_ok]
  exact Glaze.Runs.ok ⟨b2.trans b1, ⟨hx, hy⟩, l2⟩

theorem keys_runs {r s} (h : Left r s) (keys : Slice (fp.Ext × gf.Big)) (g) (hk : Pairs keys.val g) :
    Runs (add_keys r keys) (many 13 pair s).run fun a y => match a.1, y with
      | .Ok _, .ok v => Left a.2.1 v.2 ∧ Pairs a.2.2.val fun m => g m + v.1[m]!
      | .Err e, .error e' => e = e'
      | _, _ => False := by
  unfold add_keys add_keys_loop many
  rw [show 13 = keys.len.val from hk.1.symm]
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × Slice (fp.Ext × gf.Big)) => Left x.1 s ∧ Pairs x.2.val fun m => g m + ys.getD m 0)
    _ _ _ s ⟨h, by simpa using hk⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hi e hl ⟨h2, h3⟩
    dsimp only at h2 h3
    have hi : k.val < 13 := hk.1 ▸ hi
    have l := h3.1
    simp only [add_keys_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (pair s).run)]
    refine (pair_reads hw h2).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · obtain ⟨u1, u2⟩ := u
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have a := h3.2 _ hi out.val[k.val] (List.getElem?_eq_getElem _)
      have get : Slice.index_usize out k = ok out.val[k.val] := by
        obtain ⟨r, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec out k (by simpa using (l ▸ hi : k.val < out.val.length))); exact e
      generalize out.val[k.val] = p at a get
      obtain ⟨p1, p2⟩ := p
      simp only [get, bind_tc_ok, uncurry_apply_pair]
      step with ((elements hw).1 p1 u1 _ _ a.1 b2.1).1 as ⟨w, w1⟩
      step with ((binary hw).2.2.1 p2 u2 _ _ a.2 b2.2).1 as ⟨z, z1⟩
      refine spec_bind (Slice.update_spec out k (w, z) (by simpa using (l ▸ hi : k.val < out.val.length))) fun o ho => (spec_ok _).2 ?_
      refine ⟨_, rfl, b3, by rw [ho, Slice.set_val_eq, List.length_set, l], fun m hm x hx => ?_⟩
      dsimp only at hx ⊢
      rw [ho, Slice.set_val_eq, List.getElem?_set] at hx
      split_ifs at hx with c d
      · cases hx
        rw [List.getD_eq_default _ _ (by omega), add_zero] at w1 z1
        rw [← c, List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
        exact ⟨w1, z1⟩
      · cases hx
      · have : (ys ++ [v]).getD m 0 = ys.getD m 0 := by
          by_cases d : m < ys.length
          · exact List.getD_append _ _ _ _ d
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
        rw [this]; exact h3.2 m hm x hx
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl h
    simp only [add_keys_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h.1, h.2.1, fun m hm x hx => ?_⟩
    have : m < ys.length := by rw [hl]; exact hm.trans_eq hk.1.symm
    dsimp only
    rw [getElem!_pos ys m this, ← List.getD_eq_getElem _ 0]; exact h.2.2 m hm x hx

theorem reply_runs (x : Slice U8) (lx : x.val.length = 62 * 13 + 3680) (keys : Slice (fp.Ext × gf.Big)) (g) (hk : Pairs keys.val g) (z : Slice Poly) (Z)
    (hz : Five z.val Z) (s) : Runs (add_reply x keys z) (within (bytes x.val) reply s).run fun r y =>
      Res (fun _ v => Pairs r.2.1.val (fun m => g m + v.1.1[m]!) ∧ Five r.2.2.val (Z + v.1.2)) r.1 y := by
  unfold add_reply
  refine Glaze.Runs.step (spec_mono (reader_new_spec x) fun r hr => ?_)
  have rest : ∀ ks t, (many 13 pair (bytes x.val)).run = some (.ok (ks, t)) → t.length = 3680 := by
    have one (s a t) (e : (pair s).run = some (.ok (a, t))) : t.length + 62 = s.length := by
      simp only [pair, run_bind, run_take, run_orElse, run_pure, Option.bind_eq_bind, Option.bind_some] at e
      split_ifs at e with c
      · dsimp only at e
        rcases k : getK _ with _ | _ <;> rw [k] at e
        · cases e
        simp only [Option.elim_some] at e
        split_ifs at e with d
        · dsimp only at e
          rcases k : getL _ with _ | _ <;> rw [k] at e <;> cases e
          simp at d ⊢; omega
        · cases e
      · cases e
    have all : ∀ (l : List ℕ) s a t, (l.mapM (fun _ => pair) s).run = some (.ok (a, t)) → t.length + 62 * l.length = s.length := by
      intro l
      induction l with
      | nil => intro s a t e; cases e; rfl
      | cons i l ih =>
        intro s a t e
        rw [List.mapM_cons, run_bind] at e
        obtain ⟨_ | y, e1, e⟩ := Option.bind_eq_some_iff.1 e
        · cases e
        dsimp only at e
        rw [run_bind] at e
        obtain ⟨_ | w, e2, e⟩ := Option.bind_eq_some_iff.1 e
        · cases e
        cases e
        have := one _ _ _ e1; have := ih _ _ _ e2
        simp; omega
    intro ks t e
    have := all _ _ _ _ e
    simp [lx] at this; omega
  rw [Pingo.run_within, reply, run_bind, Option.bind_eq_bind, Option.map_bind]
  refine Glaze.Runs.bind (keys_runs hw hr.2 keys g hk) ?_
  rintro ⟨_ | e, r2, k1⟩ (e' | ⟨ks, t⟩) ey h <;> try exact h.elim
  swap
  · cases (show e = e' from h)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  obtain ⟨h1, h2⟩ := h
  have lt := rest ks t ey
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Function.comp]
  have resp : names.RESPONSE ⦃ i => i.val = 3680 ⦄ := by unfold names.RESPONSE; step*
  refine Glaze.Runs.step (spec_mono resp fun i hi => ?_)
  simp only [run_bind, run_take, run_orElse, run_need, run_pure, Option.bind_eq_bind, Option.bind_some, if_pos lt.ge]
  refine Glaze.Runs.step (spec_mono (take_spec h1 i) ?_)
  rintro ⟨r3, r4⟩ ⟨-, h3⟩
  rw [hi, if_pos lt.ge] at h3
  obtain ⟨b, rfl, eb⟩ : ∃ b, r3 = .Ok b ∧ bytes b.val = t.take 3680 := by
    rcases r3 with b | e
    exacts [⟨b, rfl, h3.1⟩, h3.1.elim]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step ?_
  step as ⟨i1, e1⟩
  refine Glaze.Runs.step (spec_mono (unpack_spec hw 23#u32 (by simp) b i1 (by omega)) fun r5 h5 => ?_)
  rw [e1, eb, show (23#u32).val = 23 from rfl] at h5
  rcases e : getBits (.replicate 1280 23) (t.take 3680) with _ | v <;> rw [e] at h5 <;> rcases r5 with u | e5 <;> try exact h5.elim
  · cases (show e5 = .Malformed from h5)
    simp only [branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  obtain rfl : nats u.val = v := h5
  have lu : u.val.length = 1280 := by have := (getBits_some e).2.1; rwa [List.length_replicate, nats, List.length_map] at this
  simp only [branch_ok, bind_tc_ok, Option.elim]
  refine Glaze.Runs.step (spec_mono (show glaze_helped.coordinator.add_response u.deref z ⦃ _ ⦄ from response_spec u.deref (by rw [deref_val, lu]) z Z hz) ?_)
  rintro ⟨r6, z1⟩ h6
  rw [deref_val] at h6
  split_ifs at h6 ⊢
  · obtain ⟨rfl, h7⟩ := h6
    simp only [uncurry_apply_pair, Option.map_some, List.drop_of_length_le lt.le, if_true]
    exact Glaze.Runs.ok ⟨h2, h7⟩
  · subst h6
    exact Glaze.Runs.ok rfl

theorem replies_runs (x : Slice (alloc.vec.Vec U8)) (c : Counted (owned x.val) 25 (62 * 13 + 3680)) (keys : Slice (fp.Ext × gf.Big)) (hk : Pairs keys.val 0)
    (z : Slice Poly) (hz : Five z.val 0) (s) : Runs (add_replies x keys z) ((owned x.val).mapM (within · reply) s).run fun r y =>
      Res (fun _ v => Pairs r.2.1.val (fun m => (v.1.map (·.1[m]!)).sum) ∧ Five r.2.2.val (v.1.map (·.2)).sum) r.1 y := by
  have e : (owned x.val).mapM (within · reply) = (range x.len.val).mapM fun k => within (owned x.val)[k]! reply := by
    conv_lhs => rw [show owned x.val = (range x.len.val).map ((owned x.val)[·]!) from List.ext_getElem (by simp) fun i a _ => by
      rw [List.getElem_map, List.getElem_range, getElem!_pos (owned x.val) i a]]
    rw [List.mapM_map]; rfl
  rw [e]
  unfold add_replies add_replies_loop
  refine mapM_loop _ _ (fun l _ (u : Slice (fp.Ext × gf.Big) × Slice Poly) => Pairs u.1.val (fun m => (l.map (·.1[m]!)).sum) ∧ Five u.2.val (l.map (·.2)).sum)
    _ _ _ _ ⟨hk, hz⟩ ?_ ?_
  · rintro p it it' ⟨k, w⟩ l s hp e - ⟨h1, h2⟩
    have hp : p.val < x.val.length := hp
    simp only [add_replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, rds x p hp]
    rw [owned_get _ _ hp, getElem!_pos x.val _ hp, ← deref_val, ← bind_some (within _ _ s).run]
    refine Glaze.Runs.bind (reply_runs hw x.val[p.val].deref (by rw [deref_val]; exact c.get _ hp) k _ h1 w _ h2 s) ?_
    rintro ⟨_ | e, k1, w1⟩ (e' | v) - h <;> try exact h.elim
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact Glaze.Runs.ok ⟨_, rfl, by simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using And.intro h.1 h.2⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, h⟩
  · rintro it it' ⟨k, w⟩ l s e - h
    simp only [add_replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem unlock_spec (n : Usize) (hn : n.val = 13) (vw : Digest) (keys : alloc.vec.Vec (fp.Ext × gf.Big)) (g) (hk : Pairs keys.val g) (z : alloc.vec.Vec Poly) (Z)
    (hz : Five z.val Z) : Coordinator.answered_loop0 ⟨0#usize, n⟩ vw keys z ⦃ r =>
      Five r.val (Z - ∑ a ∈ Finset.range 13, vector (lockOf (bytes vw.val) a (g a)) 0) ⦄ := by
  unfold Coordinator.answered_loop0
  refine index_loop _ (fun m (r : alloc.vec.Vec Poly) => Five r.val (Z - ∑ a ∈ Finset.range m, vector (lockOf (bytes vw.val) a (g a)) 0))
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro m it it' r hm e h
    have l := hk.1
    have a := hk.2 m.val (by omega) keys.val[m.val] (List.getElem?_eq_getElem _)
    simp only [Coordinator.answered_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
    have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) keys m = ok keys.val[m.val] := by
      have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) keys m ⦃ a => a = keys.val[m.val] ⦄ := by step as ⟨a, ea⟩; exact ea
      obtain ⟨r, e, rfl⟩ := spec_imp_exists this; exact e
    generalize keys.val[m.val] = p at a get
    obtain ⟨q1, q2⟩ := p
    simp only [get, bind_tc_ok, uncurry_apply_pair]
    have s0 : Short vw.to_slice := by simp
    step with (hashes' hw vw vw _ _ m (alloc.vec.Vec.new _).deref s0 s0 (by simp)).2.2.2.2.2.2.1 q1 q2 _ _ a.1 a.2 as ⟨s, hs'⟩
    step with shift_spec s false _ hs' h.1 h.2.1 as ⟨_, u, _, u1, u2, u3⟩
    exact ⟨_, rfl, u1, u2, by rw [Finset.sum_range_succ, ← sub_sub, ← h.2.2]; exact u3⟩
  · intro it it' r e h
    simp only [Coordinator.answered_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩

omit hw in
set_option maxHeartbeats 800000 in
theorem combines : Combines := by
  intro _ hw co G D s y A u x pk hd hs hv
  have ow := owns_eq hd hs.1
  refine ⟨fun e => ?_, ?_⟩
  · by_cases c : G.Owns D y.block
    · have e : s.call = none := by
        have := hs.2.2.2.2.1
        rw [e.resolve_left (not_not.2 c)] at this
        exact Option.map_eq_none_iff.1 this
      simp only [Coordinator.answered, ow, if_pos c, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e]
    · simp only [Coordinator.answered, ow, if_neg c, branch_err, bind_tc_ok, residual_err]
  intro pick call o own e h3 ct c
  obtain ⟨h1, h2, -, -, -, hc⟩ := (hs.2.2.2.2.2.2 _ e).1
  replace h1 : pick.first = none := h1
  replace h2 : pick.w1.length = 6 := h2
  obtain ⟨⟨pick', call'⟩, ec, e'⟩ := Option.map_eq_some_iff.1 (hs.2.2.2.2.1.trans e)
  obtain rfl : pick' = pick := congrArg Prod.fst e'
  have hf := hd.group.1.row.1.f
  rw [(group_facts hd.group.1).2.2.1] at hf
  have big := usize_big
  rw [← hs.2.2.2.2.2.1]
  simp only [Coordinator.answered, ow, if_pos own, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ec, hd.t,
    uncurry_apply_pair, unlocked, run_bind, run_need, Option.bind_eq_bind, Option.bind_some, lift, alloc.vec.Vec.deref_mut]
  refine Glaze.Runs.step (spec_mono (names' hw _ _ _ hd.group.1 hd.group.2).2.2.2.2.2.1 fun n hn => ?_)
  refine Glaze.Runs.step (spec_mono (Dealt.lengths_spec x _ n) fun r hr => ?_)
  rw [hn] at hr
  subst hr
  by_cases d : Counted (owned x.val) 25 (62 * 13 + 3680)
  swap
  · simp only [show (25#usize).val = 25 from rfl, if_neg d, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok rfl
  simp only [show (25#usize).val = 25 from rfl, if_pos d, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := co.group.val.d.row.f) (y := 1#usize) (by simp; omega)) fun n hn => ?_)
  have hn : n.val = 13 := by rw [hn, hf]; rfl
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun k ⟨k1, k2⟩ => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Steer.rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 5#usize) fun z ⟨z1, z2⟩ => ?_)
  refine Glaze.Runs.bind (replies_runs hw x d _ ⟨k2.trans hn, fun m hm v hv => ?_⟩ _
    (five_of (z := z.val) z1 fun m => ⟨fun i hi => by rw [z2 m m.2 i hi]; decide, fun i => by rw [z2 m m.2 i i.2]; simp⟩) []) ?_
  · obtain rfl := List.eq_of_mem_replicate (k1 ▸ (List.mem_of_getElem? hv : v ∈ k.val))
    refine ⟨⟨[0, 0, 0], ?_, by simp [kAt, ofK]⟩, ?_⟩
    · have z : IsFp glaze_helped.dealt.fp.Fp.ZERO 0 := by
        unfold glaze_helped.dealt.fp.Fp.ZERO
        exact ⟨by decide, Nat.cast_zero⟩
      unfold glaze_helped.dealt.fp.Ext.ZERO
      exact .cons z (.cons z (.cons z .nil))
    · unfold glaze_helped.dealt.gf.Big.ZERO
      exact ⟨by decide, by simp [ofL, nats, Nat.ofDigits]⟩
  rintro ⟨_ | e, k', z'⟩ (e' | v) - h <;> try exact h.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure]
  show _ ⦃ _ ⦄
  step with unlock_spec hw n hn s.view ⟨k'⟩ _ h.1 ⟨z'⟩ _ h.2 as ⟨z2, hz⟩
  step with challenge_spec pick'.c_tilde.to_slice (by simp) as ⟨ch, _, c1, c2, _⟩
  rw [to_slice_val] at c2
  obtain ⟨o1, o2⟩ := Prod.mk.inj h3
  step with Glaze.Comb.offset_spec params.FORMAT pick' (o1 ▸ ZMod.val_lt _) (by have := o.2.2; omega) as ⟨su, s1, s2⟩
  have fm : params.FORMAT = .MlDsa65 := by simp [params.FORMAT]
  rw [fm] at s1 s2
  step with (show Coordinator.answered_loop1 ⟨0#usize, 5#usize⟩ co.group.val.fraction z2 ch su ⦃ _ ⦄ from
    Cb.sum_spec co.group.val.fraction z2 u _ hv.fraction hz ch c c1 c2 su (offsetVec o) (offset_small o) ⟨s1, fun l i => by
    rw [s2 l l.2 i i.2]
    simp only [Glaze.Pick.shift, Glaze.pickOf, h1, Option.map_none, Glaze.offset, o1, o2, offsetVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.ext_iff]
    have := i.2; have := ZMod.val_lt o.1
    split_ifs <;> first | rfl | (simp at * <;> omega)⟩) as ⟨w, w1, w2⟩
  refine spec_bind (Cb.finish65 hw hv pick' h2 w _ ⟨w1, w2⟩) fun r hr => (spec_ok _).2 ?_
  exact ⟨hr, fun σ hσ hA hfull => (accepts (by simpa [pk] using hv.pk) (by rw [← hr, show r = some σ from hσ]; rfl) hA hc).2 hfull⟩

end Refine.PingoHelped.Dealt
