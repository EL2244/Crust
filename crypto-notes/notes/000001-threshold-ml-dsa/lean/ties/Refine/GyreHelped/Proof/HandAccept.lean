import Refine.GyreHelped.Proof.HandCollect
import Refine.GyreHelped.Proof.Pin
/-! # The signer's side of the hand-off -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

theorem live_place_spec (l : Slice (Array U8 64#usize)) (a : Array U8 64#usize) : hand_off.live_place l a ⦃ r => r.val = l.val.idxOf a ⦄ := by
  unfold hand_off.live_place hand_off.live_place_loop
  refine index_loop _ (fun k (r : Usize) => r.val = if a ∈ l.val.take k then l.val.idxOf a else l.val.length) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [hand_off.live_place_loop.body, e, bind_tc_ok, array_eq]
    show (if r = l.len then _ else _) ⦃ _ ⦄
    rw [take_succ_at hi]
    by_cases m : a ∈ l.val.take i.val
    · have : l.val.idxOf a < l.val.length := List.idxOf_lt_length_iff.2 (List.mem_of_mem_take m)
      rw [if_pos m] at h
      rw [if_neg (show ¬ r = l.len by scalar_tac), spec_ok]
      exact ⟨_, rfl, by rw [if_pos (List.mem_append_left _ m), h]⟩
    · rw [if_neg m] at h
      rw [if_pos (show r = l.len by scalar_tac)]
      step as ⟨b, hb⟩
      split
      · have e : l.val[i.val] = a := hb ▸ of_decide_eq_true ‹_›
        refine ⟨_, rfl, ?_⟩
        rw [if_pos (by simp [e])]
        conv_rhs => rw [← List.take_append_drop i.val l.val, List.idxOf_append_of_notMem m, List.drop_eq_getElem_cons hi, e]
        simp [hi.le]
      · have e : l.val[i.val] ≠ a := fun k => ‹¬ _› (decide_eq_true (hb.trans k))
        exact ⟨_, rfl, by rw [if_neg (by simp only [List.mem_append, List.mem_singleton, m, e.symm, or_self, not_false_eq_true]), h]⟩
  · intro it it' r e h
    simp only [hand_off.live_place_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h
    split_ifs at h with m
    · exact h
    · rw [h, List.idxOf_eq_length_iff.2 m]

theorem clone_words (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem idxOf_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} (hf : Function.Injective f) (a : α) :
    ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    by_cases e : b = a
    · simp [e]
    · rw [List.map_cons, List.idxOf_cons_ne _ (hf.ne e), List.idxOf_cons_ne _ e, idxOf_map_inj hf a l]
theorem strings_idxOf {N : Usize} {v : List (Array U8 N)} {x : List Bytes} (h : Strings v x) (a : Array U8 N) :
    x.idxOf (bytes a.val) = v.idxOf a := by
  subst h
  induction v with
  | nil => rfl
  | cons b v ih =>
    by_cases e : b = a
    · simp [e]
    · have : bytes b.val ≠ bytes a.val := fun k => e (Aeneas.Std.Array.ext _ _ (bytes_injective k))
      rw [List.map_cons, List.idxOf_cons_ne _ this, List.idxOf_cons_ne _ e, ih]

theorem differ_spec (x : Array U8 32#usize) : hand_off.accept_loop2 ⟨0#usize, 32#usize⟩ x 0#u8 ⦃ d =>
    d.val = 0 ↔ bytes x.val = List.replicate 32 0 ⦄ := by
  unfold hand_off.accept_loop2
  refine index_loop _ (fun k (d : U8) => d.val = 0 ↔ ∀ j < k, x.val[j]!.val = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' d hi e h
    have hi : i.val < 32 := hi
    simp only [hand_off.accept_loop2.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨d', hd'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hd', UScalar.val_or, Nat.or_eq_zero_iff, h, Nat.forall_lt_succ_right, ha, getElem!_pos x.val i.val (by simpa using hi)]
  · intro it it' d e h
    simp only [hand_off.accept_loop2.body, e, bind_tc_ok]
    refine ⟨_, rfl, h.trans ⟨fun k => List.ext_getElem (by simp) fun j h1 h2 => Fin.ext ?_, fun k j hj => ?_⟩⟩
    · have hj : j < 32 := by simpa using h1
      have := k j hj
      rw [getElem!_pos x.val j (by simpa using hj)] at this
      simp only [bytes, List.getElem_map, byte_val, this, List.getElem_replicate]; rfl
    · have hj : j < 32 := hj
      rw [← bytes_getD, k, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]; rfl

theorem strike_spec (v : alloc.vec.Vec (Array U8 64#usize)) (live : Usize) :
    hand_off.accept_loop0 ⟨0#usize, v.len⟩ v live (alloc.vec.Vec.with_capacity _ v.len) ⦃ k => k.val = v.val.eraseIdx live.val ⦄ := by
  unfold hand_off.accept_loop0
  refine index_loop _ (fun k x => x.val = (v.val.take k).eraseIdx live.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < v.val.length := by simpa using hi
    have lx : x.val.length ≤ i.val := by rw [h]; exact (List.length_eraseIdx_le _ _).trans (by simp)
    simp only [hand_off.accept_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    show (if (i != live) = true then _ else _) ⦃ _ ⦄
    rw [take_succ_at hi]
    split
    · have ne : i.val ≠ live.val := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨x', hx'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hx', h, ha]
      rcases lt_or_gt_of_ne ne with l | l
      · rw [List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_of_length_le (by simp; omega)]
      · rw [List.eraseIdx_append_of_lt_length (by simp; omega)]
    · have eq : live.val = i.val := by scalar_tac
      rw [spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [h, List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_append_of_length_le (by simp; omega)]
      simp [eq, hi.le]
  · intro it it' x e h
    simp only [hand_off.accept_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

theorem takeBytes_inj (k : ℕ) : Function.Injective (takeBytes k) := by
  rintro ⟨⟨r, a, b, c⟩, h1, h2, h3, h4⟩ ⟨⟨r', a', b', c'⟩, h1', h2', h3', h4'⟩ e
  simp only [takeBytes, List.append_assoc] at *
  obtain ⟨rfl, e1⟩ := Request.bytes_inj h1 h1' e
  obtain ⟨rfl, e2⟩ := List.append_inj e1 (h2.trans h2'.symm)
  obtain ⟨rfl, rfl⟩ := List.append_inj e2 (h3.trans h3'.symm)
  rfl
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l m a b} (h : List.Forall₂ R l m) (k : R a b) :
    List.Forall₂ R (l ++ [a]) (m ++ [b]) := List.rel_append h (.cons k .nil)

variable [Wide] [X : Ext] {O : Oracles} (hX : Plays X O) {P : Setting}
include hX

theorem expected_spec {key} {y : HolderKey P} (hk : IsHolderKey key y) {A : List (Fin P.m)} (v : alloc.vec.Vec U32)
    (hA : nats v.val = A.map Fin.val) (me : U32) (hme : me.val = y.me) (l) {L : Dig} (hl : bytes l.val = ofFn L) (g) :
    hand_off.accept_loop1 ⟨0#usize, v.len⟩ key.helpers v me l g ⦃ x =>
      bytes x.val = (A.map fun a => mac O (y.helper a) a y.me L).foldl xor2 (bytes g.val) ⦄ := by
  unfold hand_off.accept_loop1
  have lA := nats_len hA
  obtain ⟨lH, hH⟩ := strings_at hk.helper
  refine index_loop _ (fun k x => bytes x.val = ((A.take k).map fun a => mac O (y.helper a) a y.me L).foldl xor2 (bytes g.val))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < A.length := by simpa [lA] using hi
    simp only [hand_off.accept_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_at v i (by omega) as ⟨a, ha⟩
    have ha : a.val = A[i.val].val := by rw [← nats_at hA hi, ha]
    step as ⟨a1, ha1⟩
    have ha1 : a1.val = A[i.val].val := by rw [ha1, ← ha]; simp
    step with vec_at key.helpers a1 (by rw [lH, ha1]; exact Fin.is_lt _) as ⟨k, hk'⟩
    step with mac_spec hX k a me l hl as ⟨m, hm⟩
    rw [hk', ha1, hH, hme, ha] at hm
    have inner : hand_off.accept_loop1_loop0 ⟨0#usize, 32#usize⟩ x m ⦃ r => bytes r.val = xor2 (bytes x.val) (bytes m.val) ⦄ := by
      unfold hand_off.accept_loop1_loop0
      refine spec_mono (fill_loop _ (fun b y => y = x.val[b]! ^^^ m.val[b]!) _ _ x (by simp) (by simp) ?_ ?_)
        fun r hr => xor_of_at fun b hb => hr.1 b (by simp) hb
      · intro b it it' y _ hb e _ rest
        have hb : b.val < 32 := hb
        simp only [hand_off.accept_loop1_loop0.body, e, bind_tc_ok]
        step as ⟨c, hc⟩
        step as ⟨d, hd⟩
        step as ⟨z, hz⟩
        step as ⟨y', hy'⟩
        rw [hy', UScalar.eq_of_val_eq hz, ← rest b (.inr le_rfl), hc, hd]; simp_lists
      · intro it it' y e
        simp [hand_off.accept_loop1_loop0.body, e]
    step with inner as ⟨x', hx'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx', hx, hm, take_succ_at hi, List.map_append, List.foldl_append]; rfl
  · intro it it' x e hx
    simp only [hand_off.accept_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lA])] at hx⟩

/-- The attempt in lane `s` of the group `n` at the holder with the key `y`. -/
def attemptOf (O : Oracles) (y : HolderKey P) (r : Request) (L : Dig) (n : Fq) (lane : Fin P.k → Lane) (s : Fin P.k) : Attempt P :=
  ⟨(L, .ofNat _ n.val, .ofNat _ s.val), r.S P, (lane s).d, .of (r.S P) fun c => Handoff.signerShare P.points (r.H' P)
    (fun a _ => masks O (y.helper a) a y.me L n c) y.me s⟩

theorem group_spec {key} {y : HolderKey P} (hk : IsHolderKey key y) {rq r} (hr : IsRequest rq r) (rules : r.Rules P) (l) {L : Dig}
    (hl : bytes l.val = ofFn L) (dl : Slice (alloc.vec.Vec U32)) (vd : Slice Bool) (p : Usize) (out) {n : Fq} {lane : Fin P.k → Lane}
    {prev} (hp : p.val < rq.groups.val.length) (hn : Is rq.groups.val[p.val]! n)
    (hd : (dl.val.map fun v => nats v.val) = ofFn fun s => ofFn fun c => ((lane s).2 c).val) (hv : vd.val = ofFn fun s => (lane s).1)
    (ho : List.Forall₂ IsShare out.val prev) (lo : out.val.length ≤ 2 ^ 30) : hand_off.shares_of_group key rq l dl vd p out ⦃ o =>
      List.Forall₂ IsShare o.val (prev ++ ((List.finRange P.k).filter fun s => !(lane s).1).map (attemptOf O y r L n lane)) ⦄ := by
  unfold hand_off.shares_of_group
  have hU := usize_max
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rules.facts
  have hS : nats rq.signers.val = (r.S P).map Fin.val := hr.signers.trans f1.symm
  have hA : nats rq.senders.val = (r.A P).map Fin.val := hr.senders.trans f2.symm
  have lS := nats_len hS
  have lA := nats_len hA
  obtain ⟨t1, t2, t3⟩ := P.signers
  have hk' : P.k ≤ 512 := by have := P.helpers; omega
  obtain ⟨lH, hH⟩ := strings_at hk.helper
  obtain ⟨ld, hd⟩ := map_at hd
  have lv : vd.val.length = P.k := by simp [hv]
  simp only [alloc.vec.Vec.index_slice_index]
  step as ⟨me, hme⟩
  have hme : me.val = y.me.val := by
    have := y.me.2
    rw [hme, ← hk.me, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [hk.me]; simp; omega)]
  step with vec_at rq.groups p hp as ⟨g, hg⟩
  rw [← hg] at hn
  step with width_spec rq.signers.len (by simp; omega) as ⟨w, hw⟩
  have hw : w.val = 3764 + 11 * (r.S P).length := by rw [hw, vec_len_val, lS]
  have streams : hand_off.shares_of_group_loop0 ⟨0#usize, rq.senders.len⟩ key.helpers rq.senders l me g w
      (alloc.vec.Vec.with_capacity _ rq.senders.len) ⦃ x => x.val.length = rq.senders.len.val ∧ ∀ i < rq.senders.len.val,
        ∀ h : i < (r.A P).length, Holds x.val[i]!.val ((List.range w.val).map (masks O (y.helper (r.A P)[i]) (r.A P)[i] y.me L n)) ⦄ := by
    unfold hand_off.shares_of_group_loop0
    refine push_loop _ (fun i (x : alloc.vec.Vec U32) => ∀ h : i < (r.A P).length,
      Holds x.val ((List.range w.val).map (masks O (y.helper (r.A P)[i]) (r.A P)[i] y.me L n))) _ _ (by simp) ?_ ?_
    · intro i it it' x hi e hx
      have hi : i.val < (r.A P).length := by simpa [lA] using hi
      simp only [hand_off.shares_of_group_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_at rq.senders i (by omega) as ⟨a, ha⟩
      have ha : a.val = (r.A P)[i.val].val := by rw [← nats_at hA hi, ha]
      step as ⟨a1, ha1⟩
      have ha1 : a1.val = (r.A P)[i.val].val := by rw [ha1, ← ha]; simp
      step with vec_at key.helpers a1 (by rw [lH, ha1]; exact Fin.is_lt _) as ⟨k, hk'⟩
      step with masks_spec hX k a me l g w hl hn (by omega) as ⟨m, hm⟩
      rw [hk', ha1, hH, hme, ha] at hm
      step as ⟨x', hx'⟩
      exact ⟨m, x', fun _ => hm, hx', rfl⟩
    · intro it it' x e
      simp [hand_off.shares_of_group_loop0.body, e]
  step with streams as ⟨st, ls, hst⟩
  rw [vec_len_val, lA] at ls hst
  step with lane_weights_spec rq.senders.deref vd.len (by rwa [deref_val]) f6 (by simp [lv]) as ⟨lw, hlw⟩
  have lanes : hand_off.shares_of_group_loop1 ⟨0#usize, vd.len⟩ rq.signers l dl vd out g w st lw ⦃ o =>
      List.Forall₂ IsShare o.val (prev ++ ((List.finRange P.k).filter fun s => !(lane s).1).map (attemptOf O y r L n lane)) ⦄ := by
    unfold hand_off.shares_of_group_loop1
    refine index_loop _ (fun k o => o.val.length ≤ out.val.length + k ∧ List.Forall₂ IsShare o.val
      (prev ++ (((List.finRange P.k).take k).filter fun s => !(lane s).1).map (attemptOf O y r L n lane))) _ _ _ _ (by simp)
      (by simpa using ho) ?_ ?_
    · intro s it it' o hs e ⟨h1, h2⟩
      have hs : s.val < P.k := by simpa [lv] using hs
      simp only [hand_off.shares_of_group_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with slice_at vd s (by omega) as ⟨f, hf⟩
      have hf : f = (lane ⟨s, hs⟩).1 := by rw [hf, hv, getElem!_pos _ s.val (by simpa using hs), List.getElem_ofFn]
      rw [take_succ_at (by simpa using hs), List.getElem_finRange, List.filter_append, List.map_append, ← List.append_assoc,
        show Fin.cast List.length_finRange ⟨s.val, by simpa using hs⟩ = ⟨s.val, hs⟩ from rfl]
      split
      · rw [spec_ok]
        exact ⟨_, rfl, by omega, by simpa [← hf, ‹f = true›] using h2⟩
      · step with vec_at lw s (by rw [hlw.1]; exact hs) as ⟨row, hrow⟩
        rw [hrow]
        step with interpolate_spec hlw f6 ⟨s, hs⟩ st.deref 0#usize w (fun b c => masks O (y.helper b) b y.me L n c)
          (by rw [deref_val, ls]) (fun i hi => by
            have := hst i hi hi
            rw [deref_val, this.range_len]
            exact ⟨by simp, fun c hc => by simpa using this.range_get hc⟩) as ⟨v, hv'⟩
        simp only [clone_words, bind_tc_ok]
        step as ⟨ln, hln⟩
        step with slice_at dl s (by omega) as ⟨d, hd'⟩
        step as ⟨o', ho'⟩
        refine ⟨_, rfl, by simp [ho']; omega, ?_⟩
        have : f = false := by simpa using ‹¬ f = true›
        rw [ho', List.filter_cons_of_pos (by simp [← hf, this])]
        refine forall₂_snoc h2 ⟨⟨hl, ?_, ?_⟩, hS, ?_, ?_, f5, f3, fun c => ?_⟩
        · exact hn.trans (Nat.mod_eq_of_lt (n.val_lt.trans (by decide))).symm
        · show ln.val = s.val % 2 ^ 32
          rw [hln, UScalar.cast_val_eq]; rfl
        · show nats d.val = _
          rw [hd', hd ⟨s, hs⟩, List.map_ofFn]
          refine congrArg ofFn (funext fun c => ?_)
          exact (ZMod.val_cast_of_lt (((lane ⟨s, hs⟩).2 c).2.trans (by decide))).symm
        · show Holds v.val (Share.flat (r.S P) (.of (r.S P) _))
          rw [Share.flat_of f5, ← hw]; exact hv'
        · show (((((lane ⟨s, hs⟩).2 c).val : ℕ) : Fq)).val < 1024
          rw [ZMod.val_cast_of_lt (((lane ⟨s, hs⟩).2 c).2.trans (by decide))]; exact Fin.is_lt _
    · intro it it' o e h
      simp only [hand_off.shares_of_group_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, by have := h.2; rwa [List.take_of_length_le (by simp [lv])] at this⟩
  step with lanes as ⟨o, ho'⟩
  have wipe : hand_off.shares_of_group_loop2 ⟨0#usize, st.len⟩ st ⦃ _ => True ⦄ := by
    unfold hand_off.shares_of_group_loop2
    refine index_loop _ (fun _ x => x.val.length = st.val.length) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' x hi e hx
      have hi : i.val < st.val.length := by simpa using hi
      simp only [hand_off.shares_of_group_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
      step as ⟨u, back, _, hback⟩
      simp only [wipe_words, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simp [hback, hx]⟩
    · intro it it' x e _
      simp [hand_off.shares_of_group_loop2.body, e]
  step with wipe
  exact ho'

theorem accept_spec {p} (hp : IsPublic p P) {key} {y : HolderKey P} (hk : IsHolderKey key y) (nonces) {live} (hn : Strings nonces.val live)
    (b : Slice U8) (hb : Small b.val) : hand_off.accept p key nonces b ⦃ r nonces' =>
      Gives (fun v l => List.Forall₂ IsShare v.val l) r (accept O y live (bytes b.val)).1 ∧
        Strings nonces'.val (accept O y live (bytes b.val)).2 ⦄ := by
  unfold hand_off.accept accept
  rw [hk.serves hp, bind_tc_ok, if_pos rfl]
  have hU := usize_max
  obtain ⟨s1, s2, -, -, s5, -⟩ := hp.sizes
  have hk' : P.k ≤ 512 := by have := P.helpers; omega
  step as ⟨r0, h0⟩
  step with read_spec r0 h0 as ⟨x1, r2, h1⟩
  refine try_reads h1 (fun rq r rest1 hd fits e1 a1 => ?_) fun no => ?_
  swap
  · rw [read_none fun x e => no x.1.1 _ x.2.1 (by rw [← e, takeBytes]; simp only [List.append_assoc]; rfl)]
    simp only [residual_eq, bind_tc_ok, spec_ok]; exact ⟨rfl, hn⟩
  simp only
  have pre1 (x) (e : takeBytes P.k x = bytes b.val) : x.1.1 = r ∧ x.1.2.1 ++ (x.1.2.2.1 ++ x.1.2.2.2) = rest1 := by
    rw [e1, takeBytes] at e
    simp only [List.append_assoc] at e
    exact Request.bytes_inj x.2.1 fits e
  step with digest_spec r2 a1 as ⟨x2, r4, h2⟩
  refine try_reads h2 (fun rid rids rest2 hrid orid e2 a2 => ?_) fun no => ?_
  swap
  · rw [read_none fun x e => no _ _ x.2.2.1 (pre1 x e).2.symm]
    simp only [residual_eq, bind_tc_ok, spec_ok]; exact ⟨rfl, hn⟩
  simp only [id] at e2 ⊢
  have pre2 (x) (e : takeBytes P.k x = bytes b.val) : x.1.2.2.1 ++ x.1.2.2.2 = rest2 :=
    (List.append_inj ((pre1 x e).2.trans e2) (x.2.2.1.trans orid.symm)).2
  have lg := hd.groups.length
  have g1 := fits.1
  have big : r.groups.length * P.k ≤ 1024 * 512 := Nat.mul_le_mul g1 hk'
  step with Usize.mul_spec as ⟨i1, hi1⟩
  rw [vec_len_val, lg, s5] at hi1
  step as ⟨i2, hi2⟩
  step with Usize.mul_spec as ⟨i3, hi3⟩
  rw [hi1, hi2] at hi3
  step with bytes_spec r4 i3 a2 (by omega) as ⟨x3, r6, h3⟩
  refine try_reads h3 (fun sh shs rest3 hsh osh e3 a3 => ?_) fun no => ?_
  swap
  · rw [read_none fun x e => no _ _ (by rw [x.2.2.2.1, (pre1 x e).1, hi3]) (pre2 x e).symm]
    simp only [residual_eq, bind_tc_ok, spec_ok]; exact ⟨rfl, hn⟩
  simp only [id] at e3 ⊢
  have pre3 (x) (e : takeBytes P.k x = bytes b.val) : x.1.2.2.2 = rest3 :=
    (List.append_inj ((pre2 x e).trans e3) (by rw [x.2.2.2.1, (pre1 x e).1, osh, hi3])).2
  step with short_spec r6 a3 as ⟨x4, r8, h4⟩
  refine try_reads h4 (fun gv given rest4 hgv ogv e4 a4 => ?_) fun no => ?_
  swap
  · rw [read_none fun x e => no _ [] x.2.2.2.2 (by rw [← pre3 x e]; simp)]
    simp only [residual_eq, bind_tc_ok, spec_ok]; exact ⟨rfl, hn⟩
  simp only [id] at e4 ⊢
  step with end_spec r8 a4 as ⟨z, hz⟩
  split_ifs at hz with k0
  swap
  · rw [hz, branch_err, read_none fun x e => k0 (List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length ((pre3 x e).trans e4)
      rw [x.2.2.2.2, List.length_append] at this; omega))]
    simp only [residual_eq, bind_tc_ok, spec_ok]; exact ⟨rfl, hn⟩
  subst k0
  rw [hz, branch_ok, show bytes b.val = takeBytes P.k ⟨(r, rids, shs, given), fits, orid, osh.trans hi3, ogv⟩ by
    rw [e1, e2, e3, e4, takeBytes]; simp, read_enc fun y e => takeBytes_inj _ e]
  simp only [bind_tc_ok]
  step with rules_spec hp hd (small_of_le fits.2.2.1) as ⟨v, hv⟩
  by_cases rules : r.Rules P
  swap
  · rw [hv, if_neg rules, if_pos fun k : _ ∧ _ => rules k.1]
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; exact ⟨rfl, hn⟩
  rw [hv, if_pos rules]
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rules.facts
  have hS : nats rq.signers.val = (r.S P).map Fin.val := hd.signers.trans f1.symm
  have hA : nats rq.senders.val = (r.A P).map Fin.val := hd.senders.trans f2.symm
  have lS := nats_len hS
  obtain ⟨t1, t2, t3⟩ := P.signers
  step as ⟨me, hme⟩
  have hme : me.val = y.me.val := by
    have := y.me.2
    rw [hme, ← hk.me, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [hk.me]; simp; omega)]
  step as ⟨i, hi⟩
  have hi : i.val = (r.S P).idxOf y.me := by
    rw [hi, deref_val, ← idxOf_map_inj (f := fun a : U32 => a.val) (fun a b e => by scalar_tac),
      ← idxOf_map_inj Fin.val_injective, ← hS, hme]
    rfl
  split
  · have : y.me ∉ r.S P := List.idxOf_eq_length_iff.1 (by scalar_tac)
    rw [if_pos fun k : _ ∧ _ => this k.2, spec_ok]; exact ⟨rfl, hn⟩
  have mem : y.me ∈ r.S P := by_contra fun k => ‹¬ _› (by have := List.idxOf_eq_length_iff.2 k; scalar_tac)
  have lt : i.val < (r.S P).length := hi ▸ List.idxOf_lt_length_iff.2 mem
  rw [if_neg (not_not.2 ⟨rules, mem⟩)]
  step with read_shown_spec p.lanes rq.groups.len sh s5 (show _ = r.groups.length by simp [lg]) (by omega) g1 as ⟨w, hw⟩
  rw [hsh] at hw
  rcases e : read (shownBytes (g := r.groups.length) (k := P.k)) shs with _ | lane <;> rw [e] at hw <;>
    rcases w with sv | err <;> simp only [Option.elim, Gives] at hw
  · subst hw
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; exact ⟨rfl, hn⟩
  simp only [branch_ok, bind_tc_ok]
  have ln : rq.nonces.val.length = (r.S P).length := by
    rw [f3, ← rules.2.2.1, ← fits.2.2.2.2.1, ← hd.nonces, List.length_map]
  step as ⟨a, ha⟩
  have ha : bytes a.val = r.nonces.getD ((r.S P).idxOf y.me) [] := by
    rw [← hd.nonces, ← hi, ha, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
  step with live_place_spec nonces.deref a as ⟨lp, hlp⟩
  rw [deref_val, ← strings_idxOf hn, ha] at hlp
  generalize r.nonces.getD ((r.S P).idxOf y.me) [] = nonce at hlp
  have ll : nonces.val.length = live.length := by rw [← hn, List.length_map]
  split
  · have : nonce ∉ live := List.idxOf_eq_length_iff.1 (by scalar_tac)
    rw [if_pos this, spec_ok]; exact ⟨rfl, hn⟩
  have mem' : nonce ∈ live := by_contra fun k => ‹¬ _› (by have := List.idxOf_eq_length_iff.2 k; scalar_tac)
  rw [if_neg (not_not.2 mem')]
  step with strike_spec nonces lp as ⟨kept, hkept⟩
  have struck : Strings kept.val (live.erase nonce) := by
    rw [List.erase_eq_eraseIdx_of_idxOf hlp.symm, Strings, hkept, ← List.eraseIdx_map, hn]
  step with label_of_spec hX rid sh hp hd fits (by rw [Small, ← bytes_length, hsh]; omega) as ⟨l, hl⟩
  rw [hrid, hsh] at hl
  generalize labelOf O P rids r shs = L at hl ⊢
  step with expected_spec hX hk rq.senders hA me hme l hl gv as ⟨ex, hex⟩
  step with differ_spec ex as ⟨df, hdf⟩
  rw [hex, hgv, ← xor2_zero ogv, foldl_xor2, xor2_eq_zero ogv (foldl_xor2_length _ _ (by simp) fun x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact mac_length ..), ← xorAll_eq] at hdf
  simp only [ct.open, bind_tc_ok]
  split
  · rw [if_pos fun k => by have := hdf.2 k; scalar_tac, spec_ok]; exact ⟨rfl, struck⟩
  rw [if_neg (not_not.2 (hdf.1 (by clear hdf; scalar_tac)))]
  obtain ⟨ld, hdl⟩ := map_at hw.1
  obtain ⟨lv, hvd⟩ := map_at hw.2
  let G (j : Fin r.groups.length) := ((List.finRange P.k).filter fun s => !(lane j s).1).map (attemptOf O y r L r.groups[j] (lane j))
  have all : hand_off.accept_loop3 ⟨0#usize, rq.groups.len⟩ key.me key.kid key.s1 key.sigma key.k key.holders key.helpers key.pin rq.groups rq.signers
      rq.nonces rq.level rq.senders sv.d_low sv.void l (alloc.vec.Vec.new _) ⦃ o =>
        List.Forall₂ IsShare o.val ((List.finRange _).flatMap G) ⦄ := by
    unfold hand_off.accept_loop3
    refine index_loop _ (fun k o => List.Forall₂ IsShare o.val (((List.finRange _).take k).flatMap G) ∧ o.val.length ≤ k * 512) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro j it it' o hj e ⟨k1, k2⟩
      have hj : j.val < r.groups.length := by simpa [lg] using hj
      simp only [hand_off.accept_loop3.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_at sv.d_low j (by omega) as ⟨u, hu⟩
      step with vec_at sv.void j (by omega) as ⟨u', hu'⟩
      step with group_spec hX hk hd rules l hl u.deref u'.deref j o (lane := lane ⟨j, hj⟩) (by omega) (hd.groups.get hj)
        (by rw [deref_val, hu]; exact hdl ⟨j, hj⟩) (by rw [deref_val, hu']; exact hvd ⟨j, hj⟩) k1 (by omega) as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [take_succ_at (by simpa using hj), List.flatMap_append, List.flatMap_singleton, List.getElem_finRange]
        exact ho'
      · have := (List.length_filter_le (fun s => !(lane ⟨j, hj⟩ s).1) (List.finRange P.k)).trans_eq List.length_finRange
        rw [ho'.length_eq, List.length_append, ← k1.length_eq, List.length_map]
        omega
    · intro it it' o e h
      simp only [hand_off.accept_loop3.body, e, bind_tc_ok]
      exact ⟨_, rfl, by have := h.1; rwa [List.take_of_length_le (by simp [lg])] at this⟩
  step with all as ⟨o, ho⟩
  exact ⟨ho, struck⟩
end Refine.GyreHelped.Hand
