import Refine.GyreHelped.Proof.HandSend
import Refine.GyreHelped.Proof.Pin
/-! # The sender's message -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

instance : Inhabited circuit.Ready := ⟨⟨default, default, default, default, default, default, .repeat _ 0#u8⟩⟩
theorem mac_length (O k a j l) : (mac O k a j l).length = 32 := List.length_ofFn
theorem take_succ_at {α : Type} {l : List α} {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
theorem extend_words (v : alloc.vec.Vec U32) (s : Slice U32) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s ⦃ r => r.val = v.val ++ s.val ⦄ := extend_spec' _ (fun _ => rfl) v s h
theorem holds_self {l x} (h : Holds l x) : Holds l ((List.range x.length).map fun c => x.getD c 0) := by
  convert h using 1
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]

theorem subtract_spec {n : ℕ} {f g : ℕ → Fq} (out pad : alloc.vec.Vec U32) (ho : Holds out.val ((List.range n).map f))
    (hp : Holds pad.val ((List.range n).map g)) : hand_off.Sender.sent_loop1_loop0 ⟨0#usize, out.len⟩ out pad ⦃ r =>
      Holds r.val ((List.range n).map fun c => f c - g c) ⦄ := by
  unfold hand_off.Sender.sent_loop1_loop0
  have lo := ho.range_len
  have lp := hp.range_len
  refine index_loop _ (fun k x => x.val.length = n ∧ ∀ c < n, Is x.val[c]! (if c < k then f c - g c else f c)) _ _ _ _ (by simp)
    ⟨lo, fun c hc => by simpa using ho.range_get hc⟩ ?_ ?_
  · intro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < n := by simpa [lo] using hi
    simp only [hand_off.Sender.sent_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_at x i (by omega) as ⟨a, ha⟩
    step with vec_at pad i (by omega) as ⟨b, hb⟩
    have k1 := h2 i hi
    rw [if_neg (by omega), ← ha] at k1
    step with sub_is k1 (hb ▸ hp.range_get hi) as ⟨z, hz⟩
    step as ⟨o, back, ho', hback⟩
    refine ⟨_, rfl, by rw [hback]; simpa using h1, fun c hc => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    by_cases hj : c = i.val
    · rw [List.set_getElem!_eq _ _ _ _ ⟨by omega, by omega⟩, if_pos (by omega), hj]; exact hz
    · rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
      have := h2 c hc
      by_cases hl : c < i.val
      · rwa [if_pos hl, ← if_pos (show c < i.val + 1 by omega) (t := f c - g c) (e := f c)] at this
      · rwa [if_neg hl, ← if_neg (show ¬ c < i.val + 1 by omega) (t := f c - g c) (e := f c)] at this
  · intro it it' x e ⟨h1, h2⟩
    simp only [hand_off.Sender.sent_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, holds_range h1 fun c hc => by have := h2 c hc; rwa [if_pos (by simpa [lo] using hc)] at this⟩

variable [Wide] [X : Ext] {O : Oracles} (hX : Plays X O) {P : Setting}
include hX

theorem sent_spec {x : hand_off.Sender} (s : Sender P) {rq r} (l) {d : Dig} (p : Usize) {n : Fq} {g : Ready P.k}
    (hk : IsHelperKey x.key s.key) (hr : IsRequest rq r) (rules : r.Rules P) (hl : bytes l.val = ofFn d)
    (hp : p.val < rq.groups.val.length) (hn : Is rq.groups.val[p.val]! n) (hg : n.val < x.groups.val.length)
    (hg' : IsReady x.groups.val[n.val]! g) : x.sent rq l p ⦃ v => Holds v.val (s.sent O r d n g) ⦄ := by
  unfold hand_off.Sender.sent
  have hU := usize_max
  obtain ⟨f1, -, f3, -, f5, -⟩ := rules.facts
  have hS : nats rq.signers.val = (r.S P).map Fin.val := hr.signers.trans f1.symm
  have lS := nats_len hS
  obtain ⟨t1, t2, t3⟩ := P.signers
  obtain ⟨lK, hK⟩ := forall₂_fin.1 hk.K
  obtain ⟨lH, hH⟩ := strings_at hk.holder
  simp only [alloc.vec.Vec.index_slice_index, wipe_words, wipe_elems, bind_tc_ok]
  step with vec_at rq.groups p hp as ⟨gn, hgn⟩
  rw [← hgn] at hn
  step as ⟨i, hi⟩
  have hi : i.val = n.val := by rw [hi, ← hn]; simp
  step with vec_at x.groups i (by omega) as ⟨G, hG⟩
  rw [← hi, ← hG] at hg'
  step with pack_digits_spec _ hg'.e.deref as ⟨e, he⟩
  step with width_spec rq.signers.len (by simp; omega) as ⟨w, hw⟩
  have l1 := hg'.xi.len
  have l2 := hg'.x'.len
  have l3 := he.len
  step with extend_words (alloc.vec.Vec.with_capacity U32 w) G.xi.deref (by simp) as ⟨o1, ho1⟩
  rw [with_capacity_val, List.nil_append, deref_val] at ho1
  step with extend_words o1 G.x.deref (by rw [ho1, deref_val]; omega) as ⟨o2, ho2⟩
  rw [ho1, deref_val] at ho2
  step with extend_words o2 e.deref (by rw [ho2, deref_val, List.length_append]; omega) as ⟨o3, ho3⟩
  rw [ho2, deref_val] at ho3
  step with pack_mask_spec _ hg'.m.deref as ⟨m, hm⟩
  have l4 := hm.len
  step with extend_words o3 m.deref (by rw [ho3, deref_val, List.length_append, List.length_append]; omega) as ⟨o4, ho4⟩
  rw [ho3, deref_val] at ho4
  have h4 := ((hg'.xi.append hg'.x').append he).append hm
  rw [← ho4] at h4
  have l5 : o4.val.length = 3764 := by rw [ho4]; simp only [List.length_append]; omega
  step with vector_spec _ _ _ he.deref hg'.xi.deref hg'.x'.deref as ⟨v0, hv0⟩
  generalize hB : ofFn g.xi ++ ofFn g.x ++ ofFn (Layer.packE g.e) ++ ofFn (packMask g.m) = B at h4
  let T : Fin P.N → F11 := (g.outputs s.key.K).2.2.2.2
  have tags : hand_off.Sender.sent_loop0 ⟨0#usize, rq.signers.len⟩ x.key rq.signers o4 v0 ⦃ k o =>
      k = x.key ∧ Holds o.val (B ++ flatF (r.S P) T) ⦄ := by
    unfold hand_off.Sender.sent_loop0
    refine index_loop _ (fun k o => Holds o.val (B ++ flatF ((r.S P).take k) T)) _ _ _ _ (by simp) (by simpa [flatF] using h4) ?_ ?_
    · intro j it it' o hj e ho
      have hj : j.val < (r.S P).length := by simpa [lS] using hj
      have lo := ho.length
      rw [List.length_append, flatF_length, List.length_take, ← h4.length] at lo
      simp only [hand_off.Sender.sent_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_at rq.signers j (by omega) as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      have ha1 : a1.val = (r.S P)[j.val].val := by rw [ha1, ← nats_at hS hj, ha]; simp
      step with vec_at x.key.k a1 (by rw [lK, ha1]; exact Fin.is_lt _) as ⟨K, hK'⟩
      have hKj := hK (r.S P)[j.val]
      rw [← ha1, ← hK'] at hKj
      step with inner_spec K.deref v0.deref (by rwa [deref_val]) (by rwa [deref_val]) as ⟨tag, htag⟩
      step with push_to_spec tag o (by omega) as ⟨o', ho'⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho', take_succ_at hj, flatF, List.flatMap_append, ← List.append_assoc, List.flatMap_singleton]
      exact ho.append htag
    · intro it it' o e ho
      simp only [hand_off.Sender.sent_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by simp [lS])] at ho⟩
  step with tags as ⟨k', o5, hk', h5⟩
  subst hk'
  have eB : B ++ flatF (r.S P) T = (g.outputs s.key.K).flat (r.S P) := by rw [← hB]; rfl
  have h5 := holds_self (eB ▸ h5)
  rw [Share.flat_length, f3] at h5
  step as ⟨me, hme⟩
  have hme : me.val = s.key.me.val := by
    have := s.key.me.2
    have := P.helpers
    rw [hme, ← hk.me, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [hk.me]; simp; omega)]
  unfold hand_off.Sender.sent_loop1
  let M (j c : ℕ) : Fq := if h : j < (r.S P).length then masks O (s.key.holder (r.S P)[j]) s.key.me (r.S P)[j] d n c else 0
  refine index_loop _ (fun k o => Holds o.val ((List.range (3764 + 11 * P.T)).map fun c =>
    ((g.outputs s.key.K).flat (r.S P)).getD c 0 - ∑ j ∈ range k, M j c)) _ _ _ _ (by simp) (by simpa using h5) ?_ ?_
  · intro j it it' o hj e ho
    have hj : j.val < (r.S P).length := by simpa [lS] using hj
    have lo := ho.range_len
    simp only [hand_off.Sender.sent_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, wipe_words]
    step with vec_at rq.signers j (by omega) as ⟨a, ha⟩
    have ha : a.val = (r.S P)[j.val].val := by rw [← nats_at hS hj, ha]
    step as ⟨a1, ha1⟩
    have ha1 : a1.val = (r.S P)[j.val].val := by rw [ha1, ← ha]; simp
    step with vec_at x.key.holders a1 (by rw [lH, ha1]; exact Fin.is_lt _) as ⟨key, hkey⟩
    step with masks_spec hX key me a l gn o.len hl hn (by simp; omega) as ⟨pad, hpad⟩
    rw [vec_len_val, lo, hkey, ha1, hH, hme, ha] at hpad
    step with subtract_spec o pad ho hpad as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    convert ho' using 3
    rw [sum_range_succ, sub_sub]
    simp only [M, dif_pos hj]
  · intro it it' o e ho
    simp only [hand_off.Sender.sent_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    convert ho using 1
    refine List.map_congr_left fun c _ => ?_
    have : ∑ j : Fin (r.S P).length, M j c = ∑ j : Fin (r.S P).length, masks O (s.key.holder (r.S P)[j]) s.key.me (r.S P)[j] d n c :=
      sum_congr rfl fun j _ => by simp only [M, dif_pos j.2]; rfl
    rw [Handoff.message, vec_len_val, lS, ← Fin.sum_univ_eq_sum_range (fun j => M j c), this]

omit [Wide] X hX in
theorem spent_len {x : hand_off.Sender} {s : Sender P} (hx : IsSender x s) :
    x.groups.val.length = s.groups.length ∧ x.spent.val.length = s.groups.length := ⟨hx.groups.length_eq, by simp [hx.spent]⟩

omit X hX in
/-- The first loop: whether all named groups exist, whether none is marked, and their public part. -/
theorem named_spec {x : hand_off.Sender} {s : Sender P} (hx : IsSender x s) {v : alloc.vec.Vec U32} {ns : List Fq} (hv : Holds v.val ns)
    (hn : ns.length ≤ 1024) (o : Bool) : hand_off.Sender.hand_off_loop0 ⟨0#usize, v.len⟩ x.groups x.spent v o true (alloc.vec.Vec.new U8)
      ⦃ a b shown => (a = true ↔ o = true ∧ ∀ n ∈ ns, n.val < s.groups.length) ∧
        (b = true ↔ ∀ n ∈ ns, ∀ g, s.groups[n.val]? = some g → g.2 = false) ∧ Small shown.val ∧
        bytes shown.val = (ns.filterMap fun n => s.groups[n.val]?.map fun g => (n, g.1)).flatMap (·.2.shown) ⦄ := by
  unfold hand_off.Sender.hand_off_loop0
  have hU := usize_max
  obtain ⟨l1, l2⟩ := spent_len hx
  have lv := hv.length
  have hk : P.k ≤ 512 := by have := P.helpers; omega
  refine index_loop _ (fun k (z : Bool × Bool × alloc.vec.Vec U8) => (z.1 = true ↔ o = true ∧ ∀ n ∈ ns.take k, n.val < s.groups.length) ∧
    (z.2.1 = true ↔ ∀ n ∈ ns.take k, ∀ g, s.groups[n.val]? = some g → g.2 = false) ∧ z.2.2.val.length ≤ k * (512 * 3073) ∧
    bytes z.2.2.val = ((ns.take k).filterMap fun n => s.groups[n.val]?.map fun g => (n, g.1)).flatMap (·.2.shown)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' ⟨a, b, y⟩ hi e ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    have hi : i.val < ns.length := by simpa [lv] using hi
    simp only [hand_off.Sender.hand_off_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_at v i (by omega) as ⟨n, hn'⟩
    step as ⟨g, hg⟩
    have hg : g.val = ns[i.val].val := by rw [hg, ← hv.get hi, hn']; simp
    split
    · have no' : ¬ ns[i.val].val < s.groups.length := by rw [← hg, ← l1]; clear h3; scalar_tac
      have no : s.groups[ns[i.val].val]? = none := List.getElem?_eq_none (by omega)
      refine ⟨_, rfl, ?_, ?_, h3.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
      · simp only [take_succ_at hi, List.forall_mem_append, List.forall_mem_singleton, no']; simp
      · simp only [take_succ_at hi, List.forall_mem_append, List.forall_mem_singleton, no, h2]; simp
      · simp only [take_succ_at hi, List.filterMap_append, List.filterMap_cons, no, h4]; simp
    · have lt : ns[i.val].val < s.groups.length := by rw [← hg, ← l1]; clear h3; scalar_tac
      have yes : s.groups[ns[i.val].val]? = some s.groups[ns[i.val].val] := List.getElem?_eq_getElem lt
      refine spec_bind (Pₘ := fun f => f = true ↔ b = true ∧ s.groups[ns[i.val].val].2 = false) ?_ fun f hf => ?_
      · split
        · step with vec_at x.spent g (by omega) as ⟨c, hc⟩
          rw [hx.spent, hg, getElem!_pos _ _ (by simpa using lt), List.getElem_map] at hc
          simp [*]
        · simp [*]
      step with vec_at x.groups g (by omega) as ⟨G, hG⟩
      have hr : IsReady G s.groups[ns[i.val].val].1 := by rw [hG, hg]; exact forall₂_at hx.groups lt
      step with shown_spec hr (by omega) as ⟨w, hw⟩
      have lw : w.val.length ≤ 512 * 3073 := by
        have := congrArg List.length hw
        rw [bytes_length, Ready.shown, shownBytes_length] at this
        omega
      step with extend_spec y w.deref (by rw [deref_val]; omega) as ⟨y', hy'⟩
      rw [deref_val] at hy'
      refine ⟨_, rfl, ?_, ?_, by simp only [hy', List.length_append]; omega, ?_⟩
      · simp only [take_succ_at hi, List.forall_mem_append, List.forall_mem_singleton, lt, h1]; simp
      · simp only [take_succ_at hi, List.forall_mem_append, List.forall_mem_singleton, yes, hf, h2]; simp
      · simp only [take_succ_at hi, List.filterMap_append, List.filterMap_cons, yes, hy', bytes_append, h4, hw]; simp
  · rintro it it' ⟨a, b, y⟩ e h
    simp only [hand_off.Sender.hand_off_loop0.body, e, bind_tc_ok]
    rw [vec_len_val, lv, List.take_length] at h
    exact ⟨_, rfl, h.1, h.2.1, by have := h.2.2.1; simp only [Small] at this ⊢; omega, h.2.2.2⟩

omit [Wide] X hX in
theorem sent_length (s : Sender P) (r d n g) : (s.sent O r d n g).length = P.width := by simp [Sender.sent]

theorem hand_off_spec {p} (hp : IsPublic p P) {x : hand_off.Sender} {s : Sender P} (hx : IsSender x s) (b : Slice U8) (hb : Small b.val) :
    x.hand_off p b ⦃ r x' => Gives Sent r (s.handOff O (bytes b.val)).1 ∧ IsSender x' (s.handOff O (bytes b.val)).2 ⦄ := by
  unfold hand_off.Sender.hand_off Sender.handOff
  have hU := usize_max
  have same : p.kid = x.kid ↔ P.kid = s.kid := by
    rw [← hp.kid, ← hx.kid, bytes_inj]; exact ⟨fun t => t ▸ rfl, Aeneas.Std.Array.ext _ _⟩
  rw [array_ne, bind_tc_ok]
  by_cases kid : P.kid = s.kid
  swap
  · rw [if_pos (by simpa [same] using kid), if_pos kid]; exact (spec_ok _).2 ⟨rfl, hx⟩
  rw [if_neg (by simpa [same] using kid), if_neg (not_not.2 kid), hx.key.serves hp, bind_tc_ok, if_pos rfl]
  step with decode_spec b hb as ⟨d, hd⟩
  rcases e : readRequest (bytes b.val) with _ | r <;> rw [e] at hd <;> rcases d with rq | err <;> simp only [Option.elim, Gives] at hd
  · subst hd
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]
    exact ⟨rfl, hx⟩
  have fits := (readRequest_some e).1
  simp only [branch_ok, bind_tc_ok]
  step with rules_spec hp hd (small_of_le fits.2.2.1) as ⟨y, hy⟩
  by_cases rules : r.Rules P
  swap
  · rw [hy, if_neg rules, if_neg fun k => rules k.1]
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]
    exact ⟨rfl, hx⟩
  rw [hy, if_pos rules]
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rules.facts
  have hS : nats rq.signers.val = (r.S P).map Fin.val := hd.signers.trans f1.symm
  have hA : nats rq.senders.val = (r.A P).map Fin.val := hd.senders.trans f2.symm
  have lS := nats_len hS
  obtain ⟨t1, t2, t3⟩ := P.signers
  obtain ⟨s1, s2, -⟩ := hp.sizes
  obtain ⟨l1, l2⟩ := spent_len hx
  obtain ⟨lH, hH⟩ := strings_at hx.key.holder
  have lg := hd.groups.length
  have g1 := fits.1
  step as ⟨me, hme⟩
  have hme : me.val = s.key.me.val := by
    have := s.key.me.2
    have := P.helpers
    rw [hme, ← hx.key.me, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [hx.key.me]; simp; omega)]
  step as ⟨i, hi⟩
  have mem : i < rq.senders.len ↔ s.key.me ∈ r.A P := by
    rw [show i < rq.senders.len ↔ i.val < rq.senders.val.length by simp, hi, deref_val, List.idxOf_lt_length_iff,
      ← List.mem_map_of_injective (f := fun a : U32 => a.val) fun a b e => by scalar_tac, ← List.mem_map_of_injective Fin.val_injective,
      ← hA, hme]
    rfl
  step with named_spec hx hd.groups g1 as ⟨o1, o2, shown, h1, h2, h3, h4⟩
  rw [decide_eq_true_eq, mem] at h1
  have both : (o1 = true ∧ o2 = true) ↔ s.key.me ∈ r.A P ∧ ∀ n ∈ r.groups, ∃ g, s.groups[n.val]? = some (g, false) := by
    rw [h1, h2, and_assoc]
    refine and_congr_right fun _ => ⟨fun k n hn => ?_, fun k => ⟨fun n hn => ?_, fun n hn g e => ?_⟩⟩
    · have := List.getElem?_eq_getElem (k.1 n hn)
      exact ⟨_, this.trans (congrArg some (Prod.ext rfl (k.2 n hn _ this)))⟩
    · obtain ⟨g, e⟩ := k n hn
      exact (List.getElem?_eq_some_iff.1 e).1
    · obtain ⟨g', e'⟩ := k n hn
      rw [e'] at e; cases e; rfl
  split
  swap
  · rw [if_neg fun k => ‹¬ _› (both.2 k.2).1, spec_ok]; exact ⟨rfl, hx⟩
  split
  swap
  · rw [if_neg fun k => ‹¬ _› (both.2 k.2).2, spec_ok]; exact ⟨rfl, hx⟩
  have good := both.1 ⟨‹_›, ‹_›⟩
  rw [if_pos ⟨rules, good⟩]
  step with label_of_spec hX x.rid shown.deref hp hd fits (by rwa [deref_val]) as ⟨l, hl⟩
  rw [deref_val, h4, hx.rid] at hl
  generalize labelOf O P s.rid r _ = L at hl ⊢
  step with width_spec p.threshold (by omega) as ⟨w, hw⟩
  have : rq.groups.val.length * w.val ≤ 1024 * 20000 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨c, hc⟩
  let F (n : Fq) := s.groups[n.val]?.map fun g => (n, g.1)
  have vals : hand_off.Sender.hand_off_loop1 ⟨0#usize, rq.groups.len⟩ x.key.me x.key.kid x.key.k x.key.holders x.key.peers x.key.pin x.kid x.rid x.groups x.spent
      rq.groups rq.signers rq.nonces rq.level rq.senders l (alloc.vec.Vec.with_capacity U32 c) ⦃ sp v =>
        sp.val = s.groups.mapIdx (fun i g => g.2 || decide (∃ n ∈ r.groups, n.val = i)) ∧
        Holds v.val ((r.groups.filterMap F).flatMap fun z => s.sent O r L z.1 z.2) ∧ v.val.length ≤ 1024 * 20000 ⦄ := by
    unfold hand_off.Sender.hand_off_loop1
    refine index_loop _ (fun k (z : alloc.vec.Vec Bool × alloc.vec.Vec U32) =>
      z.1.val = s.groups.mapIdx (fun i g => g.2 || decide (∃ n ∈ r.groups.take k, n.val = i)) ∧
      Holds z.2.val (((r.groups.take k).filterMap F).flatMap fun z => s.sent O r L z.1 z.2) ∧ z.2.val.length ≤ k * 20000) _ _ _ _
      (by simp) ⟨?_, by simp [Holds, nats], by simp⟩ ?_ ?_
    · rw [hx.spent]
      exact List.ext_getElem (by simp) fun i _ _ => by simp
    · rintro j it it' ⟨sp, v⟩ hj e ⟨k1, k2, k3⟩
      simp only at k1 k2 k3
      have hj : j.val < r.groups.length := by simpa [lg] using hj
      obtain ⟨G, hG⟩ := good.2 _ (List.getElem_mem hj)
      obtain ⟨lt, hG'⟩ := List.getElem?_eq_some_iff.1 hG
      have lsp : sp.val.length = s.groups.length := by simp [k1]
      simp only [hand_off.Sender.hand_off_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, wipe_words]
      step with vec_at rq.groups j (by omega) as ⟨n, hn⟩
      step as ⟨g, hg⟩
      have hg : g.val = r.groups[j.val].val := by rw [hg, ← hd.groups.get hj, hn]; simp
      step as ⟨old, back, _, hback⟩
      have hr := forall₂_at hx.groups lt
      rw [hG'] at hr
      step with sent_spec hX (x := ⟨x.key, x.kid, x.rid, x.groups, back true⟩) s l j hx.key hd rules hl (by omega) (hd.groups.get hj)
        (l1 ▸ lt) hr as ⟨one, hone⟩
      have lo := hone.length
      rw [sent_length, Setting.width] at lo
      step with extend_words v one.deref (by rw [deref_val]; omega) as ⟨v', hv'⟩
      rw [deref_val] at hv'
      refine ⟨_, rfl, ?_, ?_, by simp only [hv', List.length_append]; omega⟩
      · simp only [hback, alloc.vec.Vec.set_val_eq, k1, take_succ_at hj, hg]
        refine List.ext_getElem (by simp) fun i _ _ => ?_
        simp only [List.getElem_set, List.getElem_mapIdx, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
        split_ifs with h <;> simp [h]
      · simp only [take_succ_at hj, List.filterMap_append, List.filterMap_cons, F, hG, Option.map_some, List.filterMap_nil,
          List.flatMap_append, List.flatMap_singleton, hv']
        exact k2.append hone
    · rintro it it' ⟨sp, v⟩ e h
      simp only [hand_off.Sender.hand_off_loop1.body, e, bind_tc_ok]
      rw [vec_len_val, lg, List.take_length] at h
      exact ⟨_, rfl, h.1, h.2.1, h.2.2.trans (Nat.mul_le_mul_right _ g1)⟩
  step with vals as ⟨sp, v, k1, k2, k3⟩
  step as ⟨w0, hw0⟩
  step with put_values_spec w0 v.deref (by simp [hw0]) k2.deref (by rw [Small, ← k2.length]; omega) as ⟨w1, hw1⟩
  have lw := congrArg List.length hw1
  rw [bytes_length, List.length_append, wire_length, hw0, ← k2.length, bytes_length, List.length_nil] at lw
  simp only [wipe_words, bind_tc_ok]
  have macs : hand_off.Sender.hand_off_loop2 ⟨0#usize, rq.signers.len⟩ x.key.holders rq.signers me l w1 ⦃ w =>
      bytes w.out.val = bytes w1.out.val ++ (r.S P).flatMap fun j => mac O (s.key.holder j) s.key.me j L ⦄ := by
    unfold hand_off.Sender.hand_off_loop2
    refine index_loop _ (fun k w => bytes w.out.val = bytes w1.out.val ++ ((r.S P).take k).flatMap
      fun j => mac O (s.key.holder j) s.key.me j L) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' w hj e k
      have hj : j.val < (r.S P).length := by simpa [lS] using hj
      have lk := congrArg List.length k
      rw [bytes_length, List.length_append, bytes_length, flatMap_length (w := 32) _ _ fun _ _ => mac_length ..,
        List.length_take] at lk
      simp only [hand_off.Sender.hand_off_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_at rq.signers j (by omega) as ⟨a, ha⟩
      have ha : a.val = (r.S P)[j.val].val := by rw [← nats_at hS hj, ha]
      step as ⟨a1, ha1⟩
      have ha1 : a1.val = (r.S P)[j.val].val := by rw [ha1, ← ha]; simp
      step with vec_at x.key.holders a1 (by rw [lH, ha1]; exact Fin.is_lt _) as ⟨key, hkey⟩
      step with mac_spec hX key me a l hl as ⟨m, hm⟩
      rw [hkey, ha1, hH, hme, ha] at hm
      step as ⟨ms, hms⟩
      step with put_bytes_spec w ms (by omega) (by simp [hms]) as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw', k, take_succ_at hj, List.flatMap_append, List.flatMap_singleton, List.append_assoc, hms, to_slice_val, hm]
    · intro it it' w e k
      simp only [hand_off.Sender.hand_off_loop2.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lS])] at k⟩
  step with macs as ⟨w2, hw2⟩
  step as ⟨out, hout⟩
  refine ⟨by rw [Gives, Sent, hout, hw2, hw1, hw0]; rfl, hx.key, hx.rid, ?_, ?_, hx.kid⟩
  · refine forall₂_of_at (by simp [l1]) fun i hi => ?_
    rw [List.getElem_mapIdx]
    exact forall₂_at hx.groups (by simpa using hi)
  · rw [k1]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
end Refine.GyreHelped.Hand
