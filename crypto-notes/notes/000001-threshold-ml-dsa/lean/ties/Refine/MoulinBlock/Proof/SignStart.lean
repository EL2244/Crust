import Refine.MoulinBlock.Proof.SignSteps
import Refine.MoulinUnaided.Proof.Framed
/-! # src/sign.rs of moulin-unaided on a block: the start of a request -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
open _root_.MoulinUnaided hiding Wide
open Refine.MoulinUnaided hiding check_eq
open Refine.MoulinUnaided.Wire
variable [X : Ext] (w : Wide)
theorem take_attempt {p : sign.Prepared} {n : Usize} (hn : n.val < p.attempts.val.length) {c} (o : alloc.vec.Vec _) (s : alloc.vec.Vec U64)
    (h : Option.Rel (fun x c => AttemptIs c x) p.attempts.val[n.val] (some c)) (lo : o.val.length ≤ 238)
    (ls : s.val.length ≤ 768 * 238) : sign.Prepared.take p n o s ⦃ r => r.1 = { p with attempts := p.attempts.set n none } ∧
      ∃ x l, SentWIs c x ∧ Below P l (c.a.openW c.first c.dw) ∧ r.2.1.val = o.val ++ [x] ∧ r.2.2.val = s.val ++ l ⦄ := by
  have big := usize_big
  unfold sign.Prepared.take
  step as ⟨a, back, ha, hb⟩
  rw [← ha] at h
  cases h with | some hat => ?_
  simp only [asks]
  refine spec_bind (openW _ _ hat) fun ⟨s1, sh⟩ ⟨h1, h2⟩ => ?_
  have l768 : sh.val.length = 768 := h2.length
  simp only [secret_deref, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (extend_spec' _ (fun _ => rfl) s _ (by simp; omega)) fun s' hs' => ?_
  step as ⟨o', ho'⟩
  exact ⟨by rw [hb], s1, sh.val, h1, h2, ho', by simpa using hs'⟩
include w
theorem take_loop {p b} (h : PreparedIs p b) {v : alloc.vec.Vec U8} (up : (nats v.val).Pairwise (· < ·))
    (all : ∀ n ∈ nats v.val, (b.left.getD n none).isSome) (few : v.val.length ≤ 238) (z : alloc.vec.Vec U64) (hz : z.val = []) :
    sign.Prepared.spend_loop1 ⟨0#usize, v.len⟩ p v (alloc.vec.Vec.new _) z ⦃ r =>
      let ts := (nats v.val).filterMap (b.left.getD · none)
      (∃ A, r.1 = { p with attempts := A } ∧ List.Forall₂ (Option.Rel fun x t => AttemptIs (b.fixed.setting t) x) A.val
        ((nats v.val).foldl (·.set · none) b.left)) ∧ List.Forall₂ (fun x t => SentWIs (b.fixed.setting t) x) r.2.1.val ts ∧
      Holding r.2.2.val (ts.flatMap fun t => List.ofFn (b.fixed.shareW t)) ∧ r.2.2.val.length ≤ 768 * 238 ⦄ := by
  have big := usize_big
  have ln : (nats v.val).length = v.val.length := List.length_map ..
  unfold sign.Prepared.spend_loop1
  refine index_loop _ (fun k (r : sign.Prepared × alloc.vec.Vec online.SentW × alloc.vec.Vec U64) =>
      let ts := ((nats v.val).take k).filterMap (b.left.getD · none)
      (∃ A, r.1 = { p with attempts := A } ∧ List.Forall₂ (Option.Rel fun x t => AttemptIs (b.fixed.setting t) x) A.val
        (((nats v.val).take k).foldl (·.set · none) b.left)) ∧ List.Forall₂ (fun x t => SentWIs (b.fixed.setting t) x) r.2.1.val ts ∧
      Holding r.2.2.val (ts.flatMap fun t => List.ofFn (b.fixed.shareW t)) ∧ r.2.2.val.length ≤ 768 * k ∧ r.2.1.val.length ≤ k)
    _ _ _ _ (Nat.zero_le _) ⟨⟨_, rfl, h.attempts⟩, .nil, by show nats z.val = []; rw [hz]; rfl,
      by show z.val.length ≤ 768 * 0; rw [hz]; rfl, le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, o, s⟩ hi e ⟨⟨A, rfl, hA⟩, ho, hs, ls, lo⟩
    replace hi : i.val < v.val.length := hi
    dsimp only at ho hs ls lo
    simp only [sign.Prepared.spend_loop1.body, e, bind_tc_ok, Std.lift,
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    have en : (UScalar.cast .Usize x).val = (nats v.val)[i.val] := by rw [U8.cast_Usize_val_eq, hx]; simp [nats]
    generalize UScalar.cast .Usize x = n at en
    have step : (nats v.val).take (i.val + 1) = (nats v.val).take i.val ++ [n.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (ln ▸ hi), en]; rfl
    have fresh : n.val ∉ (nats v.val).take i.val := fun c => by
      obtain ⟨j, hj, ej⟩ := List.getElem_of_mem c
      rw [List.length_take] at hj
      have := List.pairwise_iff_getElem.1 up j i.val (by omega) (by omega) (by omega)
      rw [List.getElem_take] at ej; omega
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (all n.val (en ▸ List.getElem_mem _))
    have inside : n.val < A.val.length := by
      rw [hA.length_eq, spent_length]
      exact not_le.1 fun c => by rw [List.getD_eq_default _ _ c] at ht; cases ht
    have here := rel_at hA inside
    rw [spent_other fresh, ht] at here
    refine spec_bind (take_attempt (p := { p with attempts := A }) inside (c := b.fixed.setting t) o s
      (by generalize A.val[n.val] = y at here; cases here; exact .some ‹_›) (by omega) (by omega)) ?_
    rintro ⟨_, o', s'⟩ ⟨rfl, s1, sh, h1, h2, ho', hs'⟩
    dsimp only at ho' hs'
    have l768 : sh.length = 768 := h2.length
    refine (spec_ok _).2 ⟨_, rfl, ⟨_, rfl, ?_⟩, ?_, ?_, by simp [hs']; omega, by simp [ho']; omega⟩
    · rw [step, List.foldl_append, alloc.vec.Vec.set_val_eq]; exact rel_set hA _
    · simp only [step, List.filterMap_append, List.filterMap_cons, ht, ho']
      exact List.rel_append ho (.cons h1 .nil)
    · simp only [step, List.filterMap_append, List.filterMap_cons, ht, hs', List.flatMap_append, List.filterMap_nil,
        List.flatMap_singleton]
      exact hs.append (Holding.of h2)
  · rintro it it' ⟨q, o, s⟩ e ⟨hA, ho, hs, ls, -⟩
    simp only [sign.Prepared.spend_loop1.body, e, bind_tc_ok]
    have full : (nats v.val).take v.len.val = nats v.val := List.take_of_length_le (by simp [ln])
    rw [full] at hA ho hs
    exact (spec_ok _).2 ⟨_, rfl, hA, ho, hs, ls.trans (Nat.mul_le_mul_left _ few)⟩
theorem spend_spec {O H} (hO : Answers O) (hH : Reads H) {p b} (h : PreparedIs p b) (l m : Slice U8) :
    sign.Prepared.spend p l m ⦃ r => let s := b.spend O (bytes l.val) (bytes m.val)
      Ends (fun x z => ChannelIs x.1.channel z.ch ∧ RoundIs x.2 z.ch z.waiting ∧
        SigningIs H b.fixed b.ch x.1 z.ch z.state z.waiting.fields) r.1 s.1 ∧ PreparedIs r.2 s.2 ∧ r.2.channel = p.channel ⦄ := by
  have big := usize_big
  unfold sign.Prepared.spend Batch.spend
  refine spec_bind (rising_spec l) fun o ho => ?_
  rw [← ho]
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, h, rfl⟩
  | some v =>
  have up := rising_some ho.symm
  simp only [Option.map_some, alloc.vec.Vec.is_empty, bind_tc_ok] at up ⊢
  unfold sign.Prepared.spend_loop0
  refine spec_bind (all_loop _ (fun j => (b.left.getD ((nats v.val).getD j 0) none).isSome) _ _ _ (by simp) ?_ ?_) fun left hl => ?_
  · intro i it it' x _ hi e
    replace hi : i.val < v.val.length := hi
    simp only [sign.Prepared.spend_loop0.body, e, bind_tc_ok, Std.lift]
    step as ⟨u, hu⟩
    refine spec_bind (is_left_spec h.attempts _) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, U8.cast_Usize_val_eq, hu, List.getD_eq_getElem (nats v.val) _ (by simpa [nats] using hi)]; simp [nats]
  · intro it it' x e
    simp only [sign.Prepared.spend_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  have test : left = true ↔ nats v.val ≠ [] ∧ ∀ n ∈ nats v.val, (b.left.getD n none).isSome := by
    rw [hl]
    refine and_congr (by simp [nats]) ⟨fun g n hn => ?_, fun g j _ hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have := g j (by simp) (by simpa [nats] using hj)
      rwa [List.getD_eq_getElem (nats v.val) _ hj] at this
    · have hj' : j < (nats v.val).length := by simpa [nats] using hj
      rw [List.getD_eq_getElem (nats v.val) _ hj']; exact g _ (List.getElem_mem _)
  simp only [check_eq, bind_tc_ok]
  cases left
  · rw [if_neg fun c => Bool.false_ne_true (test.2 c)]
    simp only [asks, if_false, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h, rfl⟩
  obtain ⟨ne, all⟩ := test.1 rfl
  have few : (nats v.val).length ≤ 238 := by
    have sub : nats v.val ⊆ List.range 238 := fun n hn => List.mem_range.2 (not_le.1 fun c => by
      have := all n hn; rw [List.getD_eq_default _ _ (h.few.trans c)] at this; cases this)
    simpa using (List.subperm_of_subset (up.imp ne_of_lt) sub).length_le
  have few' : v.val.length ≤ 238 := by simpa [nats] using few
  rw [if_pos (And.intro ne all)]
  simp only [asks, if_true, bind_tc_ok]
  have pk : online.PACKED ⦃ i => i.val = 768 ⦄ := by
    unfold online.PACKED mac.KEYS placement.DIGIT_ROWS; step*
  refine spec_bind pk fun i3 h3 => ?_
  step as ⟨i4, h4⟩
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (take_loop w h up all few' _ rfl) ?_
  rintro ⟨_, opened, shares⟩ ⟨⟨A, rfl, hA⟩, hop, hsh, lsh⟩
  dsimp only at hop hsh lsh ⊢
  refine spec_bind (branch_spec w hO h.channel l m) fun c hc => ?_
  refine spec_bind (Wire.mu_spec hH (h.loaded ⟨0, 0, ⟨0, 0, 0, 0, 0⟩⟩).key m) fun mu hmu => ?_
  refine spec_bind (padded_spec w hO (s := ⟨c, mu, 0#u8, opened, _, _, _⟩) hc (by simp) hsh
    (by rw [← hsh.length]; omega)) ?_
  rintro ⟨first, _⟩ ⟨hr, i, hi, rfl⟩
  have lts : ((nats v.val).filterMap (b.left.getD · none)).length ≤ 238 := (List.length_filterMap_le ..).trans few
  refine (spec_ok _).2 ⟨⟨hc, hr, rfl, rfl, rfl, h.alone, h.party, hmu, rfl, hi, hop, rfl, rfl, lts, ?_⟩,
    ⟨h.channel, h.alone, h.party, h.loaded, h.share, hA, (spent_length ..).trans_le h.few, h.keyFile⟩, rfl⟩
  show [Field.values _] = _
  simp only [List.length_flatMap, List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
theorem left_spec : Left := by
  have big := usize_big
  intro p b h
  unfold sign.Prepared.left sign.Prepared.left_loop
  have len := h.attempts.length_eq
  have few := h.few
  refine range_loop _ b.left.length (fun k (l : alloc.vec.Vec U8) =>
    nats l.val = (List.range k).filter (fun n => (b.left.getD n none).isSome) ∧ l.val.length ≤ k) _ _ _
    (by simpa using len) (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' l hi e ⟨h1, h2⟩
    simp only [sign.Prepared.left_loop.body, e, bind_tc_ok]
    refine spec_bind (is_left_spec (p := p) h.attempts i) fun y hy => ?_
    rw [List.range_succ, List.filter_append, ← h1]
    split
    · simp only [Std.lift, bind_tc_ok]
      step as ⟨l', hl'⟩
      have : (UScalar.cast .U8 i).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      exact ⟨_, rfl, by rw [hl', List.filter_cons_of_pos (by rw [← hy]; assumption)]; simp [nats, this],
        by simp [hl']; omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by rw [← hy]; assumption)]; simp, by omega⟩
  · rintro it l e ⟨h1, -⟩
    simp only [sign.Prepared.left_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem start_spec {H} (hH : Reads H) {p b} (h : PreparedIs p b) (y m : Slice U8) : sign.Prepared.start p y m ⦃ r =>
    let s := b.start calls (bytes y.val) (bytes m.val)
    Ends (fun (x : _ × alloc.vec.Vec U8) z => PartyIs (·.channel) (SigningIs H b.fixed b.ch) x.1 (some z.1) ∧ bytes x.2.val = z.2)
      r.1 s.1 ∧ PreparedIs r.2 s.2 ⦄ := by
  unfold sign.Prepared.start Batch.start
  simp only [check_eq, bind_tc_ok, h.channel.party]
  split_ifs with hp
  swap
  · simp only [asks, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [asks, bind_tc_ok]
  refine spec_bind (spans_spec y 3#usize) fun o ho => ?_
  replace ho : Option.Rel (fun l ps => Spans (bytes y.val) l.val ps) o (decode 3 (bytes y.val)) := ho
  have three : ∀ ps, decode 3 (bytes y.val) = some ps → ps.length = 3 := fun ps e => by
    unfold decode at e; split_ifs at e with c; exact Option.some.inj e ▸ c.choose_spec.1
  generalize decode 3 (bytes y.val) = d at ho three ⊢
  cases ho with
  | none => exact (spec_ok _).2 ⟨rfl, h⟩
  | @some l ps hs =>
  obtain ⟨a0, a1, a2, rfl⟩ := List.length_eq_three.1 (three _ rfl)
  obtain ⟨s0, s1, s2, e⟩ := List.length_eq_three.1 (hs.length_eq.trans rfl : l.val.length = 3)
  rw [e] at hs
  obtain ⟨⟨p0, q0, rfl⟩, ⟨p1, q1, rfl⟩, ⟨p2, q2, rfl⟩, -⟩ : _ ∧ _ ∧ _ ∧ True := by simpa only [Spans, List.forall₂_cons, List.Forall₂.nil] using hs
  have ly : (bytes y.val).length = y.val.length := List.length_map ..
  have cut (s : moulin_core.hash.Span) (u : Slice U8) (e : u.val = (y.val.take s.end.val).drop s.start.val) :
      bytes u.val = ((bytes y.val).take s.end.val).drop s.start.val := by rw [e, bytes, bytes, List.map_drop, List.map_take]
  have at' (i : Usize) (s) (g : l.val[i.val]? = some s) :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice moulin_core.hash.Span) l i = ok s := by
    obtain ⟨lt, g⟩ := List.getElem?_eq_some_iff.1 g
    obtain ⟨x, e, hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec l i lt)
    rw [← g, ← hx]; simpa using e
  have inj {a b : List U8} : a = b ↔ bytes a = bytes b := ⟨congrArg _, fun e => by
    have := congrArg unbytes e; rwa [unbytes_bytes, unbytes_bytes] at this⟩
  simp only [at' 0#usize s0 (by rw [e]; rfl), at' 1#usize s1 (by rw [e]; rfl), at' 2#usize s2 (by rw [e]; rfl), bind_tc_ok]
  refine spec_bind (span_of ⟨p0, ly ▸ q0⟩) fun u0 h0 => ?_
  obtain ⟨sid, es, vs⟩ := whole_array p.channel.sid
  simp only [es, slice_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun t : Bool => t = true ↔ ((bytes y.val).take s0.end.val).drop s0.start.val = b.ch.sid ∧
    ((bytes y.val).take s2.end.val).drop s2.start.val = bytes m.val) ?_ fun t ht => ?_
  · rw [← cut s0 u0 h0, ← h.channel.sid, ← vs, ← inj]
    split
    · refine spec_bind (span_of ⟨p2, ly ▸ q2⟩) fun u2 h2 => (spec_ok _).2 ?_
      rw [← cut s2 u2 h2, ← inj, decide_eq_true_iff]
      exact (and_iff_right (of_decide_eq_true ‹_›)).symm
    · exact (spec_ok _).2 (iff_of_false Bool.false_ne_true fun c => ‹¬ _› (decide_eq_true c.1))
  cases t
  · rw [if_neg fun c => Bool.false_ne_true (ht.2 c)]
    simp only [asks, if_false, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_pos (ht.1 rfl)]
  simp only [asks, if_true, bind_tc_ok]
  refine spec_bind (span_of ⟨p1, ly ▸ q1⟩) fun u1 h1 => ?_
  rw [← cut s1 u1 h1]
  refine spec_bind (spend_spec w answers hH h u1 m) ?_
  rintro ⟨r, p'⟩ ⟨k1, k2, -⟩
  have one (n) : senders [Field.values n] = .signers := by simp [senders, Field.values]
  have keep : ∀ z, (b.spend calls (bytes u1.val) (bytes m.val)).1 = .ok z → z.ch.party = b.ch.party ∧
      senders z.waiting.fields = .signers := fun z e => by
    unfold Batch.spend at e
    split at e
    · cases e
    · split_ifs at e; cases e; exact ⟨rfl, one _⟩
  generalize b.spend calls (bytes u1.val) (bytes m.val) = s at k1 k2 keep ⊢
  obtain ⟨z, b'⟩ := s
  cases r <;> cases z <;> simp only [Ends] at k1 <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
  · obtain ⟨c1, c2, c3⟩ := k1
    obtain ⟨d1, d2⟩ := keep _ rfl
    refine spec_bind ((signing_meets w answers hH h fun _ _ _ => rfl).begin w answers c1 (d1 ▸ hp) c2 c3) fun x hx => ?_
    rw [d2] at hx
    exact (spec_ok _).2 ⟨hx, k2⟩
  · exact (spec_ok _).2 ⟨k1, k2⟩
theorem starts' : Requests := by
  intro H hH p b h O Started
  refine ⟨fun s y m => ?_, fun x y => ?_, fun ns m hm => ?_⟩
  · unfold sign.Prepared.sign Batch.sign
    refine spec_bind (framed_spec m) fun t ht => spec_bind (consent_spec p s m _ ht) ?_
    rintro ⟨_, t⟩ ⟨rfl, ht⟩
    rw [h.keyFile.1] at ht
    dsimp only at ht
    simp only [Std.uncurry_apply_pair, check_eq, bind_tc_ok]
    cases t
    · rw [if_neg fun c => Bool.false_ne_true (ht.2 c)]
      simp only [asks, if_false, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, h⟩
    rw [if_pos (ht.1 rfl)]
    simp only [asks, if_true, bind_tc_ok]
    exact start_spec w hH h y m
  · unfold sign.Prepared.sign_key_file Batch.signKeyFile
    simp only [check_eq, bind_tc_ok, h.channel.party]
    by_cases hp : b.ch.party = true
    swap
    · rw [if_neg hp, if_pos hp]; simp only [asks, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, h⟩
    rw [if_pos hp, if_neg (not_not.2 hp)]
    simp only [asks, bind_tc_ok]
    refine spec_bind (signer_index h.channel h.alone hp) fun i hi => spec_bind (mark_fits x _ i ?_) fun t ht => ?_
    · rw [deref_val, ← bytes_length, h.keyFile.1]; exact h.keyFile.2
    rw [deref_val, h.keyFile.1, hi] at ht
    cases t
    · rw [if_neg fun c => Bool.false_ne_true (ht.2 c)]
      simp only [asks, if_false, bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, h⟩
    rw [if_pos (ht.1 rfl)]
    simp only [asks, if_true, bind_tc_ok]
    refine spec_bind (to_vec_spec _) fun v hv => ?_
    have := start_spec w hH h y v.deref
    rwa [deref_val, hv, deref_val, h.keyFile.1] at this
  · have big := usize_big
    unfold sign.Prepared.request Batch.request
    simp only [check_eq, bind_tc_ok, h.channel.party]
    by_cases hp : b.ch.party = true
    · rw [if_neg (by simp [hp])]; simp only [asks, bind_tc_ok, if_pos hp]; exact (spec_ok _).2 ⟨rfl, h⟩
    rw [if_pos (by simpa using hp)]
    simp only [asks, bind_tc_ok, if_neg hp]
    have ln : (nats ns.val).length = ns.val.length := List.length_map ..
    by_cases many : 256 ≤ (nats ns.val).length
    · rw [if_neg (by simp; omega)]; simp only [asks, bind_tc_ok, if_pos many]; exact (spec_ok _).2 ⟨rfl, h⟩
    rw [if_pos (by simp; omega)]
    simp only [asks, bind_tc_ok, if_neg many]
    refine spec_bind (counted_spec (by omega)) fun v hv => ?_
    have lv : v.val.length = ns.val.length + 1 := by simpa [bytes, counted, nats] using congrArg List.length hv
    refine spec_bind (spend_spec w answers hH h v.deref m) ?_
    rintro ⟨r, p'⟩ ⟨k1, k2, k3⟩
    rw [deref_val, hv] at k1 k2
    have keep : ∀ z, (b.spend O (counted (nats ns.val)) (bytes m.val)).1 = .ok z → z.ch.party = b.ch.party := fun z e => by
      unfold Batch.spend at e
      split at e
      · cases e
      · split_ifs at e; cases e; rfl
    generalize b.spend O (counted (nats ns.val)) (bytes m.val) = s at k1 k2 keep ⊢
    obtain ⟨z, b'⟩ := s
    cases r <;> cases z <;> simp only [Ends] at k1 <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]
    · obtain ⟨c1, c2, c3⟩ := k1
      refine spec_bind ((signing_meets w answers hH h fun _ _ _ => rfl).opens w c1 (keep _ rfl ▸ hp) c2 c3) fun x hx => ?_
      simp only [Std.lift, bind_tc_ok]
      have sid := p'.channel.sid.property
      refine spec_bind (encode_spec _ (by simp [parts, bytes]; omega) (by unfold Wide at w; simp [parts, bytes]; omega)) fun y hy => ?_
      simp only [secret_deref, bind_tc_ok]
      refine spec_bind (to_vec_spec _) fun u hu => (spec_ok _).2 ⟨⟨hx, ?_⟩, k2⟩
      rw [hu, deref_val, hy, ← hv, ← h.channel.sid, ← k3]; simp [parts]
    · exact (spec_ok _).2 ⟨k1, k2⟩
omit w in
theorem signs : Signs := fun w => ⟨left_spec w, starts' w, sign_rounds w⟩
end Refine.MoulinBlock
