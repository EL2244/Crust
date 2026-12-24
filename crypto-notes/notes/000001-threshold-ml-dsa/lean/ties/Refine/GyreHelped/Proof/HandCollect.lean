import Refine.GyreHelped.Proof.HandSender
/-! # The coordinator's side of the hand-off -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

/-- The sum bit by bit of two strings. -/
def xor2 (a b : Bytes) : Bytes := List.zipWith (fun x y => .ofNat 256 (x.val ^^^ y.val)) a b
theorem xorAll_eq (l : List Bytes) : xorAll l = l.foldl xor2 (List.replicate 32 0) := rfl
theorem xor_val (x y : Fin 256) : (Fin.ofNat 256 (x.val ^^^ y.val)).val = x.val ^^^ y.val :=
  Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
theorem xor2_assoc (a b c : Bytes) : xor2 (xor2 a b) c = xor2 a (xor2 b c) :=
  List.ext_getElem (by simp [xor2, min_assoc]) fun i _ _ => by simp only [xor2, List.getElem_zipWith, xor_val, Nat.xor_assoc]
theorem xor2_zero {a : Bytes} (h : a.length = 32) : xor2 a (List.replicate 32 0) = a :=
  List.ext_getElem (by simp [xor2, h]) fun i _ _ => Fin.ext (by simp only [xor2, List.getElem_zipWith, xor_val, List.getElem_replicate]; simp)
theorem foldl_xor2 (g : Bytes) : ∀ (l : List Bytes) (z : Bytes), l.foldl xor2 (xor2 g z) = xor2 g (l.foldl xor2 z)
  | [], _ => rfl
  | x :: l, z => by rw [List.foldl_cons, xor2_assoc, foldl_xor2 g l, List.foldl_cons]
theorem foldl_xor2_length : ∀ (l : List Bytes) (z : Bytes), z.length = 32 → (∀ x ∈ l, x.length = 32) → (l.foldl xor2 z).length = 32
  | [], _, h, _ => h
  | x :: l, z, h, k => foldl_xor2_length l _ (by simp [xor2, h, k x List.mem_cons_self]) fun y hy => k y (List.mem_cons_of_mem _ hy)
theorem xor2_eq_zero {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) : xor2 a b = List.replicate 32 0 ↔ a = b := by
  constructor
  · intro h
    refine List.ext_getElem (ha.trans hb.symm) fun i h1 h2 => Fin.ext ?_
    have := congrArg (fun l => (l[i]?).map Fin.val) h
    simp only [xor2, List.getElem?_zipWith, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, xor_val,
      List.getElem?_replicate, if_pos (ha ▸ h1), Option.some.injEq] at this
    exact Nat.xor_eq_zero_iff.1 this
  · rintro rfl
    exact List.ext_getElem (by simp [xor2, ha]) fun i _ _ => Fin.ext (by
      simp only [xor2, List.getElem_zipWith, List.getElem_replicate, Nat.xor_self]; rfl)
theorem xor_of_at {x m r : Array U8 32#usize} (h : ∀ j < 32, r.val[j]! = x.val[j]! ^^^ m.val[j]!) :
    bytes r.val = xor2 (bytes x.val) (bytes m.val) := by
  refine List.ext_getElem (by simp [xor2]) fun i h1 h2 => Fin.ext ?_
  have hi : i < 32 := by simpa using h1
  have := h i hi
  rw [getElem!_pos r.val i (by simpa), getElem!_pos x.val i (by simpa), getElem!_pos m.val i (by simpa)] at this
  simp only [xor2, List.getElem_zipWith, xor_val]
  simp only [bytes, List.getElem_map, byte_val, this, UScalar.val_xor]

theorem replyBytes_eq {n t : ℕ} (x : (Fin n → Fq) × (Fin t → Fin 32 → Fin 256)) :
    replyBytes n t x = wire (ofFn x.1) ++ (ofFn fun j => ofFn (x.2 j)).flatten := by
  rw [replyBytes, List.flatMap_def, List.map_ofFn]; rfl
theorem macs_length {t : ℕ} (f : Fin t → Fin 32 → Fin 256) : ∀ y ∈ ofFn fun j => ofFn (f j), y.length = 32 := fun y hy => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy; exact List.length_ofFn
theorem replyBytes_inj {n t : ℕ} (hn : n < 2 ^ 32) : Function.Injective (replyBytes n t) := by
  intro x y h
  rw [replyBytes_eq, replyBytes_eq] at h
  obtain ⟨e1, e2⟩ := wire_append_inj (by rwa [Small, List.length_ofFn]) (by rwa [Small, List.length_ofFn]) h
  have := (flatten_append_inj (a := []) (b := []) (macs_length x.2) (macs_length y.2) (by simp) (by simpa using e2)).1
  exact Prod.ext (List.ofFn_injective e1) (funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective this) j))

/-- The two vectors hold a sender's values and MACs. -/
def IsReply {n t : ℕ} (a : alloc.vec.Vec U32 × alloc.vec.Vec (Array U8 32#usize)) (x : (Fin n → Fq) × (Fin t → Fin 32 → Fin 256)) : Prop :=
  Holds a.1.val (ofFn x.1) ∧ Strings a.2.val (ofFn fun j => ofFn (x.2 j))

variable [Wide]
theorem read_reply_spec (b : Slice U8) (n t : Usize) (hb : Small b.val) (hn : n.val < 2 ^ 32) (ht : t.val ≤ 1024) :
    hand_off.read_reply b n t ⦃ r => Gives IsReply r ((read (replyBytes n.val t.val) (bytes b.val)).elim (.error .Malformed) .ok) ⦄ := by
  unfold hand_off.read_reply
  have hU := usize_max
  have hM : hand_off.MAC_BYTES.val = 32 := by simp [hand_off.MAC_BYTES]
  step as ⟨r, hr⟩
  step with values_spec r n hr hn as ⟨x1, r2, h1⟩
  refine try_reads h1 (fun v vs rest1 hv ov e1 a1 => ?_) fun no => ?_
  swap
  · rw [read_none fun x e => no (ofFn x.1) _ List.length_ofFn (by rw [← e, replyBytes_eq])]
    simp only [residual_eq, spec_ok]; rfl
  simp only
  step as ⟨i, hi⟩
  rw [hM] at hi
  step with bytes_spec r2 i a1 (by omega) as ⟨x2, r4, h2⟩
  have pre (x) (e : replyBytes n.val t.val x = bytes b.val) : rest1 = (ofFn fun j => ofFn (x.2 j)).flatten := by
    rw [e1, replyBytes_eq] at e
    exact (wire_append_inj (by rwa [Small, List.length_ofFn]) (by rw [Small]; omega) e).2.symm
  have len (x : (Fin n.val → Fq) × (Fin t.val → Fin 32 → Fin 256)) : (ofFn fun j => ofFn (x.2 j)).flatten.length = i.val := by
    rw [flatten_length (macs_length _), List.length_ofFn]; omega
  refine try_reads h2 (fun m ms rest2 hm om e2 a2 => ?_) fun no => ?_
  swap
  · rw [read_none fun x e => no _ [] (len x) (by rw [pre x e]; simp)]
    simp only [residual_eq, spec_ok]; rfl
  simp only [id] at e2 ⊢
  step with end_spec r4 a2 as ⟨z, hz⟩
  split_ifs at hz with h0
  swap
  · rw [hz, branch_err, read_none fun x e => h0 (List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length ((pre x e).symm.trans e2)
      rw [len, List.length_append] at this; omega))]
    simp only [bind_tc_ok, residual_eq, spec_ok]; rfl
  subst h0
  rw [hz, branch_ok]
  simp only [bind_tc_ok]
  have lm : m.val.length = 32 * t.val := by rw [← bytes_length, hm]; omega
  have cut : hand_off.read_reply_loop ⟨0#usize, t⟩ m (alloc.vec.Vec.with_capacity _ t) ⦃ v => Strings v.val (chunks 32 t.val ms) ⦄ := by
    unfold hand_off.read_reply_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec (Array U8 32#usize)) => Strings v.val (chunks 32 k ms)) _ _ _ _ (by simp)
      (by simp [Strings, chunks]) ?_ ?_
    · intro j it it' v hj e hv
      have lv : v.val.length = j.val := by simpa [chunks] using congrArg List.length hv
      simp only [hand_off.read_reply_loop.body, e, bind_tc_ok]
      step as ⟨s, back, hs, hback⟩
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      rw [hM] at ha ha'
      step as ⟨c, hc⟩
      rw [hM] at hc
      step as ⟨u, hu, hu'⟩
      step as ⟨u', hu2⟩
      step as ⟨v', hv'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hv', hback, hu2, ← hm]
      exact strings_push _ (hm ▸ hv) hu (by omega) (by omega) (by scalar_tac)
    · intro it it' v e hv
      simp only [hand_off.read_reply_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, hv⟩
  step with cut as ⟨macs, hmacs⟩
  have om' : ms.length = 32 * t.val := by omega
  let x : (Fin n.val → Fq) × (Fin t.val → Fin 32 → Fin 256) := (fun i => vs[i.val]'(by omega), fun j => fix 32 ((ms.drop (32 * j)).take 32))
  have x1 : ofFn x.1 = vs := List.ext_getElem (by simp [ov]) fun i _ _ => by simp [x]
  have x2 : (ofFn fun j => ofFn (x.2 j)) = chunks 32 t.val ms := ofFn_eq_range fun j => ofFn_fix _ _
    (chunks_length 32 t.val ms om' _ (List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩))
  rw [show bytes b.val = replyBytes _ _ x by rw [replyBytes_eq, x1, x2, chunks_flatten _ _ _ om', e1, e2, List.append_nil],
    read_enc fun y e => replyBytes_inj hn e]
  exact ⟨x1 ▸ hv, x2 ▸ hmacs⟩

theorem replies_spec (replies : Slice (alloc.vec.Vec U8)) (v : alloc.vec.Vec U32) (t each : Usize) {n T : ℕ} (hT : t.val = T)
    (hr : ∀ x ∈ replies.val, Small x.val) (hn : v.val.length * each.val = n) (hn' : n < 2 ^ 32) (ht : t.val ≤ 1024) :
    hand_off.collect_loop0 ⟨0#usize, replies.len⟩ replies v t each (alloc.vec.Vec.with_capacity _ replies.len)
      (alloc.vec.Vec.with_capacity _ replies.len) true ⦃ parts macs o =>
      match (owned replies.val).mapM (read (replyBytes n T)) with
      | some got => o = true ∧ parts.val.length = got.length ∧ macs.val.length = got.length ∧ got.length = replies.val.length ∧
          ∀ i (h : i < got.length), IsReply (parts.val[i]!, macs.val[i]!) got[i]
      | none => o = false ⦄ := by
  subst hT
  unfold hand_off.collect_loop0
  have hU := usize_max
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize)) × Bool) =>
    z.1.val.length ≤ k ∧ z.2.1.val.length ≤ k ∧ match ((owned replies.val).take k).mapM (read (replyBytes n t.val)) with
      | some got => z.2.2 = true ∧ z.1.val.length = got.length ∧ z.2.1.val.length = got.length ∧ got.length = k ∧
          ∀ i (h : i < got.length), IsReply (z.1.val[i]!, z.2.1.val[i]!) got[i]
      | none => z.2.2 = false) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨ps, ms, o⟩ hi e ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have hi : i.val < replies.val.length := by simpa using hi
    have hi' : i.val < (owned replies.val).length := by simpa [owned] using hi
    simp only [hand_off.collect_loop0.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨c, hc⟩
    have hc : c.val = n := by rw [hc, ← hn]; simp
    step with read_reply_spec y.deref c t (by rw [deref_val, hy]; exact hr _ (List.getElem_mem hi)) (by omega) ht as ⟨z, hz⟩
    subst hc
    have ey : (owned replies.val)[i.val] = bytes y.deref.val := by simp [owned, hy]
    simp only [take_succ_at hi', List.mapM_append, List.mapM_cons, List.mapM_nil, ey]
    rcases e1 : read (replyBytes c.val t.val) (bytes y.deref.val) with _ | x <;> rw [e1] at hz <;> rcases z with ⟨pv, pm⟩ | err <;>
      simp only [Option.elim, Gives] at hz
    · simp only [spec_ok]
      refine ⟨_, rfl, by simp only; omega, by simp only; omega, ?_⟩
      cases ((owned replies.val).take i.val).mapM (read (replyBytes c.val t.val)) <;> rfl
    · simp only
      step as ⟨ps', hps⟩
      step as ⟨ms', hms⟩
      refine ⟨_, rfl, by simp [hps]; omega, by simp [hms]; omega, ?_⟩
      rcases e2 : ((owned replies.val).take i.val).mapM (read (replyBytes c.val t.val)) with _ | got <;> rw [e2] at h3
      · exact h3
      · obtain ⟨k1, k2, k3, k4, k5⟩ := h3
        refine ⟨k1, by simp [hps, k2], by simp [hms, k3], by simp [k4], fun j hj => ?_⟩
        simp only [hps, hms]
        by_cases hl : j < got.length
        · rw [List.getElem!_append_left _ _ _ (by omega), List.getElem!_append_left _ _ _ (by omega), List.getElem_append_left hl]
          exact k5 j hl
        · have : j = got.length := by simp at hj; omega
          rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega),
            List.getElem_append_right (by omega)]
          simpa [this, k2, k3] using hz
  · rintro it it' ⟨ps, ms, o⟩ e ⟨h1, h2, h3⟩
    simp only [hand_off.collect_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [owned])] at h3
    refine ⟨_, rfl, ?_⟩
    simp only [uncurry'_pair]
    revert h3
    cases (owned replies.val).mapM (read (replyBytes n t.val)) <;> exact id

omit [Wide] in
theorem xor_macs_spec {α : Type} (macs : alloc.vec.Vec (alloc.vec.Vec (Array U8 32#usize))) (j : Usize) (got : List α) (f : α → Bytes)
    (hl : macs.val.length = got.length)
    (h : ∀ i (h : i < got.length), j.val < macs.val[i]!.val.length ∧ bytes macs.val[i]!.val[j.val]!.val = f got[i]) :
    hand_off.collect_loop2_loop0 ⟨0#usize, macs.len⟩ macs j (Array.repeat 32#usize 0#u8) ⦃ x => bytes x.val = xorAll (got.map f) ⦄ := by
  unfold hand_off.collect_loop2_loop0
  refine index_loop _ (fun k x => bytes x.val = xorAll ((got.take k).map f)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < got.length := by simpa [hl] using hi
    obtain ⟨h1, h2⟩ := h i hi
    simp only [hand_off.collect_loop2_loop0.body, e, bind_tc_ok]
    have inner : hand_off.collect_loop2_loop0_loop0 ⟨0#usize, 32#usize⟩ macs j x i ⦃ r =>
        bytes r.val = xor2 (bytes x.val) (bytes macs.val[i.val]!.val[j.val]!.val) ⦄ := by
      unfold hand_off.collect_loop2_loop0_loop0
      refine spec_mono (fill_loop _ (fun b y => y = x.val[b]! ^^^ macs.val[i.val]!.val[j.val]!.val[b]!) _ _ x (by simp) (by simp) ?_ ?_)
        fun r hr => xor_of_at fun b hb => hr.1 b (by simp) hb
      · intro b it it' y _ hb e _ rest
        have hb : b.val < 32 := hb
        simp only [hand_off.collect_loop2_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
        step with vec_at macs i (by omega) as ⟨u, hu⟩
        step with vec_at u j (hu ▸ h1) as ⟨w, hw⟩
        step as ⟨c, hc⟩
        step as ⟨d, hd⟩
        step as ⟨z, hz⟩
        step as ⟨y', hy'⟩
        rw [hy', UScalar.eq_of_val_eq hz, ← rest b (.inr le_rfl), ← hu, ← hw, hc, hd]; simp_lists
      · intro it it' y e
        simp [hand_off.collect_loop2_loop0_loop0.body, e]
    step with inner as ⟨x', hx'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx', hx, h2, take_succ_at hi, List.map_append, xorAll_eq, xorAll_eq, List.foldl_append]; rfl
  · intro it it' x e hx
    simp only [hand_off.collect_loop2_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hl])] at hx⟩

omit [Wide] in
theorem map_at {α β : Type} [Inhabited α] {n : ℕ} {l : List α} {f : α → β} {g : Fin n → β} (h : l.map f = ofFn g) :
    l.length = n ∧ ∀ i : Fin n, f l[i.val]! = g i := by
  have lv : l.length = n := by simpa using congrArg List.length h
  refine ⟨lv, fun i => ?_⟩
  have := congrArg (·[i.val]?) h
  simp only [List.getElem?_map, List.getElem?_ofFn, dif_pos i.2, List.getElem?_eq_getElem (lv ▸ i.2 : i.val < l.length),
    Option.map_some, Option.some.injEq] at this
  rwa [getElem!_pos l i.val (lv ▸ i.2)]
omit [Wide] in
theorem map_of_at {α β : Type} [Inhabited α] {n : ℕ} {l : List α} {f : α → β} {g : Fin n → β} (hl : l.length = n)
    (h : ∀ i : Fin n, f l[i.val]! = g i) : l.map f = ofFn g :=
  List.ext_getElem (by simp [hl]) fun i h1 h2 => by
    rw [List.getElem_map, List.getElem_ofFn, ← h, getElem!_pos l i (by simpa using h1)]

theorem collect_spec [X : Ext] {O : Oracles} (hX : Plays X O) {P : Setting} {p} (hp : IsPublic p P) (rid) (shown b : Slice U8)
    (replies : Slice (alloc.vec.Vec U8)) (hs : Small shown.val) (hb : Small b.val) (hr : ∀ v ∈ replies.val, Small v.val) :
    hand_off.collect p rid shown b replies ⦃ r =>
      Gives IsHanded r (collect O P (bytes rid.val) (bytes shown.val) (bytes b.val) (owned replies.val)) ⦄ := by
  unfold hand_off.collect collect
  have hU := usize_max
  step with decode_spec b hb as ⟨d, hd⟩
  rcases e : readRequest (bytes b.val) with _ | r <;> rw [e] at hd <;> rcases d with rq | err <;> simp only [Option.elim, Gives] at hd
  · subst hd
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; rfl
  have fits := (readRequest_some e).1
  simp only [branch_ok, bind_tc_ok]
  step with rules_spec hp hd (small_of_le fits.2.2.1) as ⟨y, hy⟩
  by_cases rules : r.Rules P
  swap
  · rw [hy, if_neg rules, if_pos rules]
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; rfl
  rw [hy, if_pos rules, if_neg (not_not.2 rules)]
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rules.facts
  have hA : nats rq.senders.val = (r.A P).map Fin.val := hd.senders.trans f2.symm
  have lA := nats_len hA
  have lS : rq.signers.val.length = P.T := hd.signers.length.trans rules.2.2.1
  obtain ⟨t1, t2, t3⟩ := P.signers
  obtain ⟨s1, s2, -, -, s5, -⟩ := hp.sizes
  have lg := hd.groups.length
  have g1 := fits.1
  have hk : P.k ≤ 512 := by have := P.helpers; omega
  step with read_shown_spec p.lanes rq.groups.len shown s5 (show _ = r.groups.length by simp [lg]) (by omega) g1 as ⟨z, hz⟩
  rcases e : read (shownBytes (g := r.groups.length) (k := P.k)) (bytes shown.val) with _ | lane <;> rw [e] at hz <;>
    rcases z with sh | err <;> simp only [Option.elim, Gives] at hz
  · subst hz
    simp only [branch_err, bind_tc_ok, residual_eq, spec_ok]; rfl
  simp only [branch_ok, bind_tc_ok]
  have lo : (owned replies.val).length = replies.val.length := by simp [owned]
  split
  · have : (owned replies.val).length ≠ r.senders.length := by scalar_tac
    rw [spec_ok]
    cases (owned replies.val).mapM (read (replyBytes (r.groups.length * P.width) P.T))
    · rfl
    · simp only [if_pos this]; rfl
  have lr : replies.val.length = r.senders.length := by scalar_tac
  step with label_of_spec hX rid shown hp hd fits hs as ⟨l, hl⟩
  step with width_spec rq.signers.len (by simp; omega) as ⟨w, hw⟩
  have hw : w.val = P.width := by rw [hw, vec_len_val, lS]; rfl
  have wb : P.width ≤ 20000 := by unfold Setting.width; omega
  have big : r.groups.length * P.width ≤ 1024 * 20000 := Nat.mul_le_mul g1 wb
  step with replies_spec replies rq.groups rq.signers.len w (n := r.groups.length * P.width) (T := P.T) (by simp [lS]) hr (by rw [lg, hw]) (by omega)
    (by simp; omega) as ⟨parts, macs, o, ho⟩
  rcases e : (owned replies.val).mapM (read (replyBytes (r.groups.length * P.width) P.T)) with _ | got <;> rw [e] at ho <;>
    simp only at ho
  · subst ho
    simp only [Bool.false_eq_true, if_false, spec_ok]; rfl
  obtain ⟨rfl, k2, k3, k4, k5⟩ := ho
  simp only [if_true, if_neg (not_not.2 (lo.trans lr))]
  step with lane_weights_spec rq.senders.deref p.lanes (by rwa [deref_val]) f6 s5 as ⟨lw, hlw⟩
  obtain ⟨lv, hv⟩ := map_at hz.2
  let value (a : Fin P.m) (i : ℕ) : Fq := (got[(r.A P).idxOf a]?.bind fun x => (ofFn x.1)[i]?).getD 0
  let V (p : Fin r.groups.length) (s : Fin P.k) : List ℕ := if (lane p s).1 then [] else (Share.flat (r.S P) (.of (r.S P) fun c =>
    Handoff.coordShare P.points (r.H' P) (fun a => value a (p * P.width + c)) s)).map ZMod.val
  have shares : hand_off.collect_loop1 ⟨0#usize, rq.groups.len⟩ p.lanes sh.void w parts lw
      (alloc.vec.Vec.with_capacity _ rq.groups.len) ⦃ x => x.val.map (·.val.map fun v => nats v.val) = ofFn fun p => ofFn (V p) ⦄ := by
    unfold hand_off.collect_loop1
    refine spec_mono (push_loop _ (fun j x => ∀ h : j < r.groups.length, (x.val.map fun v => nats v.val) = ofFn (V ⟨j, h⟩)) _ _ (by simp)
      ?_ ?_) fun x h => map_of_at (by simpa [lg] using h.1) fun i => h.2 i (by simp [lg]) i.2
    · intro j it it' x hj e hx
      have hj : j.val < r.groups.length := by simpa [lg] using hj
      simp only [hand_off.collect_loop1.body, e, bind_tc_ok]
      have hvj := hv ⟨j, hj⟩
      have inner : hand_off.collect_loop1_loop0 ⟨0#usize, p.lanes⟩ sh.void w parts lw j (alloc.vec.Vec.with_capacity _ p.lanes) ⦃ g =>
          (g.val.map fun v => nats v.val) = ofFn (V ⟨j, hj⟩) ⦄ := by
        unfold hand_off.collect_loop1_loop0
        refine spec_mono (push_loop _ (fun s x => ∀ h : s < P.k, nats x.val = V ⟨j, hj⟩ ⟨s, h⟩) _ _ (by simp) ?_ ?_)
          fun x h => map_of_at (h.1.trans s5) fun i => h.2 i (by simp [s5]) i.2
        · intro s it it' g hs' e hg
          have hs' : s.val < P.k := by omega
          simp only [hand_off.collect_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
          step with vec_at sh.void j (by omega) as ⟨u, hu⟩
          simp only at hvj
          rw [← hu] at hvj
          step with vec_at u s (by simpa [hvj] using hs') as ⟨f, hf⟩
          have hf : f = (lane ⟨j, hj⟩ ⟨s, hs'⟩).1 := by rw [hf, hvj, getElem!_pos _ s.val (by simpa using hs'), List.getElem_ofFn]
          split
          · step as ⟨g', hg'⟩
            exact ⟨_, g', fun _ => by simp only [V, ← hf, if_pos ‹f = true›]; rfl, hg', rfl⟩
          · step with vec_at lw s (by rw [hlw.1]; exact hs') as ⟨row, hrow⟩
            have le : (j.val + 1) * P.width ≤ r.groups.length * P.width := Nat.mul_le_mul_right _ hj
            rw [Nat.succ_mul] at le
            step with Usize.mul_spec as ⟨a, ha⟩
            rw [hw] at ha
            rw [hrow]
            step with interpolate_spec hlw f6 ⟨s, hs'⟩ parts.deref a w (fun b c => value b (j.val * P.width + c))
              (by rw [deref_val]; omega) (fun i hi => by
                have hi' : i < got.length := by omega
                have := (k5 i hi').1
                rw [deref_val, this.len, ha, hw]
                refine ⟨le, fun c hc => ?_⟩
                have at' := this.ofFn_get ⟨j.val * P.width + c, by omega⟩
                simp only [value, List.Nodup.idxOf_getElem f6, List.getElem?_eq_getElem hi', Option.bind_some, List.getElem?_ofFn]
                rw [dif_pos (by omega)]
                exact at') as ⟨v, hv'⟩
            step as ⟨g', hg'⟩
            refine ⟨_, g', fun _ => ?_, hg', rfl⟩
            simp only [V, ← hf, if_neg ‹¬ f = true›]
            rw [Share.flat_of f5, f3]
            rw [hw] at hv'
            exact hv'
        · intro it it' g e
          simp [hand_off.collect_loop1_loop0.body, e]
      step with inner as ⟨g, hg⟩
      step as ⟨x', hx'⟩
      exact ⟨g, x', fun _ => hg, hx', rfl⟩
    · intro it it' x e
      simp [hand_off.collect_loop1.body, e]
  step with shares as ⟨sv, hsv⟩
  have takes : hand_off.collect_loop2 ⟨0#usize, rq.signers.len⟩ rid shown b macs (alloc.vec.Vec.with_capacity _ rq.signers.len) ⦃ x =>
      owned x.val = ofFn fun j : Fin P.T => bytes b.val ++ bytes rid.val ++ bytes shown.val ++ xorAll (got.map fun x => ofFn (x.2 j)) ⦄ := by
    unfold hand_off.collect_loop2
    refine spec_mono (push_loop _ (fun j x => ∀ h : j < P.T, bytes x.val =
      bytes b.val ++ bytes rid.val ++ bytes shown.val ++ xorAll (got.map fun x => ofFn (x.2 ⟨j, h⟩))) _ _ (by simp) ?_ ?_)
      fun x h => map_of_at (by simpa [lS] using h.1) fun i => h.2 i (by simp [lS]) i.2
    · intro j it it' x hj e hx
      have hj : j.val < P.T := by simpa [lS] using hj
      unfold Small at hs hb
      simp only [hand_off.collect_loop2.body, e, bind_tc_ok]
      step with xor_macs_spec macs j got (fun x => ofFn (x.2 ⟨j, hj⟩)) k3 (fun i hi => by
        obtain ⟨m1, m2⟩ := strings_at (k5 i hi).2
        exact ⟨m1 ▸ hj, m2 ⟨j, hj⟩⟩) as ⟨m, hm⟩
      step as ⟨t0, h0⟩
      step as ⟨u, hu⟩
      step with extend_spec t0 u (by simp [h0, hu]; omega) as ⟨t1, h1⟩
      step with extend_spec t1 shown (by simp [h0, h1, hu]; omega) as ⟨t2, h2⟩
      step as ⟨u', hu'⟩
      step with extend_spec t2 u' (by simp [h0, h1, h2, hu, hu']; omega) as ⟨t3, h3⟩
      step as ⟨x', hx'⟩
      exact ⟨t3, x', fun _ => by rw [h3, h2, h1, h0, hu, hu', ← hm]; simp, hx', rfl⟩
    · intro it it' x e
      simp [hand_off.collect_loop2.body, e]
  step with takes as ⟨tv, htv⟩
  exact ⟨hl, hd, ⟨fits, rules⟩, hsv, hz.1, hz.2, htv⟩
end Refine.GyreHelped.Hand
