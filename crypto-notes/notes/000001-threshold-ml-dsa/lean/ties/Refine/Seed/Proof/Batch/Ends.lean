import Refine.Seed.Proof.Batch.World
import Refine.Seed.Proof.Session.Ends

/-! # A new member, the end with keys, and the aborts after the end -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

/-! ## Small steps -/

theorem wipe_ok : varve.wire.wipe_stack = ok () := rfl

/-- The calls that read a carry give its fields. -/
theorem reads {β : Type} (c : session.Carry) :
    (∀ k : _ → Result β, session.Carry.impl.sid c >>= k = k c.sid) ∧ (∀ k : _ → Result β, session.Carry.impl.run c >>= k = k c.run) ∧
    (∀ k : _ → Result β, session.Carry.impl.keys c >>= k = k c.keys) ∧
    (∀ k : _ → Result β, session.Carry.impl.batch c >>= k = k c.batch) ∧
    ∀ k : _ → Result β, session.Carry.impl.faulty c >>= k = k c.faulty.deref :=
  ⟨fun _ => bind_tc_ok .., fun _ => bind_tc_ok .., fun _ => bind_tc_ok .., fun _ => bind_tc_ok .., fun _ => bind_tc_ok ..⟩
theorem deref_len {T : Type} (v : alloc.vec.Vec T) : v.deref.len = v.len := by rw [deref_eq]; rfl

theorem twenty_seven : (17#isize + 10#isize : Result Isize) ⦃ i => (IScalar.hcast .U8 i).val = 27 ⦄ := by
  step as ⟨i, hi⟩
  have : i = 27#isize := by scalar_tac
  subst this
  simp [IScalar.hcast_val_eq]

theorem owner_zero {s : source.Source} (h : sourceOf s = 0) : s.owner = 0#u16 :=
  UScalar.eq_of_val_eq (by simpa [sourceOf] using congrArg (·.2.1) h)

theorem nats_nil {ty : UScalarTy} {l : List (UScalar ty)} (h : nats l = []) : l = [] := by
  simpa [nats] using h

/-- What erased tests: no points, no seed, no tails and no signing key. -/
theorem erased_eq (r : varve_keys.batch.Member) : varve_keys.batch.Member.erased r = ok (decide (r.own.val = [] ∧
    r.held.val = [] ∧ r.values.val.val = [] ∧ r.seed.owner = 0#u16 ∧ r.carry.seed.owner = 0#u16 ∧ r.carry.tails.val.val = [] ∧
    r.signer = none)) := by
  unfold varve_keys.batch.Member.erased varve.session.Carry.impl.seed varve.session.Carry.impl.tails varve.source.Source.is_spent
  simp only [alloc.vec.Vec.is_empty, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, core.option.Option.is_none,
    core.slice.Slice.is_empty, deref_eq]
  simp only [alloc.vec.Vec.is_empty, List.isEmpty_iff]
  split_ifs <;> simp_all
  split_ifs <;> simp_all
  cases r.signer <;> rfl

variable [varve_keys.Ext]

/-! ## What a member says of itself -/

theorem tells : Tells := by
  intro H st hH hs hk
  refine ⟨fun x y b => ?_, fun r => ret rfl, fun r => ret rfl, fun r hr => ?_, fun γ π c m t r ha hp hm hh => ?_⟩
  · unfold varve_keys.batch.certified
    (try dsimp only); refine spec_bind twenty_seven ?_; rintro i hi
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (hH.2.2.2.2.2.2.1 x y) ?_; rintro d hd
    refine spec_mono (Ends.proved_spec hH.1 hs hk _ d b) fun z hz => ?_
    rwa [hi, hd] at hz
  · obtain ⟨-, a1, a2, a3, a4, a5, -, a6, a7, -⟩ := hr
    rw [erased_eq]
    exact ret (by simp [a2, a3, a4, a5, owner_zero a1, owner_zero a6, a7])
  · have hI := Reached.inv hm
    obtain ⟨-, -, -, -, -, -, -, h8, -, -, h11, h12, -, h14, -, -, -, -, -, -, -, h22, h23, h24, -⟩ := hh
    rw [erased_eq]
    refine ret ?_
    by_cases n : 26 ≤ last st m
    · have hp' : t.posted = m.last := hI.posted fun e => by rw [last_some e] at n; simp [number] at n
      have l1 : t.posted ≠ some .deal := fun e => by rw [hp'] at e; rw [last_some e] at n; simp [number] at n
      have l2 : t.posted ≠ some .state := fun e => by rw [hp'] at e; rw [last_some e] at n; simp [number] at n
      rw [if_neg l1] at h11
      rw [if_neg l2] at h12
      rw [if_neg (by omega)] at h8 h22 h23 h24
      rw [if_neg (by omega)] at h14
      simp only [decide_eq_true_iff, n, iff_true]
      exact ⟨List.map_eq_nil_iff.1 h11, List.map_eq_nil_iff.1 h12, nats_nil h14, owner_zero h8, owner_zero h22, nats_nil h23, h24⟩
    · simp only [n, iff_false, decide_eq_true_iff, not_and]
      intro _ _ _ _ _ _ hn
      rw [if_pos (by omega)] at h24
      rw [h24] at hn
      simp [hn] at hp

omit [varve_keys.Ext] in
theorem sizes_iff (n : ℕ) (L : List ℕ) :
    ((List.range' 1 n).filter (· ∉ L)).length + L.length = n ↔ L.Nodup ∧ ∀ j ∈ L, 1 ≤ j ∧ j ≤ n := by
  set R := List.range' 1 n
  have hR : R.Nodup := List.nodup_range' ..
  have e1 : (R.filter (· ∉ L)).length + (R.filter (· ∈ L)).length = n := by
    have := List.length_eq_length_filter_add (l := R) (fun j => decide (j ∉ L))
    simp only [R, List.length_range', decide_not, Bool.not_not] at this
    rw [show (fun j => decide (j ∈ L)) = (fun j => (decide (j ∉ L)).not) by funext j; simp]
    simpa [R] using this.symm
  set D := R.filter (· ∈ L)
  have hD : D.Nodup := hR.filter _
  have sub : D.toFinset ⊆ L.toFinset := fun j hj => by
    simp only [D, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hj ⊢; exact hj.2
  have c1 : D.toFinset.card = D.length := List.toFinset_card_of_nodup hD
  have c2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  constructor
  · intro h
    have eL : L.length = D.length := by omega
    have c3 := Finset.card_le_card sub
    have eq : D.toFinset = L.toFinset := Finset.eq_of_subset_of_card_le sub (by omega)
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← List.dedup_eq_self]
      refine List.Sublist.eq_of_length (List.dedup_sublist L) ?_
      rw [← List.card_toFinset]; omega
    · have : j ∈ D := by rw [← List.mem_toFinset, eq, List.mem_toFinset]; exact hj
      have := (List.mem_filter.1 this).1
      simp only [R, List.mem_range'_1] at this; omega
  · rintro ⟨h1, h2⟩
    have p : D.Perm L := (List.perm_ext_iff_of_nodup hD h1).2 fun j => by
      simp only [D, List.mem_filter, decide_eq_true_eq, R, List.mem_range'_1]
      exact ⟨fun a => a.2, fun a => ⟨by have := h2 j a; omega, a⟩⟩
    rw [← p.length_eq]; omega

omit [varve_keys.Ext] in
theorem ring_holds_spec (k : setup.Keyring) (ps : Slice U16) :
    setup.Keyring.holds k ps ⦃ y => y = true ↔ ∀ j ∈ ps.val, j.val ∈ nats k.parties.val ⦄ := by
  unfold setup.Keyring.holds setup.Keyring.holds_loop
  refine spec_mono (all_loop _ (fun i => ∃ h : i < ps.val.length, ps.val[i].val ∈ nats k.parties.val) _ _ true (by simp) ?_ ?_)
    fun y hy => ?_
  · rintro i it it' a - hi e
    unfold setup.Keyring.holds_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < ps.val.length := by simpa using hi
    split
    · step as ⟨j, hj⟩
      (try dsimp only); refine spec_bind (place_spec _ j) ?_; rintro o ho
      refine ret ⟨_, rfl, ?_⟩
      rw [deref_eq, slice_val] at ho
      rw [place_isSome ho]
      simp [hi', hj, *]
    · exact ret ⟨_, rfl, by simp_all⟩
  · rintro it it' a e
    unfold setup.Keyring.holds_loop.body
    simp only [e, bind_tc_ok]
    exact ret rfl
  · rw [hy]
    simp only [true_and]
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
      exact (h i (by simp) (by simpa using hi)).2
    · intro h i _ hi
      exact ⟨by simpa using hi, h _ (List.getElem_mem _)⟩

omit [varve_keys.Ext] in
theorem pts_iff {L : List U16} (hL : ∀ j ∈ L, j.val ≤ 128) {k : ℕ} (hk : k < 3329) : (k : F) ∈ pts L ↔ k ∈ nats L := by
  rw [pts_mem]
  constructor
  · rintro ⟨y, hy, e⟩
    have : y.val = k := by
      have := congrArg ZMod.val e
      rwa [pt, fv, val_cast (by have := hL y hy; omega), val_cast hk] at this
    exact List.mem_map.2 ⟨y, hy, this⟩
  · intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    exact ⟨y, hy, by rw [pt, fv, show y.val = k from e]⟩

omit [varve_keys.Ext] in
theorem numbers_start (hs : SetupOk st) (c : session.Carry) (hL : ∀ j ∈ c.faulty.val, 1 ≤ j.val ∧ j.val ≤ st.n.val) :
    numbers (activeOf st (start st c)) = (List.range' 1 st.n.val).filter fun j => j ∉ nats c.faulty.val := by
  have n := hs.2.1
  rw [activeOf, committee_eq n, numbers_others n]
  refine List.filter_congr fun j hj => decide_eq_decide.2 (not_congr ?_)
  have := List.mem_range'_1.1 hj
  rw [mem_numbers (by omega)]
  exact pts_iff (fun y hy => (hL y hy).2.trans n) (show j < 3329 by omega)

omit [varve_keys.Ext] in
theorem setBytes_congr {l l' : List ℕ} (h : ∀ j, 1 ≤ j → j ≤ 128 → (j ∈ l ↔ j ∈ l')) : setBytes l = setBytes l' := by
  unfold setBytes
  refine List.map_congr_left fun i hi => congrArg List.sum (List.map_congr_left fun b hb => ?_)
  have := List.mem_range.1 hi
  have := List.mem_range.1 hb
  simp only [h (8 * i + b + 1) (by omega) (by omega)]

theorem step_other {st : setup.Setup} (r : varve_keys.batch.Member) (id b) (ne : r.carry.sid ≠ st.sid) :
    varve_keys.batch.Member.step r st id b = ok (.Err .Order, r) := by
  unfold varve_keys.batch.Member.step
  rw [session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok, if_pos (decide_eq_true ne)]
theorem read_returns {H : Calls} {st : setup.Setup} (hH : CallsAre H) (hs : SetupOk st) (r : varve_keys.batch.Member)
    (hk : Log.KeysOk r.carry.keys) (ctx s) (b : Slice U8) : varve_keys.batch.Member.read r st ctx s b ⦃ o =>
      ∀ ps, o = .Ok ps → ∀ p ∈ ps.val, Within b.val p.body ⦄ := by
  have hn := hs.2.1
  unfold varve_keys.batch.Member.read session.Carry.impl.keys
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind ((log_claim.2.1.2.2.2.1 H.S.toCalls st.n r.carry.keys ctx _ r.me b (CallsAre.log_is hH.1) hk).2 (by omega)) ?_
  rintro (v | e) ⟨-, a⟩ <;> simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  · refine spec_bind (of_parties_spec _ s _) fun w hw => ret ?_
    rintro _ ⟨⟩ p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (hw ▸ hp)
    have := (a v rfl q (by simpa using (List.mem_filter.1 hq).1)).1
    unfold strip
    split
    exacts [⟨le_rfl, this.2⟩, this]
  · exact ret nofun
theorem early_returns {H : Calls} {st : setup.Setup} (hH : CallsAre H) (hs : SetupOk st) (r : varve_keys.batch.Member)
    (hk : Log.KeysOk r.carry.keys) (b : Slice U8) : varve_keys.batch.Member.early r st b ⦃ _ => True ⦄ := by
  unfold varve_keys.batch.Member.early
  simp only [bstep_eq, lift, bind_tc_ok]
  split
  · exact ret trivial
  split_ifs <;> try exact ret trivial
  refine spec_bind (read_returns hH hs r hk _ _ b) fun o _ => spec_bind (read_returns hH hs r hk _ _ b) fun o' h => ?_
  rcases o with ps | _ <;> rcases o' with vs | _ <;> try exact ret trivial
  refine spec_bind (Log.Proof.by_spec _ _) fun u _ => ?_
  split
  · exact spec_bind (Log.Proof.count_spec vs.deref b _ fun p hp => h vs rfl p (Rust.deref_val vs ▸ hp)) fun _ _ => ret trivial
  · exact ret trivial
theorem round_late {st : setup.Setup} {r : varve_keys.batch.Member} (id b) (h : r.last = some .Reveal ∨ r.last = some .Show) :
    varve_keys.batch.Member.round r st id b = varve_keys.batch.Member.step r st id b := by
  unfold varve_keys.batch.Member.round varve_keys.batch.Member.early
  rcases h with h | h <;> simp [wipe_ok, h, bstep_eq]

theorem other : Other := by
  intro st
  refine ⟨fun me x c ne => ?_, fun me x c hs hroot hlen ne => ?_, fun r id b ne => ⟨step_other r id b ne, ?_, fun H hH hs hk => ?_⟩⟩
  · unfold varve_keys.batch.Member.new
    rw [wipe_ok, bind_tc_ok, array_ne, bind_tc_ok, if_pos (decide_eq_true ne)]
  · have n := hs.2.1
    unfold varve_keys.batch.Member.new varve_keys.batch.Member.start
    simp only [(reads c).1, (reads c).2.1, (reads c).2.2.1, (reads c).2.2.2.1, (reads c).2.2.2.2, deref_len]
    rw [wipe_ok, bind_tc_ok, array_ne, bind_tc_ok]
    by_cases e : x.head.sid ≠ st.sid
    · rw [if_pos (decide_eq_true e)]; exact ret rfl
    rw [if_neg (by simpa using e)]
    (try dsimp only); refine spec_bind hroot ?_; rintro root -
    (try dsimp only); refine spec_bind (Refine.Seed.Proof.sets.2.1 st.n c.faulty.deref n) ?_; rintro act hact
    have big := usize_big
    have la : act.val.length ≤ st.n.val := by rw [← Rust.nats_length, hact]; exact (List.length_filter_le _ _).trans (by simp)
    have lf : c.faulty.val.length < 2 ^ 16 := hlen
    step as ⟨i2, hi2⟩
    refine spec_bind (Pₘ := fun _ => True) (by split <;> exact ret trivial) ?_
    rintro (_ | _) -
    · exact ret rfl
    · rw [if_pos rfl, session.Carry.impl.seed, bind_tc_ok, source.Source.impl.owner, bind_tc_ok]
      split
      · exact ret rfl
      rw [array_ne, bind_tc_ok, if_pos (decide_eq_true (ne.resolve_right fun a => ‹¬ (c.seed.owner != me) = true› (bne_iff_ne.2 a)))]; exact ret rfl
  · unfold varve_keys.batch.Member.finish
    rw [wipe_ok, bind_tc_ok, session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok, if_pos (decide_eq_true ne)]
  · unfold varve_keys.batch.Member.round
    rw [wipe_ok, bind_tc_ok, step_other r id b ne]
    refine spec_bind (early_returns hH hs r hk b) fun y _ => ?_
    split
    exacts [ret (.inr rfl), ret (.inl rfl)]

theorem new : New := by
  intro H st γ π me x c hH hs hroot ⟨hsid, hrun⟩ hme hf hlen
  have n := hs.2.1
  unfold varve_keys.batch.Member.new varve_keys.batch.Member.start
  simp only [(reads c).1, (reads c).2.1, (reads c).2.2.1, (reads c).2.2.2.1, (reads c).2.2.2.2, deref_len]
  rw [wipe_ok, bind_tc_ok, array_ne, bind_tc_ok, if_neg (by simp [hsid])]
  (try dsimp only); refine spec_bind hroot ?_; rintro root hr
  (try dsimp only); refine spec_bind (Refine.Seed.Proof.sets.2.1 st.n c.faulty.deref n) ?_; rintro act hact
  rw [deref_eq, slice_val] at hact
  have big := usize_big
  have la : act.val.length = ((List.range' 1 st.n.val).filter fun j => j ∉ nats c.faulty.val).length := by
    rw [← Rust.nats_length, hact]
  have la' : act.val.length ≤ st.n.val := by rw [la]; exact (List.length_filter_le _ _).trans (by simp)
  have lf : c.faulty.val.length < 2 ^ 16 := hlen
  step as ⟨i2, hi2⟩
  have eS : (i2 = st.n ∧ c.faulty.len ≤ st.f) ↔ c.faulty.val.Nodup ∧ (∀ j ∈ c.faulty.val, 1 ≤ j.val ∧ j.val ≤ st.n.val) ∧
      c.faulty.val.length ≤ st.f.val := by
    have := sizes_iff st.n.val (nats c.faulty.val)
    rw [← la, Rust.nats_length] at this
    simp only [nats, List.forall_mem_map, List.nodup_map_iff (fun a b (e : UScalar.val a = UScalar.val b) => UScalar.eq_of_val_eq e)] at this
    have h2 : i2.val = act.val.length + c.faulty.val.length := by simpa using hi2
    have fl : (c.faulty.len ≤ st.f) ↔ c.faulty.val.length ≤ st.f.val := by simp
    have nl : i2 = st.n ↔ act.val.length + c.faulty.val.length = st.n.val := by
      rw [← h2]; exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩
    rw [fl, nl, this, and_assoc]
  have eA : Admits st γ π c ↔ c.faulty.val.Nodup ∧ (∀ j ∈ c.faulty.val, 1 ≤ j.val ∧ j.val ≤ st.n.val) ∧
      c.faulty.val.length ≤ st.f.val ∧ c.run = x.head.run ∧ (∀ j ∈ act.val, j.val ∈ nats c.keys.parties.val) ∧
      me.val ∈ nats act.val ∧ 1 ≤ c.batch.val ∧ c.batch.val ≤ st.f.val + 1 ∧ st.plan.count.val ≠ 0 := by
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
      have ea := numbers_start hs c a5
      refine ⟨a3, a5, a4, dig_inj (a9.trans hrun.symm), fun j hj => ?_, ?_, a1, a2, a11⟩
      · exact a10 _ (by rw [ea, ← hact]; exact List.mem_map_of_mem hj)
      · rw [hact, hme]
        exact List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨a6, by omega⟩, decide_eq_true a8⟩
    · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      have ea := numbers_start hs c a2
      rw [hact, hme] at a6
      obtain ⟨b1, b2⟩ := List.mem_filter.1 a6
      have b1 := List.mem_range'_1.1 b1
      refine ⟨a7, a8, a1, a3, a2, by omega, by omega, of_decide_eq_true b2, by rw [a4, hrun], fun j hj => ?_, a9⟩
      rw [ea, ← hact] at hj
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
      exact a5 y hy
  have e0 := hf.1
  have ev : key c.seed.seed.val = π.seed ∧ c.seed.owner.val = π.me ∧ dig c.seed.context = dig st.sid := by
    simpa [sourceOf] using e0
  by_cases S : c.faulty.val.Nodup ∧ (∀ j ∈ c.faulty.val, 1 ≤ j.val ∧ j.val ≤ st.n.val) ∧ c.faulty.val.length ≤ st.f.val
  swap
  · have : (if i2 = st.n then ok (decide (c.faulty.len ≤ st.f)) else ok false : Result Bool) = ok false := by
      split_ifs with h
      · exact congrArg ok (decide_eq_false fun a => S (eS.1 ⟨h, a⟩))
      · rfl
    rw [this]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    exact ret (by rw [if_neg fun a => S ⟨(eA.1 a.1).1, (eA.1 a.1).2.1, (eA.1 a.1).2.2.1⟩])
  have S' := eS.2 S
  rw [if_pos S'.1, decide_eq_true S'.2]
  simp only [session.Carry.impl.seed, bind_tc_ok, if_true]
  rw [source.Source.impl.owner, bind_tc_ok, if_neg (by simp [UScalar.eq_of_val_eq (ev.2.1.trans hme.symm)]),
    array_ne, bind_tc_ok, if_neg (by simp [hf.2.2.2.2]), array_ne]
  simp only [bind_tc_ok]
  by_cases R : c.run = x.head.run
  swap
  · rw [if_pos (decide_eq_true R)]
    exact ret (by rw [if_neg fun a => R (eA.1 a.1).2.2.2.1])
  rw [if_neg (by simp [R])]
  (try dsimp only); refine spec_bind (ring_holds_spec c.keys act.deref) ?_; rintro b1 hb1
  rw [deref_eq, slice_val] at hb1
  by_cases K : ∀ j ∈ act.val, j.val ∈ nats c.keys.parties.val
  swap
  · rw [if_neg (fun e => K (hb1.1 e))]
    exact ret (by rw [if_neg fun a => K (eA.1 a.1).2.2.2.2.1])
  rw [if_pos (hb1.2 K)]
  (try dsimp only); refine spec_bind (place_spec act.deref me) ?_; rintro o ho
  rw [deref_eq, slice_val] at ho
  have pn := place_none ho
  by_cases P : me.val ∈ nats act.val
  swap
  · have : o.isNone = true := by rw [pn]; simp [P]
    simp only [this, if_true]
    exact ret (by rw [if_neg fun a => P (eA.1 a.1).2.2.2.2.2.1])
  have : o.isNone = false := by rw [pn]; simp [P]
  simp only [this, Bool.false_eq_true, if_false]
  have lt1 : (c.batch < 1#usize) ↔ ¬ 1 ≤ c.batch.val := by
    constructor
    · intro h; have := (UScalar.lt_equiv _ _).1 h; simp at this; omega
    · intro h; exact (UScalar.lt_equiv _ _).2 (by simp; omega)
  by_cases B1 : 1 ≤ c.batch.val
  swap
  · simp only [lt1.2 B1, if_true]
    exact ret (by rw [if_neg fun a => B1 (eA.1 a.1).2.2.2.2.2.2.1])
  simp only [show ¬ c.batch < 1#usize from fun h => lt1.1 h B1, if_false]
  step as ⟨i3, hi3⟩
  have gt1 : (c.batch > i3) ↔ ¬ c.batch.val ≤ st.f.val + 1 := by
    constructor
    · intro h; have := (UScalar.lt_equiv _ _).1 h; omega
    · intro h; exact (UScalar.lt_equiv _ _).2 (by omega)
  by_cases B2 : c.batch.val ≤ st.f.val + 1
  swap
  · simp only [gt1.2 B2, if_true]
    exact ret (by rw [if_neg fun a => B2 (eA.1 a.1).2.2.2.2.2.2.2.1])
  simp only [show ¬ c.batch > i3 from fun h => gt1.1 h B2, if_false]
  have ec : (st.plan.count = 0#usize) ↔ ¬ st.plan.count.val ≠ 0 := by
    constructor
    · intro h; rw [h]; simp
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  by_cases C : st.plan.count.val ≠ 0
  swap
  · simp only [ec.2 C, if_true]
    exact ret (by rw [if_neg fun a => C (eA.1 a.1).2.2.2.2.2.2.2.2])
  simp only [show ¬ st.plan.count = 0#usize from fun h => ec.1 h C, if_false]
  have A : Admits st γ π c := eA.2 ⟨S.1, S.2.1, S.2.2, R, K, P, B1, B2, C⟩
  have mr : me.val ≤ st.n.val := by
    rw [hact] at P; have := List.mem_range'_1.1 (List.mem_filter.1 P).1; omega
  (try dsimp only); refine spec_bind (Refine.Seed.Proof.sets.2.2.1 c.faulty.deref (fun j hj => by
    rw [deref_eq, slice_val] at hj; have := S.2.1 j hj; omega)) ?_; rintro a ha
  rw [deref_eq, slice_val] at ha
  (try dsimp only); refine spec_bind (hH.2.1 root c.batch a) ?_; rintro base hbase
  (try dsimp only); refine spec_bind (signer_is hH.1 c.seed (by omega)) ?_; rintro o1 ho1
  rw [e0] at ho1
  cases o1 with
  | none =>
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (by rw [if_neg fun a => by simp [signer, ← ho1] at a])
  | some val =>
  obtain ⟨sg, vk⟩ := val
  have hsg : signer H st π = some sg := by simp [signer, ← ho1]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  unfold source.Source.under source.Source.new
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (source_key_spec H.S hH.1 { seed := { val := c.seed.seed.val }, owner := c.seed.owner, context := base }
    8#u8 0#u16 (by simp only; omega)) ?_
  rintro z hz
  refine spec_bind (source_key_spec H.S hH.1 { seed := { val := c.seed.seed.val }, owner := c.seed.owner, context := base }
    3#u8 0#u16 (by simp only; omega)) ?_
  rintro z1 hz1
  simp only [varve_keys.blame.Record.new, bind_tc_ok]
  refine ret ?_
  rw [if_pos ⟨A, by rw [hsg]; rfl⟩]
  refine ⟨_, rfl, ?_⟩
  have en : dig base = nameOf (planOf H st γ (start st c)) (start st c) := by
    rw [hbase, hr, ha]
    show H.batch γ.root c.batch.val (setBytes (nats c.faulty.val)) =
      H.batch γ.root ((Fin.ofNat (st.f.val + 2) (c.batch.val - 1)).val + 1) (setOfPoints (pts c.faulty.val))
    congr 1
    · rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · refine setBytes_congr fun j h1 h2 => ?_
      rw [show (rising (pts c.faulty.val)).map ZMod.val = numbers (pts c.faulty.val) from rfl, mem_numbers (by omega),
        pts_iff (fun y hy => (S.2.1 y hy).2.trans n) (by omega)]
  have e1 : key c.seed.seed.val = π.seed := ev.1
  have e2 : c.seed.owner.val = π.me := ev.2.1
  refine ⟨hme, rfl, en, en, hrun, hr, by rw [Session.words, hact, numbers_start hs c S.2.1], ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [if_pos (show last st (start st c) < 25 by simp [last, start])]
    simp only [sourceOf, Prod.mk.injEq]
    refine ⟨?_, hme, en⟩
    rw [hz, e1, e2, en]; rfl
  · simp only [sourceOf, Prod.mk.injEq]
    refine ⟨?_, hme, en⟩
    rw [hz1, e1, e2, en]; rfl
  · rw [if_neg (by simp)]; rfl
  · rw [if_neg (by simp)]; rfl
  · rw [if_neg (by simp [start])]; exact en
  · rw [if_neg (by simp [start])]; rfl
  · rfl
  · rw [if_neg (by simp [last, start])]; rfl
  · rw [if_neg (by simp [last, start])]; rfl
  · rw [if_pos (by simp [last, start])]
  · rw [if_pos (by simp [last, start])]
  · rw [if_pos (by simp [last, start]), hsg]
  · refine ⟨by simp [present], fun j => by simp [start]⟩
  · rw [if_neg (by simp [last, start])]

omit [varve_keys.Ext] in
/-- The first T posts that show the root prove it, at any step. -/
theorem proves_at {H : Session.Calls} (hs : SetupOk st) {b : Slice U8} {ps : List log.Post} {x} {root : Dig} {step : ℕ}
    (h : Session.Proof.Reads H st (dig st.sid) step st.keys b ps x)
    (hl : st.t.val ≤ ((ps.map Log.posted).filter fun p => decide (Ends.Good (nats b.val) (Log.bytesOf root) p)).length) :
    Session.Proves H st step root ((((ps.map Log.posted).filter fun p => decide (Ends.Good (nats b.val) (Log.bytesOf root) p)).take
      st.t.val).flatMap (Ends.piece (nats b.val))) := by
  set L := ((ps.map Log.posted).filter fun p => decide (Ends.Good (nats b.val) (Log.bytesOf root) p)).take st.t.val with hL
  have n := hs.2.1
  have len : L.length = st.t.val := by rw [hL, List.length_take]; omega
  have mem : ∀ q ∈ L, ∃ p ∈ ps, q = Log.posted p ∧ Ends.Good (nats b.val) (Log.bytesOf root) q := fun q hq => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_mem_take hq)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
    exact ⟨p, hp, rfl, of_decide_eq_true h2⟩
  have each : ∀ q ∈ L, (Ends.piece (nats b.val) q).length = 3310 := fun q hq => by
    obtain ⟨p, hp, rfl, g⟩ := mem q hq
    exact Ends.piece_length (h.within p hp).2.1 g
  have rise : L.Pairwise (·.sender < ·.sender) :=
    ((List.pairwise_map.2 h.rise : (ps.map Log.posted).Pairwise (·.sender < ·.sender)).sublist List.filter_sublist).sublist
      (List.take_sublist ..)
  have one : ∀ k (hk : k < L.length), (L.flatMap (Ends.piece (nats b.val))).getD (3310 * k) 0 = L[k].sender ∧
      ((L.flatMap (Ends.piece (nats b.val))).drop (3310 * k + 1)).take 3309 = Log.within (nats b.val) L[k].sig := fun k hk => by
    obtain ⟨R, e⟩ := Ends.blocks_drop _ L each k hk
    have l := each _ (List.getElem_mem hk)
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, ← Nat.add_zero (3310 * k), ← List.getElem?_drop, e]; rfl
    · rw [← List.drop_drop, e]
      exact List.take_left' (by simpa [Ends.piece] using l)
  refine ⟨by rw [Ends.blocks_length _ _ each, len, mul_comm], (Ends.chain_iff _ _).2 fun k hk => ?_, fun k hk => ?_⟩
  · rw [(one k (by omega)).1]
    split_ifs with c
    · obtain ⟨p, hp, e, -⟩ := mem _ (List.getElem_mem (show k < L.length by omega))
      rw [e]; exact (h.range p hp).1
    · rw [(one (k - 1) (by omega)).1]
      exact List.pairwise_iff_getElem.1 rise _ _ _ _ (by omega)
  · obtain ⟨e1, e2⟩ := one k (by omega)
    obtain ⟨p, hp, e, g⟩ := mem _ (List.getElem_mem (show k < L.length by omega))
    rw [e] at g
    rw [e1, e2, e]
    have g1 : (msgOf b.val p).parts = [] := g.1
    have g3 : (msgOf b.val p).body = Log.bytesOf root := (span_eq _ _).symm.trans g.2.2
    have r := h.range p hp
    rcases h.shape p hp with ⟨s, -⟩ | ⟨s, -⟩
    · rw [g1, g3] at s
      have := h.signed p hp
      rw [show dig p.id = _ from s, ← span_eq] at this
      rw [Log.idOf, show (Log.posted p).sender % 256 = p.sender.val from Nat.mod_eq_of_lt (by show p.sender.val < _; omega)]
      exact this
    · rw [g1] at s; cases s

theorem finish : Finish := by
  intro H st γ π c m t r b hH hr own ha hm hh hl
  have hI := Reached.inv hm
  obtain ⟨-, hs, hk, -⟩ := hr
  have n := hs.2.1
  have n27 : last st m = 27 := last_some hl
  have me := hh.1
  have me2 : 1 ≤ π.me ∧ π.me ≤ st.n.val := ⟨ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1⟩
  have h6 := hh.2.2.2.2.2.1
  have h26 := hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [if_pos n27] at h26
  obtain ⟨k, hkm, hka⟩ := h26
  rw [Option.mem_def] at hkm
  have hlr : r.last = some .Show := by
    have := hh.2.1
    rw [n27] at this
    rcases e : r.last with _ | s
    · rw [e] at this; cases this
    · rw [e] at this; cases s <;> first | rfl | cases this
  unfold varve_keys.batch.Member.finish
  rw [wipe_ok, bind_tc_ok, session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok, if_neg (by simp [hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, own])]
  (try dsimp only); refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ bstep_eq r.last (some .Reveal)) ?_; rintro y hy
  rw [hy, hlr, decide_eq_false (by simp), hkm]
  simp only [Bool.false_eq_true, if_false]
  (try dsimp only); refine spec_bind (root_model hH hka) ?_; rintro d hd
  (try dsimp only); refine spec_bind (hH.2.2.2.2.2.2.1 r.table_root d) ?_; rintro root hroot
  (try dsimp only); refine spec_bind twenty_seven ?_; rintro i hi
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind ((log_claim.2.1.2.2.2.1 H.S.toCalls st.n st.keys st.sid _ r.me b (CallsAre.log_is hH.1) hk).2 (by omega)) ?_; rintro o ⟨h1, h2⟩
  rw [if_pos (by omega), hi, me] at h1
  have eroot : dig root = (planOf H st γ m).root (m.squares.getD 0) (m.digits.getD 0) (m.opened.getD 0) := by
    rw [hroot, h6, hd]; rfl
  have er : Log.bytesOf ((planOf H st γ m).root (m.squares.getD 0) (m.digits.getD 0) (m.opened.getD 0)) = nats root.val := by
    rw [← bytesOf_dig, eroot]
  rcases ep : Log.posts H.S.toCalls st.n.val st.keys (dig st.sid) 27 π.me (nats b.val) with _ | ps <;> rw [ep] at h1 <;>
    rcases o with y | a <;> simp only [Log.outcome, Option.elim, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1
  · subst h1
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret rfl
  subst h1
  have rd := (reads_of ep n (h2 y rfl)).1
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (Ends.collect_spec hs root y.slice b fun p hp => ⟨by have := rd.range p hp; omega, (h2 y rfl p hp).1, (h2 y rfl p hp).2.1⟩) ?_; rintro o ho
  rw [er]
  dsimp only at ho
  change (if (List.filter (fun p => decide (Ends.Good (nats b.val) (nats root.val) p)) (y.val.map Log.posted)).length < _ then _
    else _) at ho
  have eq : (y.val.map Log.posted).filter (fun p => decide (p.parts = [] ∧ p.sig.2 - p.sig.1 = 3309 ∧
      Log.within (nats b.val) p.body = nats root.val)) =
      (y.val.map Log.posted).filter fun p => decide (Ends.Good (nats b.val) (nats root.val) p) :=
    List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  split_ifs at ho with c
  · subst ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (by rw [eq, if_pos c])
  · obtain ⟨v, rfl, hv⟩ := ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    simp only [varve_keys.batch.need, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine ret ?_
    rw [eq, if_neg c]
    refine ⟨k, v, by rw [← hlr], rfl, hka, hv, ?_⟩
    have := proves_at (root := (planOf H st γ m).root (m.squares.getD 0) (m.digits.getD 0) (m.opened.getD 0)) hs rd
      (by rw [er]; omega)
    rw [er] at this
    exact (show octets v = _ from hv) ▸ this

/-- Reading with any ring: Malformed exactly when the framing breaks. -/
theorem read_any {H : Calls} (hH : CallsAre H) (hs : SetupOk st) (r : varve_keys.batch.Member) (hk : Log.KeysOk r.carry.keys)
    (h1 : 1 ≤ r.me.val) (h2 : r.me.val ≤ st.n.val) (ctx : Std.Array U8 48#usize) (s : varve_keys.batch.Step) (b : Slice U8) :
    varve_keys.batch.Member.read r st ctx s b ⦃ o => if Log.entriesFrom (nats b.val) 0 = none then o = .Err .Malformed else
      ∃ ps, o = .Ok ps ⦄ := by
  have hn := hs.2.1
  unfold varve_keys.batch.Member.read session.Carry.impl.keys
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind ((log_claim.2.1.2.2.2.1 H.S.toCalls st.n r.carry.keys ctx _ r.me b (CallsAre.log_is hH.1) hk).2 (by omega)) ?_; rintro o ⟨a1, -⟩
  rw [if_pos ⟨h1, h2⟩] at a1
  cases e : Log.posts H.S.toCalls st.n.val r.carry.keys (dig ctx) (IScalar.hcast .U8 (read_discriminant s : Isize)).val r.me.val
    (nats b.val) with
  | none =>
    rw [e] at a1
    have : Log.entriesFrom (nats b.val) 0 = none := by simpa [Log.posts] using e
    cases o <;> cases a1
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    exact ret (by rw [if_pos this])
  | some ps =>
    rw [e] at a1
    have : Log.entriesFrom (nats b.val) 0 ≠ none := fun a => by simp [Log.posts, a] at e
    cases o <;> cases a1
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (of_parties_spec _ s _) ?_; rintro w -
    exact ret (by rw [if_neg this]; exact ⟨w, rfl⟩)

theorem stops : Stops := by
  intro H st id r b hH hs hk h1 h2
  refine ⟨fun own hl => ?_, fun hl hkeys => ?_⟩
  · have hl' : r.last = some .Reveal ∨ r.last = some .Show := hl
    rw [round_late id b hl']
    unfold varve_keys.batch.Member.step
    rw [session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok, if_neg (by simp [own])]
    obtain ⟨s, hs1, hs2⟩ : ∃ s, r.last = some s ∧ (s = .Reveal ∨ s = .Show) := by
      rcases hl' with e | e <;> exact ⟨_, e, by simp⟩
    rw [hs1]
    dsimp only
    (try dsimp only); refine spec_bind (read_any hH hs r hk h1 h2 r.context s b) ?_; rintro o ho
    split_ifs at ho with c
    · subst ho
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      exact ret (by simp [c])
    obtain ⟨ps, rfl⟩ := ho
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    have d : (IScalar.hcast .U8 (read_discriminant s : Isize)).val ≥ 23 := by
      rcases hs2 with rfl | rfl <;> simp [read_discriminant, varve_keys.batch.Step.read_discriminant, IScalar.hcast_val_eq]
    (try dsimp only); refine spec_bind (step_add 5#isize (by scalar_tac)) ?_; rintro i hi
    have : (IScalar.hcast .U8 i).val = 22 := by scalar_tac
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok]
    have ec : (Log.entriesFrom (nats b.val) 0).isSome := by cases e : Log.entriesFrom (nats b.val) 0 <;> simp_all
    simp only [ec, if_true]
    rcases hs2 with rfl | rfl
    all_goals
      split
      · exact ret (by rw [← hs1])
      · (try dsimp only); refine spec_bind (step_add 4#isize (by scalar_tac)) ?_; rintro i2 hi2
        rw [if_neg (by scalar_tac)]
        exact ret (by rw [← hs1])
  · unfold varve_keys.batch.Member.finish
    rw [wipe_ok, bind_tc_ok, session.Carry.impl.sid, bind_tc_ok, array_ne, bind_tc_ok]
    split
    · exact ret rfl
    (try dsimp only); refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ bstep_eq r.last (some .Reveal)) ?_; rintro y hy
    rw [hy, decide_eq_false hl, hkeys]
    exact ret rfl

end Refine.Seed.Batch.Proof
