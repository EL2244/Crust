import Refine.GlazeLevers.Proof.Check.Run
/-! # Tags and ranges, the digit tests and K9 -/
noncomputable section
namespace Refine.GlazeLevers.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical Finset
open glaze_lasting (zq.Zq error.Abort)
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Moulin (secret_deref secret_deref_mut secret_new)
open GlazeSamples (Loaded IsLoaded IsWrite IsToward IsOn Load.Laws Packed.Laws Tags.Joins hashed dot)
open GlazeSamples.Check (Call Read Tested lane_step lane_end powers_of toward_spec hashed_length)
open GlazeLasting (ZQ IsZ AreZ Alike PairsIs outcome need due packZ isZ_zero check_eq need_then need_ok need_pos need_neg branch_ok branch_err residual_err others_mem others_length)
open GlazeLasting.Check (Claim ClaimsAre Few PowersAre timesX joined inner lanes weights target context held_iff held_length held_get held_set rel_get rel_push
  range_map_succ vec_at vec_mut vec_at' vec_mut' slice_at range_set range_at set_z zclone to_vec_of take_succ! nats_at deref_z or_zero gate alike_of check_alike go_opt)

theorem ok_then {α} (g : Unit → Except error.Abort α) : (Except.ok () >>= g) = g () := rfl
theorem read_ok {σ : Sess} {step cx x m} (h : σ.read step cx x 5 = .ok m) : m.length = σ.others.length ∧ ∀ a ∈ m, a.1.length = 5 ∧ a.2.1.length = 83 := by
  simp only [Sess.read, need_then] at h
  split_ifs at h with a b c
  cases h
  refine ⟨by simp [GlazeJoined.cut], fun a ha => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c y hy)
  have := GlazeLasting.unpackZ_length hv
  exact ⟨by simpa [hv] using this.1, this.2⟩

variable [Ext] [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [Class.Laws] [B : Session.Base]
omit [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [Class.Laws] in
theorem read_spec {s σ L l c C} (m : Slice U8) (h : SessionIs s σ) (hl : IsLoaded L l) (hc : CallIs σ.size c C) :
    check.Session.read_check s L c m ⦃ r => Alike (fun a b => ReadIs σ.size a b ∧ b.call = C) r (read σ l C (bytes m.val)) ⦄ := by
  have lo : σ.others.length + 1 = σ.size := others_length h.pairs.2.2.2.2.1
  unfold check.Session.read_check read
  refine spec_bind (B.admitted h hl) fun r hr => ?_
  rw [← hr]
  rcases r with _ | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rfl
  simp only [branch_ok, bind_tc_ok]
  have rd := B.read check.STEP c.context m session.LANES h lanes_val.le
  rw [step_val, lanes_val, hc.cx] at rd
  refine spec_bind rd fun y hy => ?_
  cases y <;> cases e : σ.read 12 C.cx (bytes m.val) 5 <;> simp only [e, Alike] at hy
  · have := read_ok e
    simp only [branch_ok, bind_tc_ok, spec_ok]
    exact ⟨⟨hc, hy, by dsimp only; omega, this.2⟩, rfl⟩
  · subst hy; simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rfl

variable [Load.Laws] [Packed.Laws] [Tags.Joins]
theorem tests_loop {s σ L l r x} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ()) (hr : ReadIs σ.size r x)
    (o p : alloc.vec.Vec Usize) (ho : nats o.val = σ.others) (hp : nats p.val = σ.partners) (u : alloc.vec.Vec zq.Zq) (hu : AreZ u.val x.call.own)
    (f : alloc.vec.Vec U64) (lf : f.val.length = σ.others.length) (me : Usize) (hme : me.val = σ.pairs.party) :
    check.Session.test_loop ⟨0#usize, alloc.vec.Vec.len p⟩ s.weights L r.messages r.call.context r.call.beta r.call.lasting r.call.own r.call.class r.call.keys o p u
      (Array.make 1#usize [0#u64]) f me ⦃ y => let bad := (f.val.map (fun a => decide (a.val ≠ 0))).mapIdx fun k b => b || decide (Fails σ l x k)
        AreZ y.1.val (x.call.own.mapIdx fun i a => a + (x.messages.map (·.1[i]!)).sum) ∧ (y.2.1.val[0]!.val = 0 ↔ decide (true ∈ bad) = false) ∧
        y.2.2.val.map (fun a => decide (a.val ≠ 0)) = bad ⦄ := by
  obtain ⟨hc, hm, lm, each⟩ := hr
  have lo : σ.others.length + 1 = σ.size := others_length h.pairs.2.2.2.2.1
  have lp : p.val.length = σ.others.length := by rw [← nats_length, hp, Sess.partners, List.length_map]
  have lv : o.val.length = σ.others.length := by rw [← ho, nats_length]
  have lM := hm.length_eq
  have five := hc.own.2
  let was (k : ℕ) : Bool := decide (f.val[k]!.val ≠ 0)
  let bad (k : ℕ) : Bool := was k || decide (Fails σ l x k)
  unfold check.Session.test_loop
  refine index_loop _ (fun i (y : alloc.vec.Vec zq.Zq × Std.Array U64 1#usize × alloc.vec.Vec U64) =>
    AreZ y.1.val ((List.range 5).map fun j => x.call.own[j]! + ((x.messages.take i).map (·.1[j]!)).sum) ∧ (y.2.1.val[0]!.val = 0 ↔ ∀ k < i, bad k = false) ∧
    y.2.2.val.map (fun a => decide (a.val ≠ 0)) = (List.range σ.others.length).map fun k => if k < i then bad k else was k) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨hu.congr ?_, by simp, ?_⟩
    · exact List.ext_getElem (by simp [five]) fun i a _ => by simp [a]
    · refine List.ext_getElem (by simp [lf]) fun i a _ => ?_
      have : i < f.val.length := by simpa using a
      simp [was, this]
  · rintro k it it' ⟨u, a, g⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hk : k.val < σ.others.length := by simpa [lp] using hk
    obtain ⟨p1, p2, p3, p4⟩ := partner_of h hl on ad hk
    have kp : k.val < p.val.length := by omega
    have ko : k.val < o.val.length := by omega
    have kM : k.val < r.messages.val.length := by omega
    have kg : k.val < g.val.length := by have := congrArg List.length h3; simp at this; omega
    have ej := nats_at hp kp
    have eo := nats_at ho ko
    have hy := rel_get hm kM
    have ly := each x.messages[k.val]! (by rw [getElem!_pos x.messages _ (by omega)]; exact List.getElem_mem _)
    obtain ⟨w, ew, hw⟩ := weight_at h o.val[k.val] (eo ▸ p1)
    have old : decide (g.val[k.val].val ≠ 0) = was k.val := by
      have := List.getElem_of_eq h3 (i := k.val) (by simpa using kg); simpa using this
    simp only [check.Session.test_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at p k kp, vec_at o k ko, vec_at r.messages k kM]
    refine spec_bind (toward_spec hl _ (by rw [ej, p4]; exact p2) (by rw [ej, p4]; exact p3)) ?_
    rintro ⟨_, q⟩ ⟨-, a1, -, a2, a3⟩
    generalize r.messages.val[k.val] = z at hy ⊢
    obtain ⟨sent, bs, hash⟩ := z
    dsimp only at hy
    simp only [uncurry_apply_pair, ew, bind_tc_ok]
    refine spec_bind (due_spec (c := r.call) hc h.fine.size.2 k (by omega) hw a1 a2 a3 _ (deref_z hy.1) ly.1) fun d hd => ?_
    simp only [secret_deref, secret_deref_mut, lift, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
    refine spec_bind (add_spec _ _ h1 (deref_z hy.1) ly.1) fun u1 hu1 => ?_
    have lb : bs.val.length = 83 := by rw [← bytes_length, hy.2.1, ly.2]
    refine spec_bind (B.hashed _ _ me _ _ (deref_z hd) (by simp; omega) (by simp [GlazeSamples.Check.Call.sums])) fun a1 ha1 => ?_
    refine spec_bind (Packed.Laws.differ a1 _) fun b hb => ?_
    rw [ha1, deref_val, deref_val, hy.2.1, hy.2.2, hc.cx, hme, ej, eo] at hb
    have hb : b.val ≠ 0 ↔ Fails σ l x k.val := not_congr hb
    have now : decide ((g.val[k.val] ||| b).val ≠ 0) = bad k.val := by
      simp only [bad, ← old, ← hb, ne_eq, or_zero]; by_cases c : g.val[k.val].val = 0 <;> simp [c]
    have kg' : k.val < (g.set k (g.val[k.val] ||| b)).val.length := by simpa using kg
    have eg : (g.set k (g.val[k.val] ||| b)).val[k.val] = g.val[k.val] ||| b := by simp
    simp only [vec_mut g k kg, bind_tc_ok, uncurry_apply_pair, vec_at _ k kg', eg]
    step as ⟨a0, ha0⟩
    step as ⟨a2, ha2⟩
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · refine AreZ.congr (by simpa using hu1) (List.map_congr_left fun i _ => ?_)
      rw [take_succ! (by omega), List.map_append, List.sum_append]; simp [add_assoc]
    · have : a.val[0]! = a0 := by rw [ha0]; simp
      rw [this] at h2
      dsimp only
      rw [ha2, show (a.set 0#usize (a0 ||| (g.val[k.val] ||| b))).val[0]! = a0 ||| (g.val[k.val] ||| b) by simp, or_zero, h2, Nat.forall_lt_succ_right, ← now]
      simp
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, List.map_set, h3, now]; exact lane_step bad was ..
  · rintro it it' ⟨u, a, g⟩ e ⟨h1, h2, h3⟩
    simp only [check.Session.test_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    dsimp only at h1 h2 h3
    rw [vec_len_val, lp] at h1 h2 h3
    rw [List.take_of_length_le (by omega)] at h1
    rw [lane_end] at h3
    have all : ((f.val.map (fun a => decide (a.val ≠ 0))).mapIdx fun k b => b || decide (Fails σ l x k)) = (List.range σ.others.length).map bad :=
      List.ext_getElem (by simp [lf]) fun i a _ => by
        have : i < f.val.length := by simpa using a
        simp [bad, was, this]
    refine ⟨_, rfl, h1.congr (List.ext_getElem (by simp [five]) fun i a b => ?_), ?_, all ▸ h3⟩
    · have : i < x.call.own.length := by simpa using b
      simp [this]
    · rw [all, h2]; simp

theorem test_spec {s σ L l r x} (more : Slice U64) (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (hr : ReadIs σ.size r x) :
    check.Session.test s L r more ⦃ a => let y := test σ l x (more.val.map (·.val ≠ 0))
      Alike (fun u b => TestedIs u.1 b.1 ∧ IsWrite u.2 b.2.1 ∧ IsLoaded a.2 b.2.2 ∧ ∃ failed, b.2 = l.mark σ.partners failed) a.1 y ∧ ∀ e, y = .error e → a.2 = L ⦄ := by
  have hc := hr.1
  unfold check.Session.test test
  refine spec_bind (B.admitted h hl) fun y hy => ?_
  rcases y with _ | e
  swap
  · rw [← hy]; simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; exact ⟨rfl, fun _ _ => trivial⟩
  have ad : σ.admitted l = .ok () := hy.symm
  simp only [branch_ok, bind_tc_ok, ad]
  refine spec_bind (B.others h) fun o ho => spec_bind (B.partners h) fun p hp => ?_
  have lp : p.val.length = σ.partners.length := by rw [← nats_length, hp]
  have lq : σ.partners.length = σ.others.length := by simp [Sess.partners]
  rw [ok_then, check_eq, need_then]
  by_cases c : more.val.length = σ.partners.length
  swap
  · rw [if_neg (c := List.length _ = _) (by simpa using c), if_neg (by simp only [decide_eq_true_eq, UScalar.eq_equiv, vec_len_val, Slice.len_val, Slice.length]; omega)]
    simp [branch_err, residual_err, Alike]
  rw [if_pos (c := List.length _ = _) (by simpa using c), if_pos (by simp only [decide_eq_true_eq, UScalar.eq_equiv, vec_len_val, Slice.len_val, Slice.length]; omega)]
  simp only [branch_ok, secret_deref, secret_new, to_vec_of zq.Zq.Insts.CoreCloneClone zclone, to_vec_of core.clone.CloneU64 fun _ => rfl, bind_tc_ok]
  refine spec_bind (GlazeLasting.Streams.Laws.own h.pairs) fun me hme => ?_
  refine spec_bind (tests_loop h hl on ad hr o p ho hp _ (by simpa using hc.own.1) ⟨more⟩ (c.trans lq) me hme) ?_
  rintro ⟨u, a, g⟩ ⟨h1, h2, h3⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (Load.Laws.mark p.deref g.deref hl ?_ ?_) ?_
  · intro j hj
    have : j.val ∈ σ.partners := hp ▸ List.mem_map_of_mem (by simpa using hj)
    obtain ⟨o, ho, e⟩ := List.mem_map.1 this
    rw [← e, getElem!_pos σ.pairs.set o (others_mem.1 ho).1]
    exact h.pairs.2.2.1 _ (List.getElem_mem _)
  · have := congrArg List.length h3
    simp only [List.length_map, List.length_mapIdx] at this
    show g.deref.val.length = p.deref.val.length
    rw [deref_val, deref_val, this, lp]; exact c
  rintro ⟨w, L1⟩ ⟨g1, g2⟩
  dsimp only at h3
  simp only [deref_val, hp, h3] at g1 g2
  exact (spec_ok _).2 ⟨⟨⟨h1, hc.due.1, ⟨by simp [hc.own.2], hc.due.2⟩, h2⟩, g1, g2, _, rfl⟩, nofun⟩

omit [Class.Laws] [Load.Laws] [Packed.Laws] [Tags.Joins] in
theorem accept_of {s σ L l t T} (h : SessionIs s σ) (hl : IsLoaded L l) (ht : TestedIs t T) : check.Session.accept s L t ⦃ r => outcome id r = accept σ l T ⦄ := by
  have sz := h.fine.size
  unfold check.Session.accept accept
  simp only [secret_deref, bind_tc_ok, verdict_eq]
  step as ⟨a, ha⟩
  refine spec_bind (B.passed a T.failed h hl (by rw [ha, ← ht.2.2.2]; simp)) fun r hr => ?_
  rw [← hr]
  rcases r with _ | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rfl
  simp only [branch_ok, bind_tc_ok, lift]
  refine spec_bind (B.constants h) fun b0 hb0 => spec_bind (GlazeLasting.Streams.Laws.len h.pairs) fun n hn => ?_
  change n.val = σ.size at hn
  have c := usize_cast_u64 n
  step as ⟨k, hk⟩
  refine spec_bind (MoulinUnaided.Ring.mul_u64_spec b0.lane_bound k) fun b hb => ?_
  have ek : k.val = σ.size - 1 := by omega
  have lim : (0 : ℤ) ≤ (σ.size - 1 : ℕ) * 2 ^ 111 ∧ ((σ.size - 1 : ℕ) * 2 ^ 111 : ℤ) < 2 ^ 190 := by
    have : ((σ.size - 1 : ℕ) : ℤ) ≤ 32 := by omega
    have two : (0 : ℤ) ≤ 2 ^ 111 := pow_nonneg zero_le_two _
    exact ⟨mul_nonneg (Nat.cast_nonneg _) two, (mul_le_mul_of_nonneg_right this two).trans_lt (by decide +kernel)⟩
  rw [hb0, ek, mul_comm, MoulinUnaided.Ring.wrap_eq (by rw [abs_of_nonneg lim.1]; exact lim.2.trans (by norm_num))] at hb
  refine spec_bind (GlazeLasting.Check.verdict_loop _ _ ht.1 ht.2.1 (ht.2.2.1.1.trans ht.2.2.1.2.symm) hb lim) ?_
  rintro ⟨p, q⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [uncurry_apply_pair, check_eq, bind_tc_ok, decide_eq_true_eq, h1, h2]
  show _ ⦃ r => outcome id r = need _ _ >>= _ ⦄
  rw [need_then]
  split
  · simp only [branch_ok, bind_tc_ok, spec_ok, need]; split <;> rfl
  · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rfl
omit [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [Class.Laws] B [Load.Laws] [Packed.Laws] [Tags.Joins] in
theorem ended_of (s : session.Session) (L g x vw) (h : s.stage.val = 255) : check.Session.check s L g x vw = .ok (.Err .State, s) := by
  have : ¬ s.stage = session.READY := fun e => by rw [e] at h; simp [session.READY] at h
  simp [check.Session.check, session.Session.ready, this, check_eq, branch_err, residual_err]

end Refine.GlazeLevers.Check
