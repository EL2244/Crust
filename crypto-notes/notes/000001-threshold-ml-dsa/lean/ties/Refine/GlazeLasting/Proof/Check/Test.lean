import Refine.GlazeLasting.Proof.Check.Opened
/-! # The test of all messages, and K9 -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open MoulinUnaided.Ring (big Mask)
open Moulin (secret_deref secret_deref_mut secret_new)

theorem read_ok {σ : Sess} {step cx x size count m} (h : σ.read step cx x size count = .ok m) : m.length = σ.others.length ∧ ∀ a ∈ m, a.1.length = count := by
  simp only [Sess.read, need_then] at h
  split_ifs at h with a b c
  cases h
  refine ⟨by simp [GlazeJoined.cut], fun a ha => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c y hy)
  simpa [hv] using (unpackZ_length hv).1
theorem erased_length (p g V) : (erased p g V).length = V.length := by simp [erased]
theorem or_zero (a b : U64) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by rw [UScalar.val_or, Nat.or_eq_zero_iff]

variable [Ext] [Arith.Laws] [Streams.Laws] [Code.Laws] [Trees.Laws] [Store.Laws] [B : Session.Base]
omit [Streams.Laws] [Trees.Laws] [Store.Laws] in
theorem forget_spec {s : session.Session} {p} (hp : planOf s.plan = p) (fit : p.Fits) (k g : Usize) (hg : g.val < p.groups) (kk : k.val < s.keys.val.length) {K}
    (hK : IsTable s.keys.val[k.val].keys K) (lK : K.length = p.places) : check.Session.forget s k g ⦃ r =>
      ∃ v t, r = { s with keys := v } ∧ v.val = s.keys.val.set k.val t ∧ IsTable t.keys (erased p g.val K) ⦄ := by
  have := fit.2.2.2.1
  unfold check.Session.forget check.Session.forget_loop
  refine two_turns _ (fun e r => ∃ v t, r = { s with keys := v } ∧ v.val = s.keys.val.set k.val t ∧
    IsTable t.keys ((List.range e).foldl (fun U i => U.set (p.cover g.val i) 0) K)) _ _ ⟨_, _, rfl, by simp, hK⟩ ?_ ?_
  · rintro e it it' _ he n ⟨v, t, rfl, h1, h2⟩
    have hv : k.val < v.val.length := by rw [h1]; simpa using kk
    have ev : v.val[k.val] = t := by simp [h1]
    have lt := cover_lt hg he
    have len : ((List.range e.val).foldl (fun U i => U.set (p.cover g.val i) 0) K).length = K.length := by
      have : e.val = 0 ∨ e.val = 1 := by omega
      rcases this with c | c <;> simp [c]
    simp only [check.Session.forget_loop.body, n, bind_tc_ok, uncurry_apply_pair, vec_mut v k hv, ev]
    refine spec_bind (B.cover _ g e (hp ▸ fit) (by omega) he) fun i hi => ?_
    rw [hp] at hi
    refine spec_bind (Code.Laws.erase _ _ i h2 (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, _, ⟨u⟩, rfl, by simp [h1], ?_⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hi ▸ hu
  · rintro it it' r n h
    simp only [check.Session.forget_loop.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

omit [Streams.Laws] [Code.Laws] [Trees.Laws] [Store.Laws] B in
theorem sums_loop (m : alloc.vec.Vec (alloc.vec.Vec zq.Zq × alloc.vec.Vec U8)) (k n : Usize) (hk : k.val < m.val.length) {y} (hy : AreZ m.val[k.val].1.val y)
    (ly : n.val ≤ y.length) (v : alloc.vec.Vec zq.Zq) {f : ℕ → ZQ} (hv : AreZ v.val ((List.range n.val).map f)) :
    check.Session.test_loop0_loop0 ⟨0#usize, n⟩ m v k ⦃ r => AreZ r.val ((List.range n.val).map fun l => f l + y[l]!) ⦄ := by
  have := hy.length
  unfold check.Session.test_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec zq.Zq) => AreZ r.val ((List.range n.val).map fun l => if l < i then f l + y[l]! else f l)) _ _ _ _ (by simp)
    (by simpa using hv) ?_ ?_
  · intro i it it' u hi e t
    have hu : i.val < u.val.length := by simpa [t.length] using hi
    have a := t.get hu
    rw [range_at _ hi, if_neg (by omega)] at a
    simp only [check.Session.test_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, secret_deref_mut, vec_mut u i hu, vec_at m k hk]
    generalize m.val[k.val] = z at hy this ⊢
    obtain ⟨z, _⟩ := z
    have hz : i.val < z.val.length := by dsimp only at this; omega
    simp only [uncurry_apply_pair, vec_at z i hz, bind_tc_ok]
    refine spec_bind (Arith.Laws.add_assign a (hy.get hz)) fun o ho => (spec_ok _).2 ⟨_, rfl, (set_z t ho i).congr ?_⟩
    rw [range_set]
    refine List.map_congr_left fun j _ => ?_
    rw [Function.update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; rfl)
  · intro it it' u e t
    simp only [check.Session.test_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, t.congr (List.map_congr_left fun l hl => if_pos (List.mem_range.1 hl))⟩

theorem tests_loop (big : 2 ^ 61 ≤ Usize.max) {s σ L l} {c : check.Call} {C} (h : SessionIs s σ) (ready : 2 ≤ σ.stage) (hl : IsLoaded L l) (on : σ.On l)
    (ad : σ.admitted l = .ok ()) (hc : CallIs σ.plan c C) (n : Usize) (hn : n.val = σ.others.length) (M : alloc.vec.Vec (alloc.vec.Vec zq.Zq × alloc.vec.Vec U8))
    {m : List (List ZQ × Common.Bytes)}
    (hm : List.Forall₂ (fun a b => AreZ a.1.val b.1 ∧ bytes a.2.val = b.2) M.val m) (lm : m.length = σ.others.length) (each : ∀ a ∈ m, a.1.length = σ.plan.lanes + 62)
    (sums : alloc.vec.Vec zq.Zq) (hs : AreZ sums.val C.own) (any : Std.Array U64 1#usize) (ha : any.val = [0#u64]) (failed : alloc.vec.Vec U64) (hf : failed.val.length = n.val) :
    Runs (check.Session.test_loop0 ⟨0#usize, n⟩ s L c.group c.context c.lasting c.fresh c.first c.own c.class s.plan.lanes M sums any failed)
      ((List.range m.length).mapM fun k => fails σ l C σ.others[k]! σ.keys[k]! m[k]!.1 m[k]!.2) fun r xs =>
      SessionIs r.1 { σ with keys := σ.keys.map (erased σ.plan C.group) } ∧ AreZ r.2.1.val (C.own.mapIdx fun i x => x + (m.map (·.1[i]!)).sum) ∧
      (r.2.2.1.val[0]!.val = 0 ↔ true ∉ xs) ∧ r.2.2.2.val.map (fun x => decide (x.val ≠ 0)) = xs ∧ xs.length = n.val := by
  have lo : σ.others.length + 1 = σ.size := others_length h.pairs.2.2.2.2.1
  have keys := h.fine.keys
  rw [if_neg (by omega)] at keys
  have el : s.plan.lanes.val = σ.plan.lanes := by rw [← h.plan]; rfl
  have lM := hm.length_eq
  rw [lm, ← hn]
  unfold check.Session.test_loop0
  refine runs_each _ _ (fun xs r => r.1.plan = s.plan ∧ SessionIs r.1 { σ with keys := (σ.keys.take xs.length).map (erased σ.plan C.group) ++ σ.keys.drop xs.length } ∧
    AreZ r.2.1.val ((List.range σ.plan.lanes).map fun i => C.own[i]! + ((m.take xs.length).map (·.1[i]!)).sum) ∧ (r.2.2.1.val[0]!.val = 0 ↔ true ∉ xs) ∧
    r.2.2.2.val.length = n.val ∧ (r.2.2.2.val.take xs.length).map (fun x => decide (x.val ≠ 0)) = xs) _ _ _ ⟨rfl, by simpa using h, hs.congr ?_, by simp [ha], hf, rfl⟩ ?_ ?_
  · exact List.ext_getElem (by simp [hc.own.2]) fun i h1 h2 => by simp [h1]
  · rintro k it it' ⟨t, u, a, f⟩ xs hk e ex ⟨h0, h1, h2, h3, h4, h5⟩
    dsimp only at h0 h1 h2 h3 h4 h5
    have kM : k.val < M.val.length := by omega
    have hy := rel_get hm kM
    have ly := each m[k.val]! (by rw [getElem!_pos m _ (by omega)]; exact List.getElem_mem _)
    have kk : k.val < t.keys.val.length := by rw [h1.keys.length_eq]; simp; omega
    have hK := rel_get h1.keys kk
    have eK : ((σ.keys.take xs.length).map (erased σ.plan C.group) ++ σ.keys.drop xs.length)[k.val]! = σ.keys[k.val]! := by
      simp [ex, List.getElem?_append_right, show k.val ≤ σ.keys.length by omega]
    dsimp only at hK
    rw [eK] at hK
    have lK : σ.keys[k.val]!.length = σ.plan.places := keys.2.1 _ (by rw [getElem!_pos σ.keys _ (by omega)]; exact List.getElem_mem _)
    have kf : k.val < f.val.length := by omega
    have add := fun v (hv : AreZ v.val _) => sums_loop M k s.plan.lanes kM hy.1 (by omega) v (f := fun i => C.own[i]! + ((m.take xs.length).map (·.1[i]!)).sum) hv
    simp only [check.Session.test_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at M k kM]
    generalize M.val[k.val] = z at hy ⊢
    obtain ⟨z, w⟩ := z
    simp only [uncurry_apply_pair, secret_deref, secret_deref_mut, vec_mut f k kf, bind_tc_ok]
    have := opened_spec big h1 hl on ad hc k (show _ < σ.size by omega) kk hK lK z.deref (deref_z hy.1) ly w.deref
    rw [deref_val w, hy.2] at this
    rw [← Option.map_id_apply (x := fails _ _ _ _ _ _ _)]
    refine Glaze.Runs.map this fun r b _ hr => ?_
    have kf' : k.val < (f.set k r).val.length := by simpa using kf
    have ef : (f.set k r).val[k.val] = r := by simp
    simp only [vec_at _ k kf', ef, bind_tc_ok, lift]
    step as ⟨a0, ha0⟩
    step as ⟨a2, ha2⟩
    refine spec_bind (add u (el ▸ h2)) fun u1 hu1 => ?_
    refine spec_bind (forget_spec h1.plan h.fine.plan k c.group (hc.numbers.1 ▸ hc.numbers.2.1) kk hK lK) ?_
    rintro _ ⟨v, tb, rfl, e1, htb⟩
    rw [hc.numbers.1] at htb
    have shift : ((σ.keys.take xs.length).map (erased σ.plan C.group) ++ σ.keys.drop xs.length).set k.val (erased σ.plan C.group σ.keys[k.val]!) =
        (σ.keys.take (xs ++ [b]).length).map (erased σ.plan C.group) ++ σ.keys.drop (xs ++ [b]).length := by
      have := set_take (l := σ.keys) (xs := (σ.keys.take xs.length).map (erased σ.plan C.group)) (x := erased σ.plan C.group σ.keys[k.val]!) (by simp; omega)
      rw [List.length_map, List.length_take, min_eq_left (by omega)] at this
      rw [← ex] at this ⊢
      rw [this, List.length_append, List.length_singleton, take_succ! (by omega), List.map_append, ex]; rfl
    refine (spec_ok _).2 ⟨_, rfl, h0, { h1 with keys := ?_, fine := { h.fine with keys := ?_ } }, ?_, ?_, by simpa using h4, ?_⟩
    · dsimp only [id]; rw [e1, ← shift]; exact rel_set h1.keys _ htb
    · rw [if_neg (by dsimp only; omega)]
      refine ⟨(by simp; omega : _ = σ.size), fun K hK => ?_, keys.2.2⟩
      rcases List.mem_append.1 hK with c | c
      · obtain ⟨K, d, rfl⟩ := List.mem_map.1 c
        exact (erased_length ..).trans (keys.2.1 K (List.mem_of_mem_take d))
      · exact keys.2.1 K (List.mem_of_mem_drop c)
    · rw [el] at hu1
      refine hu1.congr (List.map_congr_left fun i _ => ?_)
      rw [List.length_append, List.length_singleton, take_succ! (by omega), List.map_append, List.sum_append, ex]; simp [add_assoc]
    · have : a.val[0]! = a0 := by rw [ha0]; simp
      rw [this] at h3
      simp only [ha2, id, List.mem_append, List.mem_singleton, not_or]
      rw [show (a.set 0#usize (a0 ||| r)).val[0]! = a0 ||| r by simp, or_zero, h3, hr]
      cases b <;> simp
    · simp only [id, List.length_append, List.length_singleton, alloc.vec.Vec.set_val_eq]
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.take_set_of_le (by omega), h5]
      cases b <;> simp_all
  · rintro it it' ⟨t, u, a, f⟩ xs e ex ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [check.Session.test_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    dsimp only at h4 h5
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil] at h1
    rw [List.take_of_length_le (by omega)] at h2 h5
    refine ⟨_, rfl, h1, h2.congr (List.ext_getElem (by simp [hc.own.2]) fun i h1 h2 => ?_), h3, h5, ex⟩
    have : i < C.own.length := by simpa using h2
    simp [this]

theorem test_spec (big : 2 ^ 61 ≤ Usize.max) {s σ L l} {c : check.Call} {C} (x : Slice U8) (h : SessionIs s σ) (ready : 2 ≤ σ.stage) (hl : IsLoaded L l) (on : σ.On l)
    (hc : CallIs σ.plan c C) : Runs (check.Session.test s L c x) (test σ l C (bytes x.val)).run fun r y =>
      Alike (fun a b => TestedIs σ.plan a.1 b.1.1 ∧ IsWrite a.2 b.1.2.1 ∧ IsLoaded r.2.2 b.1.2.2 ∧ (∃ failed, b.1.2 = l.mark σ.partners failed) ∧
        SessionIs r.2.1 b.2 ∧ Keeps σ b.2) r.1 y ∧ ∀ e, y = .error e → r.2 = (s, L) := by
  have el : s.plan.lanes.val = σ.plan.lanes := by rw [← h.plan]; rfl
  have small := h.fine.plan.small.1
  unfold check.Session.test test
  refine gate (spec_mono (B.admitted h hl) fun _ => alike_of) (fun e => by simp [residual_err, Alike]) fun _ _ ad _ => ?_
  refine .step (spec_mono (B.partners h) fun p hp => .step (spec_mono (size_of _ (by omega)) fun i hi => .step (spec_mono (count_spec _ (by omega)) fun j hj => ?_)))
  have rd := B.read check.STEP c.context x i j h (by rw [hi, hj, size]; omega) (by rw [hi, size]; omega)
  rw [show check.STEP.val = 12 by simp [check.STEP], hi, hj, el, hc.cx] at rd
  refine gate rd (fun e => by simp [residual_err, Alike]) fun M m ok hm => ?_
  obtain ⟨lm, each⟩ := read_ok ok
  have lp : p.val.length = σ.others.length := by rw [← nats_length, hp, Sess.partners, List.length_map]
  simp only [secret_deref, secret_new, to_vec_of zq.Zq.Insts.CoreCloneClone zclone, bind_tc_ok, go_opt]
  refine .step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun f hf => ?_)
  refine .bind (tests_loop big h ready hl on ad hc _ (by simp [lp]) M hm lm each _ (by simpa using hc.own.1) _ rfl f (by simp [hf.1])) ?_
  rintro ⟨t, u, a, g⟩ xs - ⟨h1, h2, h3, h4, h5⟩
  simp only [uncurry_apply_pair]
  refine .some (spec_bind (Store.Laws.mark p.deref g.deref hl ?_ ?_) ?_)
  · intro j hj
    have : j.val ∈ σ.partners := hp ▸ List.mem_map_of_mem (by simpa using hj)
    obtain ⟨o, ho, e⟩ := List.mem_map.1 this
    rw [← e, getElem!_pos σ.pairs.set o (others_mem.1 ho).1]
    exact h.pairs.2.2.1 _ (List.getElem_mem _)
  · have := congrArg List.length h4
    simp only [List.length_map, h5, vec_len_val] at this
    simpa using this
  rintro ⟨w, L1⟩ ⟨g1, g2⟩
  dsimp only at h4
  simp only [deref_val, hp, h4] at g1 g2
  exact (spec_ok _).2 ⟨⟨⟨h2, hc.due.1, ⟨by simp [hc.own.2], hc.due.2⟩, by simpa using h3⟩, g1, g2, ⟨_, rfl⟩, h1, rfl, rfl, rfl, rfl, rfl⟩, nofun⟩

omit [Code.Laws] [Trees.Laws] [Store.Laws] B in
theorem verdict_loop (u : alloc.vec.Vec zq.Zq) (d : alloc.vec.Vec U64) {x y} (hu : AreZ u.val x) (hd : Holding d.val y) (e : x.length = y.length) {b} {n : ℤ}
    (hb : big b = n) (hn : 0 ≤ n ∧ n < 2 ^ 190) : check.Session.accept_loop ⟨0#usize, alloc.vec.Vec.len u⟩ u d b 0#u64 0#u64 ⦃ r =>
      (r.1 = 0#u64 ↔ ∀ a ∈ x, |a.valMinAbs| ≤ n) ∧ (r.2 = 0#u64 ↔ x.map (fun a => (a.valMinAbs : F)) = y) ⦄ := by
  have := hu.length
  have := held_length hd
  unfold check.Session.accept_loop
  refine index_loop _ (fun k (r : U64 × U64) => (r.1.val = 0 ↔ ∀ i < k, |x[i]!.valMinAbs| ≤ n) ∧ (r.2.val = 0 ↔ ∀ i < k, (x[i]!.valMinAbs : F) = y[i]!)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨p, q⟩ hi nx ⟨h1, h2⟩
    have hi' : i.val < u.val.length := by simpa using hi
    have hi2 : i.val < d.val.length := by omega
    simp only [check.Session.accept_loop.body, nx, bind_tc_ok, uncurry_apply_pair, secret_deref, vec_at u i hi', vec_at d i hi2, lift, MoulinUnaided.fp_value]
    refine spec_bind (Arith.Laws.centred (hu.get hi')) fun w hw => ?_
    have small : |big w| < 2 ^ 190 := by
      have := ZMod.natAbs_valMinAbs_le x[i.val]!
      have := Q_eq
      rw [hw, Int.abs_eq_natAbs]; omega
    refine spec_bind (MoulinUnaided.Ring.above_spec _ _ small (hb ▸ hn)) fun m hm => spec_bind (Streams.Laws.mod_p w) fun f hf => ?_
    refine spec_bind (MoulinUnaided.fp_sub hf (held_get hd hi2)) fun g hg => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := hm.eq_zero
      rw [UScalar.eq_equiv, hb, hw, not_lt] at this
      exact (or_zero p m).trans ((and_congr h1 this).trans Nat.forall_lt_succ_right.symm)
    · have : g.val = 0 ↔ (x[i.val]!.valMinAbs : F) = y[i.val]! := by rw [hg, ZMod.val_eq_zero, sub_eq_zero, hw]
      exact (or_zero q g).trans ((and_congr h2 this).trans Nat.forall_lt_succ_right.symm)
  · rintro it it' ⟨p, q⟩ nx ⟨h1, h2⟩
    simp only [check.Session.accept_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [vec_len_val, hu.length] at h1 h2
    refine ⟨_, rfl, (UScalar.eq_equiv ..).trans (h1.trans ?_), (UScalar.eq_equiv ..).trans (h2.trans ?_)⟩
    · exact ⟨fun h a ha => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; simpa [hi] using h i hi,
        fun h i hi => h _ (by rw [getElem!_pos x i hi]; exact List.getElem_mem _)⟩
    · exact ⟨fun h => List.ext_getElem (by simp [e]) fun i h1 h2 => by simpa [h2, e ▸ h2] using h i (e ▸ h2), fun h i hi => by simp [← h, hi]⟩

omit [Code.Laws] [Trees.Laws] [Store.Laws] in
theorem accept_of {s σ L l p t T} (h : SessionIs s σ) (hl : IsLoaded L l) (ht : TestedIs p t T) :
    check.Session.accept s L t ⦃ r => outcome id r = accept σ l T ⦄ := by
  have sz := h.fine.size
  unfold check.Session.accept accept
  simp only [secret_deref, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (B.passed a T.failed h hl (by rw [ha, ← ht.2.2.2]; simp)) fun r hr => ?_
  rw [← hr]
  rcases r with _ | e
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rfl
  simp only [branch_ok, bind_tc_ok, lift]
  refine spec_bind (Streams.Laws.len h.pairs) fun n hn => ?_
  change n.val = σ.size at hn
  have c := usize_cast_u64 n
  step as ⟨k, hk⟩
  step as ⟨b0, hb0⟩
  refine spec_bind (MoulinUnaided.Ring.mul_u64_spec b0 k) fun b hb => ?_
  have ek : k.val = σ.size - 1 := by omega
  have lim : (0 : ℤ) ≤ (σ.size - 1 : ℕ) * 2 ^ 114 ∧ ((σ.size - 1 : ℕ) * 2 ^ 114 : ℤ) < 2 ^ 190 := by
    have : ((σ.size - 1 : ℕ) : ℤ) ≤ 32 := by omega
    have two : (0 : ℤ) ≤ 2 ^ 114 := pow_nonneg zero_le_two _
    exact ⟨mul_nonneg (Nat.cast_nonneg _) two, (mul_le_mul_of_nonneg_right this two).trans_lt (by decide +kernel)⟩
  rw [hb0, ek, mul_comm, MoulinUnaided.Ring.wrap_eq (by rw [abs_of_nonneg lim.1]; exact lim.2.trans (by norm_num))] at hb
  refine spec_bind (verdict_loop _ _ ht.1 ht.2.1 (ht.2.2.1.1.trans ht.2.2.1.2.symm) hb lim) ?_
  rintro ⟨p, q⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [uncurry_apply_pair, check_eq, bind_tc_ok, decide_eq_true_eq, h1, h2]
  show _ ⦃ r => outcome id r = need _ _ >>= _ ⦄
  rw [need_then]
  split
  · simp only [branch_ok, bind_tc_ok, spec_ok, need]; split <;> rfl
  · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]; rfl
omit [Arith.Laws] [Streams.Laws] [Code.Laws] [Trees.Laws] [Store.Laws] B in
theorem ended_of (s : session.Session) (L g x vw) (h : s.stage.val = 255) : check.Session.check s L g x vw = .ok (.Err .State, s) := by
  have : ¬ s.stage = session.READY := fun e => by rw [e] at h; simp [session.READY] at h
  simp [check.Session.check, session.Session.ready, this, check_eq, branch_err, residual_err]
end Refine.GlazeLasting.Check
