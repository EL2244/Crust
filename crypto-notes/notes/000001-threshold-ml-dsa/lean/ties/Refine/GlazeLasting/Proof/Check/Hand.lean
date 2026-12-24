import Refine.GlazeLasting.Proof.Check.Gate
/-! # The message to one partner -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (F Runs)
open Trees (Fresh IsFresh)

/-- The openings of all lanes, before xi joins them. -/
abbrev Call.each (c : Call) (w : ZQ) (T V : List Cols) : List Cols :=
  (List.range c.lasting.length).map fun l => w • Code.dot c.lasting[l]! T 0 + Code.dot c.fresh[l]! V c.first
def covered (V : Fresh) (p : ℕ → ℕ) : ℕ → Fresh × List ZQ
  | 0 => (V, [])
  | e + 1 => let y := (covered V p e).1.putCover (p e) 0; (y.1, (covered V p e).2 ++ y.2)
theorem covered_length (V p e) : (covered V p e).1.values.length = V.values.length ∧ (covered V p e).1.tags = V.tags ∧ (covered V p e).2.length = 9 * e := by
  induction e with
  | zero => simp [covered]
  | succ e ih => simp [covered, ih, Nat.mul_succ]
theorem two_cols {a : Std.Array (Std.Array zq.Zq 31#usize) 2#usize} {t : ℕ → Cols} (h : ∀ i < 2, IsCols a.val[i]! (t i)) : AreCols a.val [t 0, t 1] :=
  rel_of_fun (n := 2) (by simp) h
theorem set_cols {a : Std.Array (Std.Array zq.Zq 31#usize) 2#usize} {t : ℕ → Cols} {e : Usize} (he : e.val < 2) (h : ∀ i < e.val, IsCols a.val[i]! (t i))
    {x} (hx : IsCols x (t e.val)) : ∀ i < e.val + 1, IsCols (a.set e x).val[i]! (t i) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
  · simpa [List.getElem?_set_ne (Nat.ne_of_gt c)] using h i c
  · simpa [he] using hx

theorem deref_z {v : alloc.vec.Vec zq.Zq} {u} (h : AreZ v.val u) : AreZ v.deref.val u := by rwa [deref_val]
theorem deref_cols {v : alloc.vec.Vec (Std.Array zq.Zq 31#usize)} {u} (h : AreCols v.val u) : AreCols v.deref.val u := by rwa [deref_val]
theorem partner_at {s σ} (h : SessionIs s σ) {v : alloc.vec.Vec Usize} (hv : nats v.val = σ.others) (k : Usize) (hk : k.val < σ.others.length)
    (lt : σ.others[k.val]! < σ.size) : ∃ o j, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v k = ok o ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) s.pairs.set o = ok j ∧ o.val = σ.others[k.val]! ∧
      j.val = σ.pairs.set[σ.others[k.val]!]! := by
  have es : nats s.pairs.set.val = σ.pairs.set := by rw [h.pairs.1]
  have kv : k.val < v.val.length := by rwa [← nats_length, hv]
  have eo := nats_at hv kv
  have ko : v.val[k.val].val < s.pairs.set.val.length := by rw [eo, ← nats_length, es]; exact lt
  exact ⟨_, _, vec_at v k kv, vec_at _ _ ko, eo, (nats_at es ko).trans (by rw [eo])⟩
theorem weight_at {s σ} (h : SessionIs s σ) (i : Usize) (hi : i.val < σ.size) :
    ∃ z, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice zq.Zq) s.weights i = ok z ∧ IsZ z σ.weights[i.val]! := by
  have : i.val < s.weights.val.length := by rwa [h.residues.1.length, h.fine.lasting.1]
  exact ⟨_, vec_at _ _ this, h.residues.1.get this⟩

variable [Ext] [Arith.Laws] [Streams.Laws] [Code.Laws] [Trees.Laws] [Store.Laws] [B : Session.Base]
theorem opening_spec {a M} (ha : IsCols a M) (f : Slice zq.Zq) {v xi} (hv : AreZ v xi) {C : Call} {i j} (hf : f.val = List.slice i j v)
    (hj : j = i + C.lasting.length) (lx : j ≤ xi.length) (x : Slice (Std.Array zq.Zq 31#usize)) {w T V} (hx : AreCols x.val (C.each w T V)) :
    check.combined a f x ⦃ r => IsCols r (C.opening (xi.drop i) w T V M) ⦄ := by
  have hf' : AreZ f.val ((xi.drop i).take C.lasting.length) := by rw [hf, List.slice, hj, Nat.add_sub_cancel_left]; exact (hv.drop _).take _
  refine spec_mono (combined_spec B.scaled ha f hf' x hx (by simp; omega)) fun r hr => hr.congr ?_
  rw [Call.opening, List.length_map, List.length_range]
  refine congrArg _ (sum_congr rfl fun l hl => ?_)
  have := mem_range.1 hl
  rw [range_at _ this]; simp [List.getElem?_take, this]

theorem both_spec {p c C} (hc : CallIs p c C) (fit : p.Fits) {z w} (hz : IsZ z w) {t T} (ht : IsTable t T) (hT : T.length = 683) {u V} (hu : IsTable u V)
    (hV : V.length = p.places) {β} {g : _ → Result β} {post} (next : ∀ r : alloc.vec.Vec _, AreCols r.val (C.each w T V) → g r ⦃ post ⦄) :
    (do let x ← check.Call.over_lasting c z t
        let y ← check.Call.with_fresh c x u
        g y) ⦃ post ⦄ := by
  have := fit.small
  refine spec_bind (over_lasting_spec B.scaled c hc.lasting.1 rfl (by rw [hc.lasting.2.1]; rcases fit.2.2.2.2 with c | c <;> omega) hc.lasting.2.2 hz ht hT) fun x hx => ?_
  refine spec_bind (with_fresh_spec B.scaled c hc.fresh.1 (by rw [hc.fresh.2.1, hc.lasting.2.1]) hu
    (fun W hW => by have := hc.fresh.2.2 W hW; rw [hc.numbers.2.2]; omega) (by omega) x hx) fun y hy => next y (by rwa [hc.numbers.2.2] at hy)

theorem covers_put {P : session.Plan} {c C} (hc : CallIs (planOf P) c C) (fit : (planOf P).Fits) (v : alloc.vec.Vec columns.Fresh) (k : Usize) (hk : k.val < v.val.length)
    {V} (hV : IsFresh v.val[k.val] V) (lV : V.values.length = (planOf P).places) (sent : alloc.vec.Vec zq.Zq) {y} (hy : AreZ sent.val y) (ly : y.length ≤ 5) :
    check.Session.hand_loop0 c ⟨0#usize, 2#usize⟩ P.opened P.groups P.lanes v k sent ⦃ r => let x := covered V ((planOf P).cover C.group) 2
      ∃ f, r.1.val = v.val.set k.val f ∧ IsFresh f x.1 ∧ AreZ r.2.val (y ++ x.2) ⦄ := by
  unfold check.Session.hand_loop0
  refine two_turns _ (fun e r => let x := covered V ((planOf P).cover C.group) e
    ∃ f, r.1.val = v.val.set k.val f ∧ IsFresh f x.1 ∧ AreZ r.2.val (y ++ x.2)) _ _ ⟨_, by simp, hV, by simpa [covered] using hy⟩ ?_ ?_
  · rintro e it it' ⟨u, s⟩ he n ⟨f, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hu : k.val < u.val.length := by rw [h1]; simpa using hk
    have eu : u.val[k.val] = f := by simp [h1]
    have l := covered_length V ((planOf P).cover C.group) e.val
    simp only [check.Session.hand_loop0.body, n, bind_tc_ok, uncurry_apply_pair, vec_mut u k hu, eu]
    refine spec_bind (B.cover P c.group e fit (by have := fit.2.2.2.1; have := hc.numbers; omega) he) fun i hi => ?_
    rw [hc.numbers.1] at hi
    refine spec_bind (Trees.Laws.putCover f _ i _ 0 s _ h2 (by rw [l.1, lV, hi]; exact cover_lt hc.numbers.2.1 he) isZ_zero h3 (by simp [l.2.2]; omega)) ?_
    rintro ⟨f1, s1⟩ ⟨g1, g2⟩
    rw [hi] at g1 g2
    exact (spec_ok _).2 ⟨_, rfl, f1, by simp [h1], g1, by simpa [covered] using g2⟩
  · rintro it it' ⟨u, s⟩ n h
    simp only [check.Session.hand_loop0.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem covers_open {P : session.Plan} {c C} (hc : CallIs (planOf P) c C) (fit : (planOf P).Fits) (sent xi : alloc.vec.Vec zq.Zq) {y x} (hy : AreZ sent.val y)
    (ly : y.length ≤ 23) (hx : AreZ xi.val x) (lx : x.length = 2 * P.lanes.val) {t u U V} (ht : IsTable t U) (hu : IsTable u V) (lU : U.length = (planOf P).places)
    (lV : V.length = (planOf P).places) (a b : alloc.vec.Vec _) {w S T} (ha : AreCols a.val (C.each w S U)) (hb : AreCols b.val (C.each w T V)) (sums) :
    check.Session.hand_loop1 c ⟨0#usize, 2#usize⟩ P.opened P.groups P.lanes sent xi t u a b sums ⦃ r =>
      let sum T V e := C.opening (x.drop (P.lanes.val * e)) w T V V[(planOf P).cover C.group e]!
      AreZ r.1.val (y ++ (List.ofFn (sum S U 0)).take 22 ++ (List.ofFn (sum S U 1)).take 22) ∧ AreCols r.2.val [sum T V 0, sum T V 1] ⦄ := by
  have small := fit.small.1
  have lc : C.lasting.length = P.lanes.val := hc.lasting.2.1
  have := hx.length
  change P.lanes.val ≤ 5 at small
  unfold check.Session.hand_loop1
  refine two_turns _ (fun e r => let sum T V e := C.opening (x.drop (P.lanes.val * e)) w T V V[(planOf P).cover C.group e]!
    AreZ r.1.val (y ++ (List.range e).flatMap fun i => (List.ofFn (sum S U i)).take 22) ∧ ∀ i < e, IsCols r.2.val[i]! (sum T V i)) _ _
    ⟨by simpa using hy, nofun⟩ ?_ ?_
  · rintro e it it' ⟨s, m⟩ he n ⟨h1, h2⟩
    dsimp only at h1 h2
    have ls : s.val.length ≤ 100 := by
      rw [h1.length, List.length_append, List.length_flatMap]
      have : e.val = 0 ∨ e.val = 1 := by omega
      rcases this with c | c <;> simp [c] <;> omega
    have lt := cover_lt hc.numbers.2.1 he
    have mul : P.lanes.val * (e.val + 1) ≤ P.lanes.val * 2 := Nat.mul_le_mul_left _ he
    simp only [check.Session.hand_loop1.body, n, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (B.cover P c.group e fit (by have := fit.2.2.2.1; have := hc.numbers; omega) he) fun i hi => ?_
    rw [hc.numbers.1] at hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have e3 : i3.val = i1.val + C.lasting.length := by rw [hi3, hi2, hi1, lc, Nat.mul_succ]
    step as ⟨f, hf, hf'⟩
    refine spec_bind (Code.Laws.row t U i ht (by omega)) fun r hr => ?_
    refine spec_bind (opening_spec hr f hx hf e3 (by rw [hi3, hi2]; omega) _ (deref_cols ha)) fun a1 ha1 => ?_
    step as ⟨i4, hi4⟩
    step as ⟨s1, hs1, hs1'⟩
    refine spec_bind (extend_spec' _ zclone s s1 (by scalar_tac)) fun s2 hs2 => ?_
    refine spec_bind (Code.Laws.row u V i hu (by omega)) fun r' hr' => ?_
    refine spec_bind (opening_spec hr' f hx hf e3 (by rw [hi3, hi2]; omega) _ (deref_cols hb)) fun a3 ha3 => ?_
    step as ⟨a4, ha4⟩
    rw [hi, hi1] at ha1 ha3
    refine ⟨_, rfl, ?_, ha4 ▸ set_cols he h2 ha3⟩
    rw [hs2, List.range_succ, List.flatMap_append, ← List.append_assoc, hs1, List.slice_zero_j, hi4, to_slice_val]
    exact h1.append (by simpa using AreZ.take ha1 22)
  · rintro it it' ⟨s, m⟩ n ⟨h1, h2⟩
    simp only [check.Session.hand_loop1.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [List.range_succ] using h1, two_cols h2⟩

theorem covers_erase {P : session.Plan} {c C} (hc : CallIs (planOf P) c C) (fit : (planOf P).Fits) (v : alloc.vec.Vec columns.Fresh) (k : Usize) (hk : k.val < v.val.length)
    {V} (hV : IsFresh v.val[k.val] V) (lV : V.values.length = (planOf P).places) (lT : V.tags.length = (planOf P).places) :
    check.Session.hand_loop2 c ⟨0#usize, 2#usize⟩ P.opened P.groups P.lanes v k ⦃ r =>
      ∃ f, r.val = v.val.set k.val f ∧ IsFresh f ⟨erased (planOf P) C.group V.values, erased (planOf P) C.group V.tags⟩ ⦄ := by
  unfold check.Session.hand_loop2
  refine two_turns _ (fun e r => let cut (U : List Cols) := (List.range e).foldl (fun U i => U.set ((planOf P).cover C.group i) 0) U
    ∃ f, r.val = v.val.set k.val f ∧ IsFresh f ⟨cut V.values, cut V.tags⟩) _ _ ⟨_, by simp, hV⟩ ?_ ?_
  · rintro e it it' u he n ⟨f, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hu : k.val < u.val.length := by rw [h1]; simpa using hk
    have eu : u.val[k.val] = f := by simp [h1]
    have lt := cover_lt hc.numbers.2.1 he
    have len (U : List Cols) : ((List.range e.val).foldl (fun U i => U.set ((planOf P).cover C.group i) 0) U).length = U.length := by
      have : e.val = 0 ∨ e.val = 1 := by omega
      rcases this with c | c <;> simp [c]
    have cov := B.cover P c.group e fit (by have := fit.2.2.2.1; have := hc.numbers; omega) he
    rw [hc.numbers.1] at cov
    simp only [check.Session.hand_loop2.body, n, bind_tc_ok, uncurry_apply_pair, vec_mut u k hu, eu]
    refine spec_bind cov fun i hi => spec_bind (Code.Laws.erase _ _ i h2 (by rw [len]; omega)) fun t ht => ?_
    have hu' : k.val < (u.set k { f with values := t }).val.length := by simpa using hu
    have eu' : (u.set k { f with values := t }).val[k.val] = { f with values := t } := by simp
    simp only [vec_mut _ k hu', eu', bind_tc_ok, uncurry_apply_pair]
    refine spec_bind cov fun j hj => spec_bind (Code.Laws.erase _ _ j h3 (by rw [len]; omega)) fun t1 ht1 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ⟨t, t1⟩, by simp [h1], ?_⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨hi ▸ ht, hj ▸ ht1⟩
  · rintro it it' u n h
    simp only [check.Session.hand_loop2.body, n, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem hand_spec (big : 2 ^ 61 ≤ Usize.max) {s σ L l c C} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ())
    (hc : CallIs σ.plan c C) (x : Slice (Std.Array zq.Zq 31#usize))
    (hx : AreCols x.val ((List.range σ.plan.lanes).map fun i => σ.weights[σ.pairs.place]! • Code.dot C.lasting[i]! l.rows 0)) (k : Usize)
    (hk : k.val < σ.fresh.length) (sent : alloc.vec.Vec zq.Zq) {y} (hy : AreZ sent.val y) (ly : y.length = σ.plan.lanes) (out : alloc.vec.Vec U8)
    (few : out.val.length < 2 ^ 30) : Runs (check.Session.hand s L c x k sent out) (hand σ l C y σ.others[k.val]! σ.fresh[k.val]) fun r z =>
      SessionIs r.1 { σ with fresh := σ.fresh.set k.val z.1 } ∧ bytes r.2.val = bytes out.val ++ z.2 ∧ z.2.length = size σ.plan.lanes := by
  have fine := h.fine
  obtain ⟨lo, lt, a, b, -, lp, -⟩ := partner_of h hl on ad (k := k.val) (by have := fine.fresh.1; omega)
  have small := fine.plan.small
  have el : s.plan.lanes.val = σ.plan.lanes := by rw [← h.plan]; rfl
  have ep : s.pairs.place.val = σ.pairs.place := by rw [h.pairs.1]
  have es : nats s.pairs.set.val = σ.pairs.set := by rw [h.pairs.1]
  have pl := h.pairs.2.2.2.2.1
  have lf := h.fresh.length_eq
  have hV := List.Forall₂.get h.fresh (i := k.val) (by omega) hk
  have lV := fine.fresh.2 _ (List.getElem_mem hk)
  simp only [List.get_eq_getElem] at hV
  have hc' : CallIs (planOf s.plan) c C := h.plan ▸ hc
  have fit : (planOf s.plan).Fits := h.plan ▸ fine.plan
  unfold check.Session.hand hand
  refine .step (spec_mono (B.others h) fun v hv => ?_)
  obtain ⟨o, j, i1, i2, eo, ej⟩ := partner_at h hv k (by have := fine.fresh.1; omega) lt
  obtain ⟨w, i3, hw⟩ := weight_at h s.pairs.place (ep ▸ pl)
  rw [ep] at hw
  simp only [i1, i2, i3, bind_tc_ok]
  refine .step (spec_mono (covers_put hc' fit s.fresh k (by omega) hV (h.plan ▸ lV.1) sent hy (by omega)) ?_)
  rintro ⟨v1, s1⟩ ⟨f, e1, hf, hs1⟩
  have lc := covered_length σ.fresh[k.val] (σ.plan.cover C.group) 2
  rw [h.plan] at hf hs1
  dsimp only at e1 hf hs1
  simp only [uncurry_apply_pair, ct.open_slice, bind_tc_ok]
  refine .step (spec_mono (Streams.Laws.own h.pairs) fun me hme => ?_)
  have sec := second_spec big c.context me j s1.deref (deref_z hs1) (by simp [lc.2.2]; omega) s.plan.lanes (by omega)
  rw [hme, ej, el, hc.cx] at sec
  simp only [covered, List.nil_append, ← List.append_assoc] at sec
  refine .bind sec fun xi X _ ⟨hxi, lxi⟩ => .some ?_
  have k1 : k.val < v1.val.length := by rw [e1]; simp; omega
  have ef : v1.val[k.val] = f := by simp [e1]
  have ac (a : Std.Array zq.Zq 31#usize) : (core.clone.CloneArray 31#usize zq.Zq.Insts.CoreCloneClone).clone a = ok a := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec zq.Zq.Insts.CoreCloneClone a fun x _ => zclone x)
    exact e
  simp only [vec_at v1 k k1, ef, to_vec_of _ ac, bind_tc_ok]
  refine spec_bind (with_fresh_spec B.scaled c hc.fresh.1 hc.fresh.2.1 hf.1
    (fun W hW => by have := hc.fresh.2.2 W hW; rw [hc.numbers.2.2, lc.1, lV.1]; omega) (by rw [lc.1]; omega) _ hx) fun vs hvs => ?_
  rw [hc.numbers.2.2, ← hc.lasting.2.1] at hvs
  refine spec_bind (toward_spec hl _ (ej ▸ a) (ej ▸ b)) ?_
  rintro ⟨p, q⟩ ⟨hp, -⟩
  rw [ej] at hp
  simp only [uncurry_apply_pair]
  refine both_spec hc fine.plan hw hp.tags lp hf.2 (by rw [lc.2.1, lV.2]) fun ts hts => ?_
  refine spec_bind (covers_open hc' fit s1 xi hs1 (by simp [lc.2.2]; omega) hxi (by omega) hf.1 hf.2 (h.plan ▸ lc.1.trans lV.1)
    (by rw [h.plan, lc.2.1, lV.2]) vs ts hvs hts _) ?_
  rintro ⟨s2, sums⟩ ⟨hs2, hsums⟩
  rw [h.plan, el] at hs2 hsums
  dsimp only at hs2 hsums
  have l2 : s2.val.length = σ.plan.lanes + 62 := by rw [hs2.length]; simp only [List.length_append, List.length_take, List.length_ofFn, lc.2.2, ly]; omega
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (size_of _ (by omega)) fun n _ => ?_
  refine spec_bind (Arith.Laws.pack s2.deref _ (deref_z hs2) (by simp [l2]; omega)) fun m1 hm1 => ?_
  have lm : m1.val.length = (132 * (σ.plan.lanes + 62) + 7) / 8 := by
    have := congrArg List.length hm1
    rw [bytes_length, List.length_append, packZ_length, ← hs2.length, l2] at this; simpa using this
  refine spec_bind (Streams.Laws.own h.pairs) fun me' hme' => ?_
  refine spec_bind (Trees.Laws.hash _ me' _ sums.to_slice _ (by simp) (by rw [to_slice_val]; exact hsums) (by simp)) fun d hd => ?_
  refine spec_bind (extend_spec m1 _ (by simp; omega)) fun m2 hm2 => ?_
  refine spec_bind (Streams.Laws.hand _ _ _ _ out h.pairs (eo ▸ lt) (by simp) (by simp [hm2]; omega) (by simp; omega)) fun o ho => ?_
  refine spec_bind (lanes_wipe _) fun _ _ => spec_bind (lanes_wipe _) fun _ _ => ?_
  refine spec_bind (covers_erase hc' fit v1 k k1 (ef ▸ hf) (h.plan ▸ lc.1.trans lV.1) (by rw [h.plan, lc.2.1, lV.2])) ?_
  rintro v3 ⟨f3, e3, hf3⟩
  rw [h.plan] at hf3
  refine (spec_ok _).2 ⟨{ h with fresh := ?_, fine := { fine with fresh := ⟨(congrArg (· + 1) List.length_set).trans fine.fresh.1, fun G hG => ?_⟩ } }, ?_, ?_⟩
  · rw [e3, e1, List.set_set]; exact rel_set h.fresh _ hf3
  · rcases List.mem_or_eq_of_mem_set hG with c | rfl
    · exact fine.fresh.2 G c
    · simpa [erased] using lV
  · have : check.STEP.val = 12 := by simp [check.STEP]
    simp only [Glaze.text, deref_val, hm2, bytes_append, hm1, to_slice_val, hd, hme', ej, eo, hc.cx, this, with_capacity_val, bytes_nil, List.nil_append] at ho
    simpa only [covered, List.nil_append, List.append_assoc] using ho
  · simp [Pairs.hand, Pairs.tag, Mldsa.read, size, ly]
end Refine.GlazeLasting.Check
