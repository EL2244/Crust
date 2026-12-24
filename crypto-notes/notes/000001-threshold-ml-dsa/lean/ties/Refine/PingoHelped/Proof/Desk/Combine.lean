import Refine.PingoHelped.Statement.Desk
import Refine.PingoHelped.Proof.Own
import Refine.Pingo.Proof.Steering.Combine
/-! # Combine -/
noncomputable section
namespace Refine.PingoHelped.Cb
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow Refine.Pingo Refine.Pingo.St
open Common (Bytes Fq q sampleInBall)
open _root_.Pingo
open _root_.JointTest (offsetVec)
open Refine.Mldsa (Poly Red rq used)
open Refine.Glaze (Runs)
open Refine.Glaze.Ans (get_set)
open Fips204 (real ml65)
open Refine.Pingo.An
variable {Γ : Family} {K : Signer Γ}

/-- The reading of one reply is that of pingo. -/
theorem add_reply_eq : @glaze_helped.coordinator.add_reply = @coordinator.add_reply := rfl

theorem replies_runs (hw : Words64) {g : glaze_helped.key.Group} (hg : IsGroup g K) (b : Usize)
    (x : Slice (alloc.vec.Vec U8)) (hx : x.val.length = Γ.row.T) (keys : Slice field.Fe) (n) (hk : Keys keys.val n 0) (z : Slice Poly) (hz : Five z.val 0) (s) :
    Runs (glaze_helped.coordinator.add_replies g b x keys z)
      ((List.finRange Γ.row.T).mapM (fun p => within (owned x.val)[p.val]! (reply n (K.Active b.val p))) s).run fun r y =>
      Res (fun _ v => Keys r.2.1.val n (fun m => (v.1.map (·.1[m]!)).sum) ∧ Five r.2.2.val (v.1.map (·.2)).sum) r.1 y := by
  unfold glaze_helped.coordinator.add_replies glaze_helped.coordinator.add_replies_loop
  refine map_loop _ _ _ (fun l _ (u : Slice field.Fe × Slice Poly) => Keys u.1.val n (fun m => (l.map (·.1[m]!)).sum) ∧ Five u.2.val (l.map (·.2)).sum)
    _ _ (by simpa using hx) _ _ ⟨hk, hz⟩ ?_ ?_
  · rintro p hp it it' ⟨k, w⟩ l s e - ⟨h1, h2⟩
    simp only [glaze_helped.coordinator.add_replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, rds x p (by omega), add_reply_eq]
    refine Glaze.Runs.step (spec_mono (group_slot_spec hg b ⟨p.val, hp⟩ p rfl) fun o ho => ?_)
    have ev : (owned x.val)[p.val]! = bytes (alloc.vec.Vec.deref x.val[p.val]!).val := by
      rw [getElem!_pos _ _ (by simp [owned]; omega), getElem!_pos x.val _ (by omega)]; simp [owned]
    rw [ev, ← bind_some (within _ _ s).run]
    refine Glaze.Runs.bind (reply_runs hw _ _ _ ho.1 k n _ h1 w _ h2 s) ?_
    rintro ⟨_ | e, k1, w1⟩ (e' | v) - h <;> try exact h.elim
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact Glaze.Runs.ok ⟨_, rfl, by simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using And.intro h.1 h.2.1⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok ⟨_, rfl, h⟩
  · rintro it it' ⟨k, w⟩ l s e - h
    simp only [glaze_helped.coordinator.add_replies_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩

theorem unlock_spec (hw : Words64) (big : Γ.row.f + 1 ≤ Γ.row.active) (seat : Slot Γ → Place Γ) (party : Place Γ → ℕ) (set act : alloc.vec.Vec Usize)
    (hs : nats set.val = List.ofFn party) (ha : nats act.val = List.ofFn fun a => (seat a).val) (vw : Digest) (keys : alloc.vec.Vec field.Fe) (g)
    (hk : Keys keys.val (Γ.row.f + 1) g) (z : alloc.vec.Vec Poly) (Z) (hz : Five z.val Z) :
    glaze_helped.coordinator.Coordinator.answered_loop0 ⟨0#usize, keys.len⟩ set vw keys z act ⦃ r =>
      Five r.val (Z - ∑ a : Slot Γ with Keeps a, vector (lockOf (bytes vw.val) (party (seat a)) (g a.val)) 0) ⦄ := by
  unfold glaze_helped.coordinator.Coordinator.answered_loop0
  refine index_loop _ (fun m (r : alloc.vec.Vec Poly) => Five r.val (Z - ∑ a : Slot Γ with a.val < m, vector (lockOf (bytes vw.val) (party (seat a)) (g a.val)) 0))
    _ _ _ _ (by simp) (by simpa using hz) ?_ ?_
  · intro m it it' r hm e h
    have hm : m.val < Γ.row.f + 1 := by simpa [hk.1] using hm
    have la : act.val.length = Γ.row.active := by simpa using congrArg List.length ha
    have ls : set.val.length = Γ.row.T := by simpa using congrArg List.length hs
    have v1 : (act.val[m.val]!).val = seat ⟨m.val, by omega⟩ := by
      rw [getElem!_pos act.val _ (by omega)]; exact (get_of_map ha).2 ⟨m.val, by omega⟩ _
    have lt := (seat ⟨m.val, by omega⟩).2
    have v2 : (set.val[(act.val[m.val]!).val]!).val = party (seat ⟨m.val, by omega⟩) := by
      have := congrArg (·[(seat ⟨m.val, by omega⟩).val]!) hs
      simp only [ofFn_bang] at this
      rw [v1, ← this, getElem!_pos set.val _ (by omega), getElem!_pos (nats set.val) _ (by simp; omega)]; simp [nats]
    simp only [glaze_helped.coordinator.Coordinator.answered_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rdv act m (by omega), rdv set _ (by omega : (act.val[m.val]!).val < _),
      rdv keys m (hk.1 ▸ hm), lift, alloc.vec.Vec.deref_mut]
    step with lock_spec (laws hw) vw _ _ (hk.2 _ hm).1 as ⟨s, hs'⟩
    step with shift_spec s false _ hs' h.1 h.2.1 as ⟨_, u, _, u1, u2, u3⟩
    refine ⟨_, rfl, u1, u2, ?_⟩
    rw [show Finset.univ.filter (fun a : Slot Γ => a.val < m.val + 1) = insert ⟨m.val, by omega⟩ (Finset.univ.filter fun a : Slot Γ => a.val < m.val) from
      Finset.ext fun a => by simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm, ← sub_sub, ← h.2.2, ← v2, ← (hk.2 _ hm).2]
    exact u3
  · intro it it' r e h
    simp only [glaze_helped.coordinator.Coordinator.answered_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [Finset.filter_congr (q := Keeps) fun a _ => by rw [show keys.len.val = Γ.row.f + 1 by simp [hk.1]]; exact Nat.lt_succ_iff] at h

theorem sum_spec (u z : alloc.vec.Vec Poly) (U Z) (hu : 5 ≤ u.val.length ∧ Mldsa.AllRed u.val 5 ∧ flat u.val = U) (hz : Five z.val Z) (c : Poly) (y : Fin 256 → ℤ) (hc : Red c)
    (ec : ∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = y k) (s : alloc.vec.Vec (Std.Array I64 256#usize)) (O : Common.Vec 5 ℤ) (hO : ∀ i, |O i| ≤ 1)
    (hs : s.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((s.val[l.val]!).val[i.val]!).val = O (finProdFinEquiv (l, i))) :
    glaze_helped.coordinator.Coordinator.answered_loop1 ⟨0#usize, 5#usize⟩ u z c s ⦃ r => r.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256),
      ((r.val[l.val]!).val[i.val]!).val = Common.modpm ((Common.modq O + Z - Common.scale y U : Common.Vec 5 Fq) (finProdFinEquiv (l, i))).val q ⦄ := by
  generalize hT : (Common.modq O + Z - Common.scale y U : Common.Vec 5 Fq) = T
  unfold glaze_helped.coordinator.Coordinator.answered_loop1
  refine index_loop _ (fun n (w : alloc.vec.Vec Poly × alloc.vec.Vec (Std.Array I64 256#usize)) => w.1.val.length = 5 ∧ (∀ l, n ≤ l → w.1.val[l]! = z.val[l]!) ∧
    w.2.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((w.2.val[l.val]!).val[i.val]!).val =
      if l.val < n then Common.modpm (T (finProdFinEquiv (l, i))).val q else O (finProdFinEquiv (l, i))) _ _ _ _ (by simp) ⟨hz.1, fun _ _ => rfl, hs.1, by simpa using hs.2⟩ ?_ ?_
  · rintro l it it' ⟨w, t⟩ hl e ⟨a1, a2, a3, a4⟩
    have hl : l.val < 5 := hl
    dsimp only at a1 a2 a3 a4
    simp only [glaze_helped.coordinator.Coordinator.answered_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, back, ea, eb⟩
    rw [← getElem!_pos, a2 _ le_rfl] at ea
    have := hu.1
    step as ⟨f, ef⟩
    rw [← getElem!_pos] at ef
    step with Mldsa.multiply_spec c f hc (ef ▸ hu.2.1.2 _ hl) as ⟨p, p1, p2⟩
    step with Mldsa.sub_assign_spec a p (ea ▸ hz.2.1.2 _ hl) p1 as ⟨a', r1, r2⟩
    have ew : (back a').val[l.val]! = a' := by rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_pos rfl]
    have val (i : Fin 256) : ((a'.val[i.val]!).val : Fq) = (Z - Common.scale y U : Common.Vec 5 Fq) (finProdFinEquiv (⟨l.val, hl⟩, i)) := by
      have := congrArg (·.get i) r2
      simp only [Mldsa.rq_get] at this
      rw [Pi.sub_apply, ← hz.2.2, flat_at, ← hu.2.2, ← product_at c f y ec _ ⟨l.val, hl⟩ ef i, ← p2, ← ea]
      refine this.trans ?_
      show (Vector.zipWith _ _ _)[i.val] = _
      rw [Vector.getElem_zipWith, Mldsa.rq_get, rq, rq, Vector.getElem_ofFn, Vector.getElem_ofFn]; rfl
    have inner : glaze_helped.coordinator.Coordinator.answered_loop1_loop0 ⟨0#usize, 256#usize⟩ (back a') t l ⦃ v => v.val.length = 5 ∧ ∀ (m : Fin 5) (i : Fin 256),
        ((v.val[m.val]!).val[i.val]!).val = if m.val < l.val + 1 then Common.modpm (T (finProdFinEquiv (m, i))).val q else O (finProdFinEquiv (m, i)) ⦄ := by
      unfold glaze_helped.coordinator.Coordinator.answered_loop1_loop0
      refine index_loop _ (fun n (v : alloc.vec.Vec (Std.Array I64 256#usize)) => v.val.length = 5 ∧ ∀ (m : Fin 5) (i : Fin 256), ((v.val[m.val]!).val[i.val]!).val =
        if m.val < l.val ∨ m.val = l.val ∧ i.val < n then Common.modpm (T (finProdFinEquiv (m, i))).val q else O (finProdFinEquiv (m, i))) _ _ _ _ (by simp)
        ⟨a3, by simpa using a4⟩ ?_ ?_
      · rintro i it it' v hi e ⟨b1, b2⟩
        have hi : i.val < 256 := hi
        have g := b2 ⟨l.val, hl⟩ ⟨i.val, hi⟩
        rw [if_neg (by simp)] at g
        have g2 := val ⟨i.val, hi⟩
        have g3 := r1 i.val hi
        have g4 := abs_le.1 (hO (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)))
        have g5 : T (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)) = (O (finProdFinEquiv (⟨l.val, hl⟩, ⟨i.val, hi⟩)) : ℤ) + ((a'.val[i.val]!).val : Fq) := by
          rw [← hT, g2, add_sub_assoc]; rfl
        obtain ⟨bk, x1, y1⟩ := poke_vec v l (by omega)
        simp only [glaze_helped.coordinator.Coordinator.answered_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rdv v l (by omega),
          rdv (back a') l (by simp [eb]; omega), ew, lift]
        rw [rd (N := 256#usize) _ i hi, bind_tc_ok, rd (N := 256#usize) _ i hi, bind_tc_ok]
        dsimp only at g
        generalize (v.val[l.val]!).val[i.val]! = s0 at g
        generalize a'.val[i.val]! = z0 at g3 g5
        have c0 := Glaze.Steer.hcast32 z0
        generalize UScalar.hcast .I64 z0 = z1 at c0
        have q0 : q = 8380417 := rfl
        step as ⟨s1, e1⟩
        step with Glaze.Steer.rem_euclid_spec s1 params.Q (by simp [params.Q]) as ⟨s2, e2⟩
        rw [show params.Q.val = 8380417 by simp [params.Q]] at e2
        have c2 : ((IScalar.hcast .U32 s2).val : ℤ) = s2.val := by rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
        generalize IScalar.hcast .U32 s2 = s3 at c2
        step with Mldsa.centre_spec s3 (by omega) as ⟨s4, e4⟩
        rw [x1, bind_tc_ok, uncurry_apply_pair, upd (N := 256#usize) _ i _ hi, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, by rw [y1, poked_length, b1], fun m k => ?_⟩
        rw [y1, poked_get (N := 256#usize) _ _ (by omega) hi]
        by_cases c : m.val = l.val ∧ k.val = i.val
        · obtain rfl : m = ⟨l.val, hl⟩ := Fin.ext c.1
          obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext c.2
          rw [if_pos c, if_pos (.inr ⟨rfl, Nat.lt_succ_self _⟩), show (IScalar.cast .I64 s4).val = s4.val by scalar_tac, e4, g5, ← g, ← Int.cast_natCast (R := Fq) z0.val, ← Int.cast_add, Glaze.Play.cast_val, c2, e2, e1, c0]
          rfl
        · rw [if_neg c, b2]; congr 1; exact propext (by omega)
      · rintro it it' v e ⟨b1, b2⟩
        simp only [glaze_helped.coordinator.Coordinator.answered_loop1_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, b1, fun m k => ?_⟩
        rw [b2]; congr 1; have : k.val < (256#usize).val := k.2; exact propext (by omega)
    refine spec_bind inner fun v hv => (spec_ok _).2 ⟨_, rfl, by simp [eb, a1], fun k hk => ?_, hv⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), if_neg (by omega)]; exact a2 k (by omega)
  · rintro it it' ⟨w, t⟩ e ⟨-, -, a3, a4⟩
    simp only [glaze_helped.coordinator.Coordinator.answered_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a3, fun l i => (a4 l i).trans (if_pos l.2)⟩

theorem finish65 (hw : Words64) {g : glaze_helped.key.Group} {A u} (hv : Verifies g A u) (pick : glaze.steer.Pick) (h2 : pick.w1.length = 6) (w : alloc.vec.Vec (Std.Array I64 256#usize))
    (T : Common.Vec 5 Fq) (h : w.val.length = 5 ∧ ∀ (l : Fin 5) (i : Fin 256), ((w.val[l.val]!).val[i.val]!).val = Common.modpm (T (finProdFinEquiv (l, i))).val q) :
    glaze.fips.Public.finish g.public pick.c_tilde.to_slice w.deref pick.w1.deref ⦃ r => r.map Glaze.text = Mldsa.assembleOn ml65 A
      (.ofFn (sampleInBall (shake ((bytes pick.c_tilde.val).take 48)))) (bytes g.public.pk.val) ((bytes pick.c_tilde.val).take 48) (polys T) (Mldsa.vi pick.w1.val 6) ⦄ := by
  refine spec_mono (Glaze.Comb.finish_spec hw g.public .MlDsa65 (hv.format.trans (by simp [params.FORMAT])) A _ _ _ _ (polys T) hv.matrix hv.t1.1 hv.t1.2
    (by simp) (by rw [deref_val]; exact h.1.ge) (fun l hl => ?_) (by rw [deref_val]; exact h2.ge)) fun r hr => ?_
  · rw [deref_val]
    exact Vector.ext fun i hi => by simp only [Glaze.ip, Mldsa.centre1, polys, Vector.getElem_ofFn, Vector.getElem_map]; exact h.2 ⟨l, hl⟩ ⟨i, hi⟩
  · rw [to_slice_val, deref_val] at hr
    rw [← ballLoop_eq]
    exact hr.trans (Mldsa.assembleOn_centre1 (P := ml65) A rfl _ _ _ _)
theorem owns_eq {co D} (hd : IsDesk co K D) {c y} (hc : IsSummed K c y) :
    glaze_helped.coordinator.Coordinator.owns co c = ok (if K.Owns D y then .Ok () else .Err .Refused) := by
  have p : c.pid = co.pid ↔ y.pid = D.pid := by
    rw [← hc.1, ← hd.names.1, bytes_inj]; exact ⟨fun e => e ▸ rfl, Std.Array.ext _ _⟩
  have l : c.b < co.layout.blocks ↔ y.b < K.blocks := by rw [← hc.2.1, ← hd.layout.1]; exact UScalar.lt_equiv _ _
  simp only [glaze_helped.coordinator.Coordinator.owns, array_eq, bind_tc_ok, decide_eq_true_eq, p, l, Signer.Owns]
  by_cases a : y.pid = D.pid <;> by_cases b : y.b < K.blocks <;> simp [a, b]

set_option maxHeartbeats 800000 in
theorem _root_.Refine.PingoHelped.combines : Combines := by
  intro hw Γ co K D s y A u x pk hd hs hv
  have hg := hd.group.1
  have ow := owns_eq hd hs.1
  refine ⟨fun e => ?_, ?_⟩
  · by_cases c : K.Owns D y.block
    · have e : s.call = none := by
        have := hs.2.2.2.2.2.1
        rw [e.resolve_left (not_not.2 c)] at this
        exact Option.map_eq_none_iff.1 this
      simp only [glaze_helped.coordinator.Coordinator.answered, ow, if_pos c, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, e]
    · simp only [glaze_helped.coordinator.Coordinator.answered, ow, if_neg c, branch_err, bind_tc_ok, residual_err]
  intro pick call own e ct c off
  obtain ⟨h1, h2, p1, p2, hc, hfull⟩ := (hs.2.2.2.2.2.2.2 _ e).1
  obtain ⟨o, eo, h3⟩ : ∃ o : ZMod 512 × Fin 8, off = offsetVec o ∧ (pick.offset.1.val, pick.offset.2.val) = (o.1.val, o.2.val) :=
    ⟨_, rfl, Prod.ext (ZMod.val_natCast_of_lt p1).symm (Nat.mod_eq_of_lt p2).symm⟩
  rw [eo]
  replace h1 : pick.first = none := h1
  replace h2 : pick.w1.length = 6 := h2
  obtain ⟨⟨pick', call'⟩, ec, e'⟩ := Option.map_eq_some_iff.1 (hs.2.2.2.2.2.1.trans e)
  obtain rfl : pick' = pick := congrArg Prod.fst e'
  have hf := hg.row.1.1.f
  have ht : co.group.val.d.row.t.val = Γ.row.T := hg.row.1.1.T
  have bd := hg.facts
  have big := usize_big
  have lo : (owned x.val).length = x.val.length := by simp [owned]
  rw [← hs.1.2.1, ← hs.2.2.2.2.2.2.1]
  simp only [glaze_helped.coordinator.Coordinator.answered, ow, if_pos own, branch_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ec,
    uncurry_apply_pair, Signer.unlocked, run_bind, run_need, Option.bind_eq_bind, Option.bind_some, lift, alloc.vec.Vec.deref_mut]
  split <;> rename_i d
  · rw [if_neg fun z => by simp [UScalar.eq_equiv, ht, ← z, lo] at d]
    exact Glaze.Runs.ok rfl
  have hx : x.val.length = Γ.row.T := by simpa [UScalar.eq_equiv, ht] using d
  rw [if_pos (lo.trans hx)]
  refine Glaze.Runs.step (spec_mono (Usize.add_spec (x := co.group.val.d.row.f) (y := 1#usize) (by simp; omega)) fun n hn => ?_)
  have hn : n.val = Γ.row.f + 1 := by rw [hn, hf]; rfl
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ n (fe_clone _)) fun k ⟨k1, k2⟩ => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Steer.rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 5#usize) fun z ⟨z1, z2⟩ => ?_)
  refine Glaze.Runs.bind (replies_runs hw hg s.block.b x hx _ (Γ.row.f + 1) ⟨k2.trans hn, fun m hm => ?_⟩ _
    (five_of (z := z.val) z1 fun m => ⟨fun i hi => by rw [z2 m m.2 i hi]; decide, fun i => by rw [z2 m m.2 i i.2]; simp⟩) []) ?_
  · show Is k.val[m]! 0
    rw [k1, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; exact zero_is
  rintro ⟨_ | e, k', z'⟩ (e' | v) - h <;> try exact h.elim
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Glaze.Runs.ok h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_pure, glaze_helped.coordinator.Coordinator.actives,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  show _ ⦃ _ ⦄
  step with group_actives_spec hg as ⟨act, ha⟩
  step with unlock_spec hw bd.1 (K.seat s.block.b.val) K.party co.order act hd.group.2.1 ha s.view ⟨k'⟩ _ h.1 ⟨z'⟩ _ h.2 as ⟨z2, hz⟩
  step with challenge_spec pick'.c_tilde.to_slice (by simp) as ⟨ch, _, c1, c2, _⟩
  rw [to_slice_val] at c2
  obtain ⟨o1, o2⟩ := Prod.mk.inj h3
  step with Glaze.Comb.offset_spec params.FORMAT pick' (o1 ▸ ZMod.val_lt _) (by have := o.2.2; omega) as ⟨su, s1, s2⟩
  have fm : params.FORMAT = .MlDsa65 := by simp [params.FORMAT]
  rw [fm] at s1 s2
  step with sum_spec co.group.val.fraction z2 u _ hv.fraction hz ch c c1 c2 su (offsetVec o) (offset_small o) ⟨s1, fun l i => by
    rw [s2 l l.2 i i.2]
    simp only [Glaze.Pick.shift, Glaze.pickOf, h1, Option.map_none, Glaze.offset, o1, o2, offsetVec, Fips204.Ntt.divNat_pair, Fips204.Ntt.modNat_pair, Fin.ext_iff]
    have := i.2; have := ZMod.val_lt o.1
    split_ifs <;> first | rfl | (simp at * <;> omega)⟩ as ⟨w, w1, w2⟩
  refine spec_bind (finish65 hw hv pick' h2 w _ ⟨w1, w2⟩) fun r hr => (spec_ok _).2 ?_
  exact ⟨hr, fun σ hσ hA => (accepts (by simpa [pk] using hv.pk) (by rw [← hr, show r = some σ from hσ]; rfl) hA hc).2 hfull⟩

end Refine.PingoHelped.Cb
