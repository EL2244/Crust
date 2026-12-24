import Refine.Serac.Proof.Release.WiresTop
import Refine.Serac.Proof.Release.WiresSlot
/-! # The four wires -/
noncomputable section
namespace Refine.Serac.Proof.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes Cores)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]
open NunatakCores.Proof.Sign (shl_rule)
open Refine.NunatakCores.Proof (small_spec' slotE_spec')

theorem weights_spec (W : Words64) (sh : key.Share) (S : U32) (h : Row sh.group.profile) (hS : Signs sh.group.profile sh.me.val S.val) :
    release.weights sh.group.profile.cores S sh.me ⦃ r => elsK r.val = (List.range (slots sh.group.profile)).map (atSlot sh S.val) ⦄ := by
  have big := @usize_big
  have hc := h.cores
  have hn := hc.n_le; have hs := hc.slots_le; have hf := hc.f_le; have hd := hc.degree.2
  have me : sh.me.val < sh.group.profile.cores.n.val := by
    by_contra c
    have := hS.2
    rw [Nat.testBit_lt_two_pow (hS.1.2.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))] at this
    cases this
  unfold release.weights release.weights_loop
  refine spec_bind (small_spec' hc) fun e he => ?_
  refine index_loop _ (fun k (v : alloc.vec.Vec seed_engine.k.K) => elsK v.val = (List.range k).map (atSlot sh S.val)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e' hv
    have lv : v.val.length = i.val := by simpa [elsK] using congrArg List.length hv
    simp only [release.weights_loop.body, e', bind_tc_ok]
    refine spec_bind (slotE_spec' i hc hi) fun a ha => ?_
    refine spec_bind (lagrange_atE_spec sh.group.profile.cores.n.val e S sh.me a he ha (by omega) hS.1.2 me (by omega)) fun b hb => ?_
    refine spec_bind (embedK_spec e b he hb) fun x hx => ?_
    step as ⟨v', ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, List.range_succ, List.map_append, ← hv]
    simp [elsK, hx, atSlot]
  · intro it it' v e' hv
    simp only [release.weights_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

theorem group_spec (rest low : Slice U32) (g : Usize) (hg : g.val < 140) (hr : rest.val.length = 1536) (hr' : Red rest.val)
    (hl : low.val.length = 1536) (hl' : Red low.val) : release.group rest low g ⦃ r => IsF r
      (fOf ((((List.zipWith (fun (x : Fq) (y : ℕ) => x - y) (resQ rest.val) (nats low.val)).drop (11 * g.val)).take 11).map ZMod.val)) ⦄ := by
  have big := @usize_big
  have cv := core_val
  unfold release.group
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  refine spec_bind (Pₘ := fun n : Usize => n.val = min 11 (1536 - 11 * g.val)) ?_ fun n hn => ?_
  · split
    · have : j.val < profile.CORE.val := by scalar_tac
      exact (spec_ok _).2 (by show 11 = _; omega)
    · have : ¬ j.val < profile.CORE.val := by scalar_tac
      step as ⟨k, ek⟩
      step as ⟨n, en⟩
      omega
  unfold release.group_loop
  refine spec_bind (fill_loop _ (fun k x => IsQ x (res rest.val[11 * g.val + k]! - res low.val[11 * g.val + k]!)) _ _ _ (by simp)
    (by show _ ≤ 11; omega) ?_ ?_) fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
  · intro k it it' x _ hk e _ _
    simp only [release.group_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    refine spec_bind (Residue.slice_at_spec rest b (by omega)) fun u eu => ?_
    step as ⟨a', ea'⟩
    step as ⟨b', eb'⟩
    refine spec_bind (Residue.slice_at_spec low b' (by omega)) fun v ev => ?_
    refine spec_bind (subQ_spec u v (Residue.isQ_self (eu ▸ Residue.red_get hr' _)) (Residue.isQ_self (ev ▸ Residue.red_get hl' _))) fun y hy => ?_
    step as ⟨z, ez⟩
    exact ⟨y, by rwa [eu, ev, eb, eb', ea, ea'] at hy, by rw [ez]⟩
  · intro it it' x e
    simp [release.group_loop.body, e]
  have zero : ∀ k, n.val ≤ k → (r.val[k]!).val = 0 := fun k hk => by
    rw [r2 k (.inr hk), Array.repeat_val]; exact Residue.replicate_zero rfl _ _
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    rw [← getElem!_pos r.val k hk]
    by_cases c : k < n.val
    · exact (r1 k (by simp) c).1
    · rw [zero k (by omega)]; decide
  · rw [Residue.elF_eq, Residue.fOf_eq]
    have len : ((((List.zipWith (fun (x : Fq) (y : ℕ) => x - y) (resQ rest.val) (nats low.val)).drop (11 * g.val)).take 11).map ZMod.val).length = n.val := by
      simp [resQ, hr, hl, hn]
    rw [len]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => by rw [zero k (by simpa using hk)]; simp).symm.trans
      (Finset.sum_congr rfl fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    obtain ⟨a, b⟩ := r1 k (by simp) hk
    rw [getElem!_pos (List.map ZMod.val _) k (len ▸ hk)]
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_zipWith, resQ, nats]
    rw [getElem!_pos rest.val _ (by omega), getElem!_pos low.val _ (by omega)] at b
    congr 2
    exact ((congrArg ZMod.val b.symm).trans (ZMod.val_cast_of_lt a)).symm

theorem weighed_spec (W : Words64) (sh : key.Share) {L S} (vw : Array U8 64#usize) (v : view.View) (a : attempts.Attempt) (rest : Slice U32)
    {top low} (h : Row sh.group.profile) (hL : IsLimits L sh.group.profile) (hv : FitView sh.group.profile S v)
    (ha : FitAttempt sh.group.profile a) (hr : rest.val.length = 1536) (hr' : Red rest.val)
    (e : weighed sh (bytes vw.val) (shown v) a (resQ rest.val) = some (top, low)) :
    release.weighed sh.group.profile.cores L vw v a rest ⦃ r x => elsK r.val = top ∧ top.length = slots sh.group.profile ∧ IsF x low ⦄ := by
  have big := @usize_big
  have cv := core_val
  have hc := h.cores
  have hs := hc.slots_le; have hf := hc.f_le
  obtain ⟨⟨y, j⟩, e, ey⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨top', i1, e1, e⟩ := bind_some e
  obtain ⟨low', i2, e2, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ey
  unfold release.weighed
  refine spec_bind (small_spec' hc) fun sm hsm => spec_bind (powers_spec sm hsm) fun z hz => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (oracle_spec _ _ (by constructor <;> decide +kernel)) fun s hs => ?_
  rw [show joined (Array.make 1#usize [vw.to_slice]).to_slice = bytes vw.val by simp [joined, Rust.parts]] at hs
  generalize oracle "serac/weights" (bytes vw.val) = t at *
  have em : sm.m.val = deg sh.group.profile.cores := hsm.2.1
  refine spec_bind (differences_spec sm.m v a (em ▸ hc.degree.1) hv.top (em ▸ ha.w)) fun all ⟨la, hall⟩ => ?_
  rw [em] at la hall
  unfold release.weighed_loop0
  refine spec_bind (index_loop _ (fun k (w : alloc.vec.Vec seed_engine.k.K × mldsa.keccak.Stream) => w.1.val.length = k ∧ ∃ i more, Gives w.2 t i ∧
      ((List.range (slots sh.group.profile)).drop k).mapM (fun i => (topGroups sh (shown v) a i).foldlM (fun sum x => (sum + x * ·) <$> nextK t) 0) i
        = some (more, i1) ∧ top' = elsK w.1.val ++ more)
    (fun w => elsK w.1.val = top' ∧ top'.length = slots sh.group.profile ∧ Gives w.2 t i1) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · dsimp only
    refine ⟨by simp [alloc.vec.Vec.with_capacity], 0, top', And.intro hs (And.intro e1 ?_)⟩
    simp [alloc.vec.Vec.with_capacity, elsK]
  · rintro k it it' ⟨w, s⟩ hk e' ⟨h1, i, more, h2, h3, h4⟩
    have hk : k.val < slots sh.group.profile := hk
    rw [List.drop_eq_getElem_cons (by simpa), List.getElem_range, List.mapM_cons] at h3
    obtain ⟨y, i', f1, f⟩ := bind_some h3
    obtain ⟨more', i'', f2, f⟩ := bind_some f
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj f)
    have hl := hL.slots
    simp only [release.weighed_loop0.body, e', bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (NunatakCores.Proof.Sign.vec_at L.slots k (by omega)) fun ⟨rs, mask⟩ er => ?_
    have := (hL.slot k.val (by omega)).1
    rw [← er] at this
    refine spec_bind (on_top_spec W hc z rs _ s hz hk this (by rw [deref_val, la]) (by rw [deref_val]; exact hall) h2 f1) fun ⟨x, s'⟩ ⟨g1, g2⟩ => ?_
    dsimp only at h1 h4 g1 g2 ⊢
    step as ⟨w', ew⟩
    exact ⟨_, rfl, by simp [ew, h1], _, _, g2, f2, by simp [h4, ew, elsK, g1]⟩
  · rintro it it' ⟨w, s⟩ e' ⟨h1, i, more, h2, h3, h4⟩
    rw [List.drop_eq_nil_of_le (by simp)] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h3)
    simp only [release.weighed_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simp [h4], by simpa [h4, elsK] using h1, h2⟩
  rintro ⟨w, s⟩ ⟨h1, h2, h3⟩
  step as ⟨n, en⟩
  have en : n.val = 140 := by rw [en, cv]
  have lg : (lowGroups (shown v) (resQ rest.val)).length = 140 := by simp [lowGroups]
  unfold release.weighed_loop1
  refine spec_bind (index_loop _ (fun k (w : seed_engine.fq.F × mldsa.keccak.Stream) => Red w.1.val ∧ ∃ i, Gives w.2 t i ∧
      ((lowGroups (shown v) (resQ rest.val)).drop k).foldlM (fun sum x => (sum + x * ·) <$> nextF t) (elF w.1) i = some (low', i2))
    (fun x => IsF x low') _ _ _ (by simp) ⟨isF_zero.1, i1, And.intro h3 (by dsimp only; rw [isF_zero.2]; exact e2)⟩ ?_ ?_) fun x hx => (spec_ok _).2 ⟨h1, h2, hx⟩
  · rintro k it it' ⟨x, s⟩ hk e' ⟨g1, i, g2, g3⟩
    rw [List.drop_eq_getElem_cons (by omega), List.foldlM_cons] at g3
    obtain ⟨b, i', f1, f2⟩ := bind_some g3
    obtain ⟨π, f0, rfl⟩ := map_some f1
    obtain ⟨⟨l, i''⟩, f, f'⟩ := Option.map_eq_some_iff.1 f0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj f'
    simp only [release.weighed_loop1.body, e', bind_tc_ok]
    refine spec_bind (group_spec rest _ k (by omega) hr hr' (by rw [deref_val, hv.low.1]) (by rw [deref_val]; exact hv.low.2)) fun u hu => ?_
    refine spec_bind (drawF_spec s g2 f) fun ⟨p, s'⟩ ⟨q1, q2⟩ => ?_
    have rp : Red p.val := fun w hw => (manyBelowQ_facts f).2.1 _ (q1 ▸ List.mem_map_of_mem hw)
    refine spec_bind (timesF_spec u p hu.1 rp) fun y hy => spec_bind (plusF_spec x y g1 hy.1) fun x' hx => (spec_ok _).2 ⟨_, rfl, hx.1, _, q2, ?_⟩
    dsimp only at f2 q1 ⊢
    rw [hx.2, hy.2, hu.2, show elF p = fOf l by rw [elF, q1], ← f2, deref_val]
    simp only [lowGroups, List.getElem_map, List.getElem_range, shown]
  · rintro it it' ⟨x, s⟩ e' ⟨g1, i, g2, g3⟩
    rw [List.drop_eq_nil_of_le (by omega)] at g3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj g3)
    simp only [release.weighed_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, rfl⟩

/-- The wires with their weights. -/
theorem wires_spec (W : Words64) (sh : key.Share) {L S} (vw : Array U8 64#usize) (v : view.View) (a : attempts.Attempt) (rest : Slice U32)
    (point : U64) (κ : items.Kit) (ws : Slice seed_engine.k.K) {top low} {w : ℕ → K} (h : Row sh.group.profile)
    (hL : IsLimits L sh.group.profile) (hv : FitView sh.group.profile S v) (ha : FitAttempt sh.group.profile a) (hr : rest.val.length = 1536)
    (hr' : Red rest.val) (hp : point.val < wideP) (hκ : FitKit sh.group.profile κ)
    (hw : elsK ws.val = (List.range (slots sh.group.profile)).map w)
    (e : weighed sh (bytes vw.val) (shown v) a (resQ rest.val) = some (top, low)) :
    release.wires sh.group.profile.cores L vw v a (rest, point, κ) ws ⦃ x =>
      elsK x.top.val = (List.range (slots sh.group.profile)).map (fun b => top[b]! * w b) ∧ IsF x.low low ∧
      IsP x.gap (resP point - (shown v).d) ∧ elK x.test = failing (deg sh.group.profile.cores) κ (shown v).d * w κ.slot.val ⦄ := by
  have hc := h.cores
  have lw : ws.val.length = slots sh.group.profile := by simpa [elsK] using congrArg List.length hw
  have at' : ∀ i : Usize, i.val < slots sh.group.profile → Slice.index_usize ws i ⦃ x => elK x = w i.val ⦄ := fun i hi =>
    spec_mono (Slice.index_usize_spec ws i (show i.val < ws.val.length by omega)) fun x ex => by
      simpa [elsK, ex, hi, show i.val < ws.val.length by omega] using congrArg (·[i.val]?) hw
  unfold release.wires rule.LOW_WIRE rule.MASK_WIRE rule.TEST_WIRE
  refine spec_bind (weighed_spec W sh vw v a rest h hL hv ha hr hr' e) fun ⟨t, lo⟩ ⟨h1, h2, h3⟩ => ?_
  refine spec_bind (small_spec' hc) fun sm hsm => spec_bind (powers_spec sm hsm) fun z hz => ?_
  refine spec_bind (failing_spec W κ v.d hκ.products) fun b hb => spec_bind (embed_spec z b hc.degree.1 hz hb) fun test ht => ?_
  refine spec_bind (subP_spec point v.d hp hv.d) fun gap hg => ?_
  have lt : t.val.length = sh.group.profile.cores.slots.val := by
    show _ = slots _
    rw [← h2, ← h1, elsK, List.length_map]
  unfold release.wires_loop
  refine spec_bind (NunatakCores.Proof.Coord.Sums.map_loop (·.val) _ (fun k x => elK x = top[k]! * w k) _ t lt ?_ ?_) fun u ⟨u1, u2⟩ => ?_
  · intro k it it' x hk e' l0 hx
    simp only [release.wires_loop.body, e', bind_tc_ok, rule.TOP_WIRE]
    refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
    simp only [Sign.holds_eq, bind_tc_ok, if_true, bind_assoc]
    refine spec_bind (NunatakCores.Proof.Sign.vec_at x k (by omega)) fun y ey => spec_bind (at' k hk) fun c ec => spec_bind (timesK_spec y c) fun d ed => ?_
    step as ⟨_, back, _, eb⟩
    refine ⟨_, d, rfl, by rw [eb]; simp, ?_⟩
    rw [ed, ec, ey, ← getElem!_pos x.val k.val (by omega), hx, ← h1, getElem!_pos t.val _ (by omega)]
    simp [elsK, show k.val < t.val.length by omega]
  · intro it it' x e'
    simp [release.wires_loop.body, e']
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [Sign.holds_eq, bind_tc_ok, if_true]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => spec_bind (at' κ.slot hκ.slot) fun c ec => spec_bind (timesK_spec test c) fun d ed => ?_
  refine (spec_ok _).2 ⟨List.ext_getElem (by simpa [elsK] using u1) fun i i1 i2 => ?_, h3, hg, by rw [← ec, ed, ht]; rfl⟩
  have hi : i < u.val.length := by simpa [elsK] using i1
  have := u2 i (u1 ▸ hi)
  rw [getElem!_pos u.val i hi] at this
  simpa [elsK] using this

end Refine.Serac.Proof.Release
