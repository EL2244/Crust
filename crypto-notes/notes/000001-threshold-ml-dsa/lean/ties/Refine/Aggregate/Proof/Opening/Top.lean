import Refine.Aggregate.Proof.Layers.At
import Refine.Aggregate.Proof.Opening.Batch
import Refine.Aggregate.Proof.Opening.Level
import Refine.Aggregate.Proof.Table.Own
open Aggregate.Iop.Compile Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Layers aggregate_verify.outer.params aggregate_verify.outer.steps

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows Refine.Aggregate.Math.Steps
open Aggregate.Iop.Fields (K E2 E4)

theorem top_levels {cols : ℕ} {kd : Kind} {all : List Level}
    (h : ∀ i, ∀ l ∈ all[i]?, ∀ lv ∈ kd.levels[i]?, LevelOk cols kd i l lv) (hl : all.length = kd.levels.length) :
    ∀ (n i : ℕ), i + n = kd.levels.length →
      levelsRange cols i (lastVars kd.mu (kd.levels.take i)) (kd.levels.drop i) = true →
      LevelsFit cols i (lastVars kd.mu (kd.levels.take i)) (all.drop i) (kd.levels.drop i)
  | 0, i, e, _ => by
    rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    trivial
  | n + 1, i, e, hr => by
    have h1 : i < all.length := by omega
    have h2 : i < kd.levels.length := by omega
    have hv : lastVars kd.mu (kd.levels.take (i + 1)) = lastVars kd.mu (kd.levels.take i) - kd.levels[i].k := by
      rw [List.take_add_one, List.getElem?_eq_getElem h2, lastVars, lastVars, List.foldl_append]
      rfl
    rw [List.drop_eq_getElem_cons h2, levelsRange, Bool.and_eq_true, decide_eq_true_eq, ← hv] at hr
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h i _ (List.getElem?_eq_getElem h1) _ (List.getElem?_eq_getElem h2)
    rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2, LevelsFit, ← hv]
    refine ⟨⟨a1, a2.trans hv, ?_, ?_, a5, a6, hr.1⟩, top_levels h hl n (i + 1) (by omega) hr.2⟩
    · rw [a3, depthAt, hv, List.getElem?_eq_getElem h2]
      rfl
    · rw [a4, wordsAt, List.getElem?_eq_getElem h2]
      rfl

theorem top_k {cols : ℕ} : ∀ {lvs : List Lv} {i before : ℕ}, levelsRange cols i before lvs = true →
    (∀ lv ∈ lvs, 1 ≤ lv.k) ∧ lastVars before lvs ≤ before
  | [], _, _, _ => ⟨by simp, le_rfl⟩
  | lv :: lvs, i, before, h => by
    rw [levelsRange, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := top_k h.2
    refine ⟨fun l hl => ?_, h2.trans (Nat.sub_le _ _)⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h.1.1
    · exact h1 l hl

noncomputable def tail (S : Sys K E2 E4) (kd : Kind) (cols : ℕ)
    (x : Dig × (Fin 5 → E2 × E2) × (Fin 5 → E2 × E2)) : Act Unit := do
  let o ← Ref.step3 S.ly
  let c ← Ref.steps456 S o.1 o.2
  let y ← rounds cols kd.mu kd.levels x.1 ⟨c.1, [], [], [], [], x.2.1, x.2.2, x.2.1, 0⟩
  need (Passes (c.2 (Aggregate.Reader.pt y.2.ro)) (lastVars kd.mu kd.levels) y.1 y.2)
  Ref.finish (nonceBits S.ly kd)

theorem top_outerCheck (b : Cls) (S : Sys K E2 E4) (kd : Kind) (cols : ℕ) (id st proof : List Word)
    (g : Cell Srt → Val) (hS : S.Ok) (hmu : S.ly.mu = kd.mu) (hgm : S.gm = kd.gm)
    (hk : ∀ lv ∈ kd.levels, 1 ≤ lv.k) : ((Aggregate.Reader.outerCheck b S kd cols id st proof).on g).isSome =
      (((opening b (nonceBits S.ly kd) id st proof).bind (head.on g)).bind fun y => (tail S kd cols y.1).on g y.2).isSome := by
  have e : afterStatement S kd cols = head >>= tail S kd cols := by
    rw [afterStatement_eq S kd cols hS hmu hgm, Ref.afterStatement, head]
    simp only [bind_assoc, pure_bind, tail, rounds_eq _ _ _ _ _ _ hk]
    rfl
  unfold Aggregate.Reader.outerCheck opening
  dsimp only
  split
  · rw [Calls.on_bind, e]
    show (Option.map _ (Act.on _ g _)).isSome = _
    rw [Option.isSome_map, Act.on_bind]
    rfl
  · rfl

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val}

theorem top_general (I : Implements X g) (k : Params) (stack : layout.Stack) (c : Claimed) (proof : Slice U64)
    (o : table.own.Own) {S : Sys K E2 E4} {kd : Kind} {cols : ℕ} (hS : S.Ok) (hpin : Pinned S) (hp0 : S.p₀ = p0L)
    (hp1 : S.p₁ = p1L) (hst : lk c.stmt.val = S.stmt) (hty0 : S.ty = 0) (hty : c.ty.val = 0)
    (hix : k.ix.val = 0) (hly : absLayout k.lay = S.ly) (hlay : LayoutOk k.lay S.ly) (hgm : k.gm.val = S.gm)
    (hmu : S.ly.mu = kd.mu) (hbits : k.nonce_bits.val = nonceBits S.ly kd) (hb : k.nonce_bits.val ≤ 2 ^ 14)
    (hfit : LevelsFit cols 0 kd.mu k.levels.val kd.levels) (r2 : 2 ≤ kd.levels.length)
    (hlast : lastVars kd.mu kd.levels ≤ kd.mu) (hdim : S.MU ≤ 30 ∧ S.M ≤ 35 ∧ S.lty ≤ 32)
    (hr4 : S.ly.m ≤ 35 ∧ S.ly.sl ≤ 30 ∧ 1 ≤ S.gm % 64 ∧ S.gm < 512) (hsl : k.lay.sl.val ≤ 12) (hs : StackOk S stack)
    (ho : OwnOk S o) (hg : Guarded k.lay.sl.val stack.lty.val c) (hp : proof.val.length ≤ 2 ^ 15)
    (hn : I.named (byte c.class) (wds c.id.val ++ 0 :: (wds c.stmt.val).tail)) :
    check_outer k stack c proof o ⦃ r => r = .Ok () ↔ (((opening (byte c.class) (nonceBits S.ly kd) (wds c.id.val)
      (wds c.stmt.val) (wds proof.val)).bind (head.on g)).bind fun y => (tail S kd cols y.1).on g y.2).isSome ⦄ := by
  have hty' : c.ty.val = S.ty := hty.trans hty0.symm
  have hmu30 : kd.mu ≤ 30 := hmu ▸ hS.2.1.trans hdim.1
  unfold check_outer
  refine spec_bind (start_spec I k stack c proof hg hsl hty hix hb hp hn) fun r hr => ?_
  rw [hbits] at hr
  generalize (opening _ _ _ _ _).bind (head.on g) = o0 at hr ⊢
  obtain ⟨tr, root, pt, hv⟩ | e := r
  swap
  · obtain _ | y := o0
    · simp [branch_err, residual_err]
    · exact hr.elim
  obtain _ | ⟨y, t0⟩ := o0
  · exact hr.elim
  obtain ⟨h0, rfl⟩ := hr
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, Option.bind_some, tail]
  dsimp only at h0
  refine spec_bind (front_at h0 k.lay hlay) ?_
  rintro ⟨r, tr1⟩ hr
  rw [uncurry'_pair] at hr
  rw [uncurry_apply_pair]
  generalize eo : Act.on _ g _ = o1 at hr
  obtain f | e := r
  swap
  · rw [on_bind_none (eo.trans (meets_err.1 hr))]
    simp [branch_err, residual_err]
  obtain ⟨o3, t1, e1, ⟨f1, f2, f3⟩, h1⟩ := meets_ok.1 hr
  rw [on_bind_some (eo.trans e1)]
  clear eo e1 hr
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (batch_spec h1 k f.slices c.stmt o3.1 hS hpin hly hgm hst f3 hr4) ?_
  rintro ⟨r, tr2⟩ hr
  rw [uncurry'_pair] at hr
  rw [uncurry_apply_pair]
  generalize eo : Act.on _ g _ = o1 at hr
  obtain b | e := r
  swap
  · rw [on_bind_none (eo.trans (meets_err.1 hr))]
    simp [branch_err, residual_err]
  obtain ⟨c6, t2, e2, ⟨b1, ⟨b2, b3, b4, b5, b6⟩, rh, b7, b8⟩, h2⟩ := meets_ok.1 hr
  rw [on_bind_some (eo.trans e2), ← b1]
  clear eo e2 hr
  simp only [branch_ok, bind_tc_ok]
  have hfit' : LevelsFit cols 0 kd.mu (alloc.vec.Vec.deref k.levels).val kd.levels := by
    rw [switch_deref]
    exact hfit
  refine spec_bind (rounds_spec h2 _ root b.claim pt hv hfit' r2 hmu30) ?_
  rintro ⟨r, tr3⟩ hr
  rw [uncurry'_pair] at hr
  rw [uncurry_apply_pair]
  generalize eo : Act.on _ g _ = o1 at hr
  obtain op | e := r
  swap
  · rw [on_bind_none (eo.trans (meets_err.1 hr))]
    simp [branch_err, residual_err]
  obtain ⟨y, t3, e3, hop, h3⟩ := meets_ok.1 hr
  rw [on_bind_some (eo.trans e3)]
  clear eo e3 hr
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (stacked_spec k.lay stack c.ty b _ hS hly hs hty' hdim
    (by rw [switch_deref, hop.len, hmu]) b3 b4) fun r hr => ?_
  obtain ⟨point, w, rfl, hpt, hw⟩ := hr
  rw [switch_deref, hop.point] at hpt hw
  have hro : Agree S.ly.mu y.2.ro (Aggregate.Reader.pt y.2.ro) := by
    have := agree_self y.2.ro
    rwa [← hop.point, List.length_map, hop.len, ← hmu, hop.point] at this
  have hag := stackList_agree S hS (logicalList_agree hS.2.2.2.2.2.1 hro) (RX := Aggregate.Reader.pt (l2 b.rx.val))
    (RS := Aggregate.Reader.pt (l2 b.rs.val)) ⟨by simpa using b3, fun _ _ => rfl⟩ ⟨by simpa using b4, fun _ _ => rfl⟩
  rw [← hpt] at hag
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  have hz : ∀ i < S.lty, pt2 (alloc.vec.Vec.deref point).val (S.MU + S.M + 2 + i) = 0 := fun i hi => by
    rw [switch_deref]
    refine (hag.2 _ (by omega)).trans ?_
    have := hS.2.1
    have := hS.2.2.1
    rw [Sys.stackPt, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hty0]
    simp [bitsOf]
  refine spec_bind (Table.own_value_spec S o _ b.lam rh ho hp0 hp1 b7) fun r hr => ?_
  rw [if_pos ⟨by simpa [switch_deref] using hag.1, hz⟩] at hr
  obtain ⟨v, rfl, hv'⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (close_spec op b f.rho _ hop hlast hmu30) fun r hr => ?_
  have hwt := b8 (l2 f.rho.val) y.2.ro _ ⟨by simpa using f1, fun _ _ => congrFun f2 _⟩ hro
  have hsum : dotS (l2 b.delta.val) (weightEach (l2 f.rho.val) y.2.ro b.delta.val.length) +
      dotS (l2 b.m.val) (l2 (Array.make 2#usize [v, w]).val) = c6.2 (Aggregate.Reader.pt y.2.ro) := by
    rw [← hwt, closeWeight, ← hpt, ← hw, List.length_map]
    rw [switch_deref] at hv'
    exact congrArg _ (congrArg _ (by simp [hv', pt2]))
  rw [hsum] at hr
  rw [Act.on_bind, on_need]
  obtain u | e := r
  · rw [if_pos (hr.1 rfl)]
    simp only [branch_ok, bind_tc_ok, Option.bind_some]
    refine spec_mono (Rounds.finish_spec h3) fun r hr => ?_
    obtain u | e := r
    · obtain ⟨_, _, e4, -⟩ := meets_ok.1 hr
      exact iff_of_true rfl (Option.isSome_iff_exists.2 ⟨_, e4⟩)
    · exact iff_of_false (fun h => nomatch h) (by rw [show (Ref.finish (nonceBits S.ly kd)).on g t3 = none from meets_err.1 hr]; simp)
  · rw [if_neg fun h => nomatch hr.2 h]
    simp [branch_err, residual_err]

end Refine.Aggregate.Opening
