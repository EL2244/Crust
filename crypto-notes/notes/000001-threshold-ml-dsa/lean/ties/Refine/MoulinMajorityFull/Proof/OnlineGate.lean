import Refine.MoulinMajorityFull.Proof.OnlinePure
open Shared.Gauss Moulin.Proof MoulinMajority
open _root_.Rust moulin_majority_full.pick moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem gv_points_spec {t : MoulinMajority.Task G} {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {keep : OutputShares}
    (he : EnteredIs e pool k (some keep)) (hr : k.row = t.row) {live : Slice (Option (pick.Pick × Attempt))}
    {τs : List ℕ} {chs : ℕ → Chal}
    (hL : List.Forall₂ (fun entry τ => ∃ pk tr, entry = some (pk, tr) ∧ PointsIs tr τ keep ∧ IntsAre pk.c.val (chs τ) ∧
      IntsAre pk.cc.val (times (chs τ) (conj (chs τ))) ∧ ∀ j, |chs τ j| ≤ 1) live.val τs)
    (hsmall : τs.length < Usize.max) :
    gv_points e live true ⦃ r => Tab IsP r.val τs.length
      (fun j => testShare t pool.maskedKey (chs (τs.getD j 0)) (τs.getD j 0) keep) ⦄ := by
  have hl := hL.length_eq
  unfold gv_points gv_points_loop
  simp only [if_true]
  step as ⟨p0, hp0⟩
  refine Fips.range_loop _ τs.length (fun c (v : secret.Secret (alloc.vec.Vec field.Fp)) =>
    Tab IsP v.val c (fun j => testShare t pool.maskedKey (chs (τs.getD j 0)) (τs.getD j 0) keep)) _ _ _ (by simp [hl]) (by simp)
    (by rw [hp0]; exact ⟨by simp [alloc.vec.Vec.with_capacity], fun _ h => absurd h (by simp [alloc.vec.Vec.with_capacity] at h)⟩) ?_ ?_
  · intro c it it' v hc en hv
    simp only [gv_points_loop.body, en, bind_tc_ok]
    have hc' : c.val < live.val.length := by rw [hl]; exact hc
    obtain ⟨pk, tr, hen, hpt, hc1, hcc, hab⟩ := (List.forall₂_iff_get.1 hL).2 c.val hc' hc
    step as ⟨o1, ho1⟩
    have ho : o1 = some (pk, tr) := by rw [ho1]; simpa using hen
    rw [ho]
    refine spec_bind (gv_spec he hr hc1 hcc hab hpt) fun f hf => ?_
    have hvl : v.val.length < Usize.max := by rw [hv.1]; omega
    refine spec_bind (Check.secret_push _ v f hvl) fun r hr' => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr']
    refine hv.push ?_
    rw [List.getD_eq_getElem _ _ hc]
    simpa using hf
  · intro it v en hv
    simp only [gv_points_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

omit X in
theorem acc_points_spec {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {keep : OutputShares}
    (he : EnteredIs e pool k (some keep)) {live : Slice (Option (pick.Pick × Attempt))} {τs : List ℕ}
    (hL : List.Forall₂ (fun entry τ => ∃ pk tr, entry = some (pk, tr) ∧ PointsIs tr τ keep) live.val τs)
    {gv : Slice field.Fp} {gvs : ℕ → Moulin.Fp} (hg : Tab IsP gv.val τs.length gvs) (hsmall : τs.length < Usize.max) :
    acc_points e live gv true ⦃ r => Tab IsP r.val τs.length (fun j => accC k.row (gvs j) (τs.getD j 0) keep) ⦄ := by
  have hl := hL.length_eq
  unfold acc_points acc_points_loop
  have hcount : (if live.len < gv.len then ok live.len else ok gv.len : Result Usize) = ok live.len := by
    have e1 : live.len = gv.len := by simp [Slice.len, hl, hg.1]
    rw [e1]; simp
  dsimp only
  rw [hcount, bind_tc_ok]
  simp only [if_true]
  step as ⟨p0, hp0⟩
  refine Fips.range_loop _ τs.length (fun c (v : secret.Secret (alloc.vec.Vec field.Fp)) =>
    Tab IsP v.val c (fun j => accC k.row (gvs j) (τs.getD j 0) keep)) _ _ _ (by simp [Slice.len, hl]) (by simp)
    (by rw [hp0]; exact ⟨by simp [alloc.vec.Vec.with_capacity], fun _ h => absurd h (by simp [alloc.vec.Vec.with_capacity] at h)⟩) ?_ ?_
  · intro c it it' v hc en hv
    simp only [acc_points_loop.body, en, bind_tc_ok]
    have hc' : c.val < live.val.length := by rw [hl]; exact hc
    obtain ⟨pk, tr, hen, hpt⟩ := (List.forall₂_iff_get.1 hL).2 c.val hc' hc
    step as ⟨o1, ho1⟩
    have ho : o1 = some (pk, tr) := by rw [ho1]; simpa using hen
    rw [ho]
    have hgc : c.val < gv.val.length := by rw [hg.1]; exact hc
    step as ⟨f, hf⟩
    have hfv : IsP f (gvs c.val) := by rw [hf]; exact hg.2 c.val hgc
    refine spec_bind (acc_spec he.class_ hfv hpt) fun a ha => ?_
    have hvl : v.val.length < Usize.max := by rw [hv.1]; omega
    refine spec_bind (Check.secret_push _ v a hvl) fun r hr' => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr']
    refine hv.push ?_
    rw [List.getD_eq_getElem _ _ hc]
    simpa using ha
  · intro it v en hv
    simp only [acc_points_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

omit X in
theorem gv_points_coordinator (e : Entered) (live : Slice (Option (pick.Pick × Attempt))) :
    gv_points e live false ⦃ r => r.val = [] ⦄ := by
  unfold gv_points
  simp [secret.Secret.new, alloc.vec.Vec.with_capacity]

omit X in
theorem acc_points_coordinator (e : Entered) (live : Slice (Option (pick.Pick × Attempt))) (gv : Slice field.Fp) :
    acc_points e live gv false ⦃ r => r.val = [] ⦄ := by
  unfold acc_points
  simp only [Bool.false_eq_true, if_false, secret.Secret.new, alloc.vec.Vec.with_capacity, bind_tc_ok]
  split <;> simp
end Refine.MoulinMajorityFull.Online
