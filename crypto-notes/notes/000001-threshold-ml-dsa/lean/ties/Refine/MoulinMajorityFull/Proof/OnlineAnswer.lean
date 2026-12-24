import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.OnlineBase
import Refine.MoulinMajorityFull.Proof.OnlineIs
import Refine.MoulinMajorityFull.Proof.SteerJoin
open Common _root_.Rust Shared.Gauss Moulin.Proof MoulinMajority
open moulin_majority_full.pick moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext]

def cOf (keep : OutputShares) (c : Chal) : Vec 5 Fq := scale c (fun k => (keep .key k).2)
def zOf (keep : OutputShares) (τ : ℕ) (c : Chal) : Vec 5 Fq := fun k => (keep (.nonce τ) k).2 + cOf keep c k

set_option maxRecDepth 100000 in
theorem answer_spec {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {keep : OutputShares} (he : EnteredIs e pool k (some keep))
    {pick : moulin_majority_full.pick.Pick} {y : Moulin.Proof.Pick} {P : Digits} (hp : Steer.PickIs pool.A P pick y)
    (hc : y.c = sampleInBall (X.H y.ct)) (hfull : Fips.Full (X.H y.ct)) {own : Attempt} {τ : ℕ}
    (ho : PointsIs own τ keep) :
    signing.answer e pick own ⦃ r => Audit.Tab IsQ r.val 1280 (nth (zOf keep τ y.c)) ⦄ := by
  unfold signing.answer
  have hct : bytes pick.ctilde.val = y.ct := hp.2.2.1
  refine spec_bind (Fips.sample_spec pick.ctilde (by rw [hct]; exact hfull)) fun ch hch => ?_
  step as ⟨v0, hv0⟩
  subst hv0
  have hsq0 : Audit.Tab IsQ e.sq.val 1280 (fun j => (keep .key j).2) := he.sq
  have hsq : Rust.Below q (alloc.vec.Vec.deref e.sq).val (fun i : Fin (5 * 256) => (keep .key i).2) := by
    rw [Audit.deref_val]; exact tab_below.1 hsq0
  refine spec_bind (Fips.challenge_times_spec hch hsq) fun v1 hv1 => ?_
  have hv1t : Audit.Tab IsQ v1.val (5 * 256) (nth (scale (sampleInBall (X.H (bytes pick.ctilde.val))) fun i => (keep Output.key ↑i).2)) :=
    tab_of_below hv1
  have hmq := ho.mq
  step as ⟨csq, hcsq⟩
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  have a2 : (alloc.vec.Vec.len own.mq).val = 2816 := by simp [hmq.1]
  have a3 : (alloc.vec.Vec.len v3).val = 1280 := by rw [hv3, hcsq]; simp [hv1t.1]
  rw [if_neg (by scalar_tac)]
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, secret.Secret.new]
  have l3 : v3.val.length = 1280 := by rw [hv3, hcsq]; exact hv1t.1
  have hcv : Audit.Tab IsQ csq.val 1280 (nth (cOf keep y.c)) := by
    rw [hcsq, hc, ← hct]; exact hv1t
  have hlen1280 : (alloc.vec.Vec.len csq).val = 1280 := by simp [hcv.1]
  unfold answer_loop
  refine Fips.range_loop _ 1280 (fun c (v : secret.Secret (alloc.vec.Vec field.Fq)) =>
    Audit.Tab IsQ v.val c (nth (zOf keep τ y.c))) _ _ _ hlen1280 (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], fun _ h => absurd h (by simp [alloc.vec.Vec.with_capacity] at h)⟩ ?_ ?_
  · intro j it it' v hj en hv
    simp only [answer_loop.body, en, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    have hj1 : j.val < own.mq.val.length := by rw [hmq.1]; omega
    have hj2 : j.val < csq.val.length := by rw [hcv.1]; exact hj
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ha' := hmq.2 j.val hj1
    have hb' := hcv.2 j.val hj2
    rw [← ha] at ha'; rw [← hb] at hb'
    refine spec_bind (fq_add_spec a b ha'.1 hb'.1) fun s hs => ?_
    have hvl : v.val.length < Usize.max := by rw [hv.1]; scalar_tac
    refine spec_bind (Check.secret_push _ v s hvl) fun r hr => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr]
    refine hv.push ⟨hs.1, ?_⟩
    change fqOf s = _
    rw [hs.2]
    have e1 : fqOf a = (keep (Output.nonce τ) j.val).2 := ha'.2
    have e2 : fqOf b = nth (cOf keep y.c) j.val := hb'.2
    rw [e1, e2]
    simp only [nth, zOf, dif_pos (show j.val < 5 * 256 by omega)]
  · intro it v en hv
    simp only [answer_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

theorem last_points_spec {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {keep : OutputShares} (he : EnteredIs e pool k (some keep))
    {accepted : alloc.vec.Vec (moulin_majority_full.pick.Pick × Attempt)} {taken : List ℕ} {chs : ℕ → Chal}
    (hA : List.Forall₂ (fun (e : moulin_majority_full.pick.Pick × Attempt) τ => ∃ y P, Steer.PickIs pool.A P e.1 y ∧ y.c = chs τ ∧
      y.c = sampleInBall (X.H y.ct) ∧ Fips.Full (X.H y.ct) ∧ PointsIs e.2 τ keep) accepted.val taken)
    (hsmall : 1280 * taken.length ≤ Usize.max) {points : secret.Secret (alloc.vec.Vec field.Fq)} (hp : points.val = []) :
    last_points e accepted points ⦃ r => Audit.Tab IsQ r.val (1280 * taken.length)
      (byAttempt taken 1280 fun τ => nth (zOf keep τ (chs τ))) ⦄ := by
  have hl := hA.length_eq
  unfold last_points last_points_loop
  refine Fips.range_loop _ taken.length (fun c (v : secret.Secret (alloc.vec.Vec field.Fq)) =>
    Audit.Tab IsQ v.val (1280 * c) (byAttempt taken 1280 fun τ => nth (zOf keep τ (chs τ)))) _ _ _
    (by simp [alloc.vec.Vec.len, hl]) (by simp) (by rw [hp]; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_ ?_
  · intro c it it' v hc en hv
    simp only [last_points_loop.body, en, bind_tc_ok]
    have hc' : c.val < accepted.val.length := by rw [hl]; exact hc
    obtain ⟨y, P, hpk, hyc, hyb, hfull, hpts⟩ := (List.forall₂_iff_get.1 hA).2 c.val hc' hc
    step as ⟨pe, own, heq⟩
    have hg : accepted.val[c.val] = (pe, own) := heq.symm
    simp only [List.get_eq_getElem, hg] at hpk hpts
    refine spec_bind (answer_spec he hpk hyb hfull hpts) fun f hf => ?_
    rw [hyc] at hf
    step as ⟨f1, hf1⟩
    subst hf1
    simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
    have hlen : v.val.length + (alloc.vec.Vec.deref f1).val.length ≤ Usize.max := by
      rw [Audit.deref_val, hv.1, hf.1]
      have : 1280 * (c.val + 1) ≤ 1280 * taken.length := Nat.mul_le_mul_left _ hc
      omega
    refine spec_bind (spec_bind (Check.extend_spec field.Fq.Insts.CoreCloneClone (fun _ => rfl) v _ hlen)
      fun r hr => (spec_ok _).2 hr) fun r hr => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr, Audit.deref_val, show 1280 * (c.val + 1) = 1280 * c.val + 1280 by ring]
    refine hv.append (hf.congr fun j hj => ?_)
    rw [byAttempt, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hj, add_zero, List.getElem?_eq_getElem hc,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rfl
  · intro it v en hv
    simp only [last_points_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
end Refine.MoulinMajorityFull.Online
