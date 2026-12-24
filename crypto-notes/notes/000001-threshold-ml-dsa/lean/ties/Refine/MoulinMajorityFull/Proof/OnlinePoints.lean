import Refine.MoulinMajorityFull.Proof.OnlinePure
open Common MoulinMajority
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof ControlFlow
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext]

def wValues (A : Mat) (ts : List ℕ) (keep : OutputShares) : ℕ → Fq :=
  byAttempt ts 1536 fun τ => nth (imageOf A fun j => (keep (.nonce τ) j).2)

omit X in
theorem w_points_spec {e : Entered} {pool : ReadyBatch} {k : Moulin.Proof.Class} {keep : OutputShares} (he : EnteredIs e pool k (some keep))
    {tries : Slice (Option Attempt)} {ts : List ℕ} (hl : tries.val.length = ts.length)
    (hT : ∀ n (hn : n < ts.length), ∃ tr, tries.val[n]? = some (some tr) ∧ PointsIs tr ts[n] keep)
    (hsmall : 1536 * ts.length ≤ Usize.max) {points : secret.Secret (alloc.vec.Vec field.Fq)} (hp : points.val = []) :
    w_points e tries true points ⦃ r => Audit.Tab IsQ r.val (1536 * ts.length) (wValues pool.A ts keep) ⦄ := by
  unfold w_points w_points_loop
  simp only [if_true]
  refine Fips.range_loop _ ts.length (fun c (v : secret.Secret (alloc.vec.Vec field.Fq)) =>
    Audit.Tab IsQ v.val (1536 * c) (wValues pool.A ts keep)) _ _ _ (by simp [hl]) (by simp)
    (by rw [hp]; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩) ?_ ?_
  · intro c it it' v hc en hv
    obtain ⟨tr, htr, hpts⟩ := hT c.val hc
    simp only [w_points_loop.body, en, bind_tc_ok]
    have hc' : c.val < tries.val.length := by rw [hl]; exact hc
    step as ⟨o1, ho1⟩
    have eo : o1 = some tr := by
      rw [List.getElem?_eq_getElem hc'] at htr; simp_all
    subst eo
    step as ⟨v0, hv0⟩
    subst hv0
    refine spec_bind (image_spec he.key (x := alloc.vec.Vec.deref tr.mq) (by rw [Audit.deref_val]; exact hpts.mq)) fun f hf => ?_
    step as ⟨v1, hv1⟩
    subst hv1
    simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
    have hlen : v.val.length + (alloc.vec.Vec.deref v1).val.length ≤ Usize.max := by
      rw [Audit.deref_val, hv.1, hf.1]
      have : 1536 * (c.val + 1) ≤ 1536 * ts.length := Nat.mul_le_mul_left _ hc
      omega
    refine spec_bind (spec_bind (Check.extend_spec field.Fq.Insts.CoreCloneClone (fun _ => rfl) v _ hlen)
      fun r hr => (spec_ok _).2 hr) fun r hr => ?_
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr, Audit.deref_val, show 1536 * (c.val + 1) = 1536 * c.val + 1536 by ring]
    refine hv.append (hf.congr fun j hj => ?_)
    rw [wValues, byAttempt, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hj, add_zero, List.getElem?_eq_getElem hc,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    rfl
  · intro it v en hv
    simp only [w_points_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

omit X in
theorem w_points_coordinator (e : Entered) (tries : Slice (Option Attempt)) (points : secret.Secret (alloc.vec.Vec field.Fq)) :
    w_points e tries false points = ok points := by
  simp [w_points]
end Refine.MoulinMajorityFull.Online
