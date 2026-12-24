import Refine.MoulinMajorityFull.Proof.PackedCheckSums
import Refine.MoulinMajorityFull.Proof.PackedCheckTailProducts
import Refine.MoulinMajorityFull.Proof.PackedCheckWeighed
open Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

variable [X : MoulinMajority.Rust.Ext]

theorem first_sums_spec' (laws : ring.HeldLaws X) {G : Setup} {t : MoulinMajority.Task G} (D : Check.Dim) {lists : packed.check.Lists}
    {q : Run} {ρ σ : Check.Kp} {pt : ℕ} {μ : Check.Kp} {w : Moulin.Fp} {keeps : Bool} {W : (ℕ → Check.Kp) × (ℕ → Moulin.Fp) × Check.Kp}
    (hL : ListsIs lists t (D.k1 * D.k2) q ρ σ pt μ w keeps W) (hck : polysPerUnit t ≤ D.k2)
    (hlen : q.x.length + 1 + polysPerUnit t ≤ D.k1 * D.k2) (hxy : q.x.length = q.y.length)
    {own : Slice field.Fp} {M : ℕ → Moulin.Fp} (hown : keeps = true → Check.Tab Check.IsP own.val (32 + 16 * D.k1 + 16 * D.k2) M)
    (k1 : Usize) (hk : k1.val = D.k1) :
    packed.check.first_sums lists own k1 ⦃ v => Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from v).val (8 * (2 * D.k1 - 2))
      (flatten fun e => μ * tailedH D (q.x' (polysPerUnit t)) q.y' (q.y.length + 1) (polysPerUnit t) (fun i => mixWeight t ρ σ i pt) e +
        if keeps ∧ e < 2 * D.k1 - 2 then w • (keptH D W (ρ ^ q.claims) e - quad4 (fun j => M (32 + j)) e) else 0) ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := D.bounds
  have hfirst : D.second.first = 0 := rfl
  unfold packed.check.first_sums
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with tailed_products_spec laws D k1 hk (Check.Tab.deref hL.x) (Check.Tab.deref hL.y) (a := lists.first.at)
    (Check.Tab.deref hL.tail) hck (by rw [hL.place, ← hxy]; omega) as ⟨pr, hpr⟩
  rw [hL.place] at hpr
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  have hprl : (show alloc.vec.Vec field.Kp from pr).val.length = 2 * D.k1 - 2 := hpr.len
  have hbig := Audit.usize_big
  cases hkp : keeps
  · obtain ⟨-, -, hz0⟩ := hL.plain hkp
    rw [if_pos (by simp [show (show alloc.vec.Vec field.Kp from lists.z).val = [] from hz0])]
    step with tab_vec_usize lists.mu 0#usize hL.mu (by decide) as ⟨f, hf⟩
    simp only [lift, bind_tc_ok]
    refine spec_mono (both_sent_spec hf (Check.Tab.deref hpr) fp_zero.1 (m := 0) (B := fun _ => 0)
      ⟨by simp [Array.to_slice, Std.Array.empty], fun _ h => by simp [Array.to_slice, Std.Array.empty] at h⟩ (m' := 0) (M := fun _ => 0)
      ⟨by simp [Array.to_slice, Std.Array.empty], fun _ h => by simp [Array.to_slice, Std.Array.empty] at h⟩ le_rfl (by omega))
      fun v hv => hv.congr fun p _ => ?_
    simp
  · obtain ⟨hxk, hyk, hz1⟩ := hL.kept hkp
    have hzl : (show alloc.vec.Vec field.Kp from lists.z).val.length = 1 := hz1.len
    rw [if_neg (by intro h; simp at h; rw [h] at hzl; simp at hzl)]
    step with Check.first_products_specD laws k1 hk (D := D)
      (c := ⟨fun n => ρ ^ q.claims * W.1 n, fun p => algebraMap Moulin.Fp Check.Kp (W.2.1 p), 0⟩) (Check.Tab.deref hxk)
      (Check.Tab.deref hyk) (fun _ _ => rfl) as ⟨kept, hkept⟩
    step with tab_vec_usize lists.mu 0#usize hL.mu (by decide) as ⟨f, hf⟩
    step with tab_vec_usize lists.weight 0#usize hL.weight (by decide) as ⟨f1, hf1⟩
    step with starts_spec k1 (by omega) as ⟨a, ea⟩
    have ha0 : (a.val[0]'(by simp [a.property])).val = 32 := by
      have := congrArg (·[0]?) ea; simpa using this
    step as ⟨i, ei⟩
    have hi : i.val = 32 := by rw [ei]; exact ha0
    have hown := hown hkp
    have hol : own.val.length = 32 + 16 * D.k1 + 16 * D.k2 := hown.len
    step as ⟨s7, es7⟩
    have hs7 : Check.Tab Check.IsP s7.val (16 * D.k1 + 16 * D.k2) fun j => M (32 + j) := by
      rw [es7, hi]
      refine ⟨by simp [hol]; omega, fun j hj => ?_⟩
      have hj' : 32 + j < own.val.length := by simp at hj; omega
      simp only [List.getElem_drop]
      exact hown.get (32 + j) (by omega)
    have hkept' : Check.Tab Check.Is4 (alloc.vec.Vec.deref kept).val (2 * D.k1 - 2) fun e => keptH D W (ρ ^ q.claims) e := by
      refine (Check.Tab.deref hkept).congr fun e _ => ?_
      simp only [keptH, hfirst, Nat.not_lt_zero, if_false]
    refine spec_mono (both_sent_spec hf (Check.Tab.deref hpr) hf1.1 hkept' hs7 (by omega) (by omega)) fun v hv =>
      hv.congr fun p _ => ?_
    rw [hf1.2]

end Refine.MoulinMajorityFull.Packed
