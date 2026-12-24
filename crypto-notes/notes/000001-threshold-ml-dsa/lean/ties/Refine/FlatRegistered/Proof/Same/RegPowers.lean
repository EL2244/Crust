-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegAbs
import Refine.FlatRegistered.Proof.Same.RegTwist
import Refine.FlatRegistered.Proof.Same.RegBits
/-! # The tests on the tree of powers -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop} {P : Pub} {g : ℕ} {R : Type} (rn : run.Runner R) (u : R)
variable [Fintype L] {o : Mid Fq Fp} {f : Flat203.Reg.Folds Fq Fp} {l : Flat203.Reg.Grown L}

theorem side_one_spec {t w} (point : Slice e.E) (eta) (ring : Slice fq.F) (digest : Slice fp.Fp) {ws} (ht : TreeIs t P)
    (hw : PowersIs w P.e l.powers) (hp : Pt IsL point.val (P.e + 12) l.point) (he : Pt IsL eta.val 14 l.eta)
    (hr : Pt IsF ring.val (P.n + 6) f.xz) (hd : Pt IsG digest.val (P.n + 6) f.yz) (hs : WeightsIs ws (Flat203.Reg.out P o f l.V)) :
    registered.powers.side_one rn u t w point eta ring digest ws ⦃ r =>
      Decides r (l.Powered (P.rows A B (Flat203.Reg.out P o f l.V))) ∧
        ∀ v, r = .Ok v → toL v = ∑ i ∈ range 23, l.powers.ya i ^ 2 ^ i ⦄ := by
  unfold registered.powers.side_one
  step with twist_weight_spec ht (P.rows A B (Flat203.Reg.out P o f l.V)) rfl point _ _ w.batch hp (pt_deref hw.place)
    (pt_deref hw.base) as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step with need_equal_spec as ⟨r, hr1⟩
  rw [hz, hy, hx, hw.values.1, hw.values.2, hw.batch, add_comm 1] at hr1
  unfold Flat203.Reg.Grown.Powered Decides
  rw [hr1]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact ⟨fun c => ‹¬ _› c.1, nofun⟩
  rename_i t1
  simp only [branch_ok, bind_tc_ok]
  step with bit_sum_spec rn u ht w.bits ring digest (o := Flat203.Reg.out P o f l.V) ⟨hw.bits.1, hw.bits.2.1, hw.bits.2.2.1⟩ hr hd hs
    as ⟨b, hb⟩
  step with need_equal_spec as ⟨r2, hr2⟩
  rw [hw.bits.2.2.2] at hr2
  rw [hr2]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact ⟨fun c => ‹¬ _› (hb.1 c.2.1), nofun⟩
  rename_i t2
  simp only [branch_ok, bind_tc_ok]
  obtain ⟨q1, q2⟩ := hw.leaves
  generalize w.leaves = lv at q1 q2 ⊢
  obtain ⟨pt, val⟩ := lv
  step with leaf_table_spec eta _ he (pt_deref q1) as ⟨v, hv⟩
  step with need_equal_spec as ⟨r3, hr3⟩
  rw [show toL val = _ from q2, hv] at hr3
  rw [hr3]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact ⟨fun c => ‹¬ _› c.2.2, nofun⟩
  rename_i t3
  simp only [branch_ok, bind_tc_ok]
  exact WP.spec_bind (frobenius_sum_spec _ hw.ya) fun s hs' =>
    (WP.spec_ok _).2 ⟨⟨t1, hb.2 t2, t3⟩, fun _ e => by cases e; exact hs'⟩

end Refine.FlatRegistered.Code
