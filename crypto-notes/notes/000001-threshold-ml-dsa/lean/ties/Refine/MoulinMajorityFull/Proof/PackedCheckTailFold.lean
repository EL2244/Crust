import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.CheckLong
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckOmega
import Rust.MoulinMajorityFull.Funs.PackedProducts
open MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

def tailAdd (k2 a : ℕ) (W T : ℕ → MoulinMajority.Check.Kp) (i n : ℕ) : MoulinMajority.Check.Kp :=
  ∑ e ∈ range i, if (a + e) % k2 = n then W ((a + e) / k2) * T e else 0

theorem tailed_fold_spec {w x : Slice field.Kp} {y : Slice field.Fp} {pair : Array field.Kp 2#usize} {k1 k2 : ℕ}
    {W xs : ℕ → MoulinMajority.Check.Kp} {ys : ℕ → Moulin.Fp} {x₀ y₀ : MoulinMajority.Check.Kp} (h0 : 0 < k1) (h1 : k1 ≤ 2 ^ 16) (h2 : k1 * k2 ≤ 2 ^ 25)
    (hw : Check.Tab Check.Is4 w.val k1 W) (hx : Check.Tab Check.Is4 x.val (k1 * k2) xs)
    (hy : Check.Tab Check.IsP y.val (k1 * k2) ys) (hp : Check.Tab Check.Is4 pair.val 2 fun i => if i = 0 then x₀ else y₀)
    {a : Usize} {tail : Slice field.Kp} {m : ℕ} {T : ℕ → MoulinMajority.Check.Kp} (ht : Check.Tab Check.Is4 tail.val m T)
    (hat : a.val + m ≤ k1 * k2) (hk2 : 0 < k2) :
    packed.products.tailed_fold w x y a tail pair ⦃ r =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from r.1).val (k2 + 1)
        (fun | 0 => x₀ | n + 1 => ∑ j ∈ range k1, W j * xs (j * k2 + n)) ∧
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from r.2).val (k2 + 1)
        (fun | 0 => y₀ | n + 1 => ∑ j ∈ range k1, ys (j * k2 + n) • W j + tailAdd k2 a.val W T m n) ⦄ := by
  have hwl := hw.len; have hyl := hy.len; have htl := ht.len
  unfold packed.products.tailed_fold
  step as ⟨k, ek⟩
  have ek' : k.val = k2 := by rw [ek]; simp only [Slice.len_val, hyl, hwl]; exact Nat.mul_div_cancel_left _ h0
  step with Check.fold_spec h0 h1 h2 hw hx hy hp as ⟨fx, fy, hfx, hfy⟩
  have hbig := Audit.usize_big
  refine spec_bind (Pₘ := fun v : secret.Secret (alloc.vec.Vec field.Kp) =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from v).val (k2 + 1)
        (fun | 0 => y₀ | n + 1 => ∑ j ∈ range k1, ys (j * k2 + n) • W j + tailAdd k2 a.val W T m n)) ?_ fun v hv => ?_
  · unfold packed.products.tailed_fold_loop
    refine Check.span_loop _ (fun i (v : secret.Secret (alloc.vec.Vec field.Kp)) =>
        Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from v).val (k2 + 1)
          (fun | 0 => y₀ | n + 1 => ∑ j ∈ range k1, ys (j * k2 + n) • W j + tailAdd k2 a.val W T i n)) _ _ _ _
      (Nat.zero_le _) (hfy.congr fun n _ => by cases n <;> simp [tailAdd]) ?_ ?_
    · rintro i it it' v - hlt e1 hv
      have hi : i.val < m := by simpa [htl] using hlt
      simp only [packed.products.tailed_fold_loop.body, e1, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref,
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
      have hpl : a.val + i.val < k1 * k2 := by omega
      step as ⟨pl, epl⟩
      step as ⟨i1, ei1⟩
      have hmod : i1.val < k2 := by rw [ei1, epl, ek']; exact Nat.mod_lt _ hk2
      step as ⟨i2, ei2⟩
      step with tab_vec_usize v i2 hv (by omega) as ⟨g, hg⟩
      step as ⟨i3, ei3⟩
      have hdiv : i3.val < k1 := by rw [ei3, epl, ek']; exact (Nat.div_lt_iff_lt_mul hk2).2 hpl
      step with Check.tab_slice w i3 hw hdiv as ⟨f1, hf1⟩
      step with Check.tab_slice tail i ht hi as ⟨f2, hf2⟩
      step as ⟨f3, hf3⟩
      step with kp_add_spec g f3 hg.1 hf3.1 as ⟨f4, hf4, ef4⟩
      step as ⟨i4, ei4⟩
      step as ⟨i5, ei5⟩
      step as ⟨old, back, eold, eback⟩
      refine ⟨back f4, rfl, ?_⟩
      rw [eback, alloc.vec.Vec.set_val_eq]
      have hi5 : i5.val = (a.val + i.val) % k2 + 1 := by rw [ei5, ei4, epl, ek']; ring
      have hi2 : i2.val = (a.val + i.val) % k2 + 1 := by rw [ei2, ei1, epl, ek']; ring
      have hi3 : i3.val = (a.val + i.val) / k2 := by rw [ei3, epl, ek']
      rw [hi5]
      refine hv.set ⟨hf4, ?_⟩ fun n' _ hn' => ?_
      · rw [ef4, hg.2, hf3.2, hi2, hi3]
        simp only [tailAdd, sum_range_succ, if_true]
        abel
      · rcases n' with _ | n'
        · rfl
        · have hne : (a.val + i.val) % k2 ≠ n' := fun e => hn' (by rw [e])
          simp only [tailAdd, sum_range_succ, if_neg hne, add_zero]
    · rintro it it' v e1 hv
      simp only [packed.products.tailed_fold_loop.body, e1, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [htl] using hv⟩
  · exact (spec_ok _).2 ⟨hfx, hv⟩
end Refine.MoulinMajorityFull.Packed
