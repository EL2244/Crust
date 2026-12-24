import Refine.MoulinMajorityFull.Proof.PackedCheckNarrow
import Refine.MoulinMajorityFull.Proof.PackedCheckOmega
import Refine.MoulinMajorityFull.Proof.PackedCheckTailLists
import Refine.MoulinMajorityFull.Proof.PackedCheckTailMath
open Moulin MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem add_part_loop {c : Usize} {part : secret.Secret (alloc.vec.Vec field.Kp)} {n : ℕ} {P0 Q : ℕ → MoulinMajority.Check.Kp}
    (hp : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from part).val n Q)
    {products : secret.Secret (alloc.vec.Vec field.Kp)}
    (h0 : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from products).val n P0) {e : Usize} (he : e.val = n) :
    packed.products.tailed_products_loop0_loop0 ⟨0#usize, e⟩ products c part ⦃ r =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from r).val n fun j => P0 j + zZ ^ c.val * Q j ⦄ := by
  unfold packed.products.tailed_products_loop0_loop0
  refine Check.span_loop _ (fun i (v : secret.Secret (alloc.vec.Vec field.Kp)) =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from v).val n fun j => if j < i then P0 j + zZ ^ c.val * Q j else P0 j)
    _ _ _ _ (Nat.zero_le _) (h0.congr fun j _ => by simp) ?_ ?_
  · rintro i it it' v - hlt e1 hv
    have hi : i.val < n := by omega
    simp only [packed.products.tailed_products_loop0_loop0.body, e1, bind_tc_ok,
      secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with tab_vec_usize v i hv hi as ⟨f, hf⟩
    step with tab_vec_usize part i hp hi as ⟨f1, hf1⟩
    step with times_z_spec hf1 c as ⟨f2, hf2⟩
    step with kp_add_spec f f2 hf.1 hf2.1 as ⟨f3, hf3, ef3⟩
    step as ⟨old, back, eold, eback⟩
    refine ⟨back f3, rfl, ?_⟩
    rw [eback, alloc.vec.Vec.set_val_eq]
    refine hv.set ⟨hf3, ?_⟩ fun j _ hj => ?_
    · rw [ef3, hf.2, hf2.2, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
    · by_cases h : j < i.val
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
  · rintro it it' v e1 hv
    simp only [packed.products.tailed_products_loop0_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.congr fun j hj => by rw [if_pos (by omega)]⟩
def narrowD (D : Check.Dim) (m : ℕ) (h0 : 0 < m) (hm : m ≤ D.k2) : Check.Dim :=
  ⟨D.k1, m, D.pow, h0, hm.trans D.big2, (Nat.mul_le_mul_left _ hm).trans D.room⟩

theorem narrowD_second (D : Check.Dim) (m : ℕ) (h0 : 0 < m) (hm : m ≤ D.k2) :
    (narrowD D m h0 hm).second = narrow D.second m := rfl

def tailedH (D : Check.Dim) (X : ℕ → MoulinMajority.Check.Kp) (ys : ℕ → Moulin.Fp) (a m : ℕ) (T : ℕ → MoulinMajority.Check.Kp) (e : ℕ) : MoulinMajority.Check.Kp :=
  D.second.H ⟨X, fun p => algebraMap Moulin.Fp MoulinMajority.Check.Kp (ys p) + tailAt a m T p, 0⟩ (algebraMap Moulin.Fp MoulinMajority.Check.Kp (D.second.at (e + 1)))

variable [X : MoulinMajority.Rust.Ext]

theorem tailed_products_spec (laws : ring.HeldLaws X) (D : Check.Dim) (k1 : Usize) (hk : k1.val = D.k1)
    {x : Slice field.Kp} {y : Slice field.Fp} {XS : ℕ → MoulinMajority.Check.Kp} {ys : ℕ → Moulin.Fp}
    (hx : Check.Tab Check.Is4 x.val (D.k1 * D.k2) XS) (hy : Check.Tab Check.IsP y.val (D.k1 * D.k2) ys)
    {a : Usize} {tail : Slice field.Kp} {m : ℕ} {T : ℕ → MoulinMajority.Check.Kp} (ht : Check.Tab Check.Is4 tail.val m T)
    (hm : m ≤ D.k2) (hat : a.val + m ≤ D.k1 * D.k2) :
    packed.products.tailed_products k1 x y a tail ⦃ r =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from r).val (2 * D.k1 - 2) (tailedH D XS ys a.val m T) ⦄ := by
  have hxl := hx.len; have hyl := hy.len; have htl := ht.len
  obtain ⟨b0, b1, b2, b3, b4⟩ := D.bounds
  have hbig := Audit.usize_big
  unfold packed.products.tailed_products
  step as ⟨k2U, ek2⟩
  have hk2 : k2U.val = D.k2 := by rw [ek2, hk]; simp only [Slice.len_val, hxl]; exact Nat.mul_div_cancel_left _ b0
  have hle1 : tail.len ≤ k2U := (UScalar.le_equiv _ _).2 (by simp [htl, hk2, hm])
  simp only [massert, hle1, if_true, bind_tc_ok]
  step as ⟨i3, ei3⟩
  have hle2 : i3 ≤ x.len := (UScalar.le_equiv _ _).2 (by simp [ei3, htl, hxl]; omega)
  simp only [hle2, if_true, bind_tc_ok]
  have heq : y.len = x.len := UScalar.eq_of_val_eq (by simp [hxl, hyl])
  simp only [heq, if_true, bind_tc_ok]
  have hfirst : D.second.first = 0 := rfl
  obtain ⟨p0, ep0, hp0⟩ := spec_imp_exists (Check.first_products_specD laws k1 hk
    (c := ⟨XS, fun p => algebraMap Moulin.Fp MoulinMajority.Check.Kp (ys p), 0⟩) hx hy (fun n _ => rfl))
  simp only [ep0, bind_tc_ok, hfirst, Nat.not_lt_zero, if_false] at hp0 ⊢
  step as ⟨b, eb⟩
  have hpt : ∀ e : ℕ, algebraMap Moulin.Fp MoulinMajority.Check.Kp (D.second.at (e + 1)) = algebraMap Moulin.Fp MoulinMajority.Check.Kp (D.second.at (e + 1)) := fun _ => rfl
  split_ifs with hb
  · have hm0 : m = 0 := by rw [hb] at eb; simpa [htl] using eb
    refine (spec_ok _).2 (hp0.congr fun e _ => ?_)
    unfold tailedH
    congr 2
    funext p; simp [tailAt, hm0]
  · have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exfalso; apply hb; rw [eb]; simp [htl, h]
      · exact h
    have hroom : D.k1 * D.k2 < 2 ^ 31 := by omega
    step with tail_columns_spec k2U a tail.len (by omega) (by simp [htl]; omega) as ⟨cols, hcols⟩
    simp only [Slice.len_val, htl, hk2] at hcols
    unfold packed.products.tailed_products_loop0
    let Hn : ℕ → ℕ → MoulinMajority.Check.Kp := fun c e => if h : c < 8 then (narrow D.second m).H (narrowClaim D.k2 a.val m XS T ⟨c, h⟩)
      (algebraMap Moulin.Fp MoulinMajority.Check.Kp (D.second.at (e + 1))) else 0
    refine Check.span_loop _ (fun j (v : secret.Secret (alloc.vec.Vec field.Kp)) =>
        Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from v).val (2 * D.k1 - 2) fun e =>
          D.second.H ⟨XS, fun p => algebraMap Moulin.Fp MoulinMajority.Check.Kp (ys p), 0⟩ (algebraMap Moulin.Fp MoulinMajority.Check.Kp (D.second.at (e + 1))) +
            ∑ c ∈ range j, zZ ^ c * Hn c e) _ _ _ _ (Nat.zero_le _) (hp0.congr fun e _ => by simp) ?_ ?_
    · rintro c it it' v - hlt e1 hv
      have hcc : c.val < 8 := by simpa using hlt
      simp only [packed.products.tailed_products_loop0.body, e1, bind_tc_ok]
      step with sub_lists_spec (k1U := k1) (c := c) (columns := alloc.vec.Vec.deref cols)
        hk b0 hx (by simpa [alloc.vec.Vec.deref] using hcols) ht hcc (by omega) hat hm hroom as ⟨xs, ys', hxs, hys⟩
      simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref]
      obtain ⟨part, epart, hpart⟩ := spec_imp_exists (Check.first_products_specD (D := narrowD D m hm0 hm) laws k1 hk
        (c := narrowClaim D.k2 a.val m XS T ⟨c.val, hcc⟩) (Check.Tab.deref hxs) (Check.Tab.deref hys) (fun n _ => rfl))
      simp only [epart, bind_tc_ok]
      have hpl : (show alloc.vec.Vec field.Kp from v).val.length = 2 * D.k1 - 2 := hv.len
      have hpart' : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from part).val (2 * D.k1 - 2) fun e => Hn c.val e := by
        have h2 : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from part).val (2 * D.k1 - 2) fun e =>
            (narrowD D m hm0 hm).second.H (narrowClaim D.k2 a.val m XS T ⟨c.val, hcc⟩)
              (algebraMap Moulin.Fp MoulinMajority.Check.Kp ((narrowD D m hm0 hm).second.at (if e < (narrowD D m hm0 hm).second.first then e else e + 1))) :=
          hpart
        refine h2.congr fun e _ => ?_
        simp only [Hn, dif_pos hcc, narrowD_second]
        rfl
      obtain ⟨v1, ev1, hv1⟩ := spec_imp_exists (add_part_loop (c := c) (part := part) hpart' hv (e := alloc.vec.Vec.len v)
        (by simp [hpl]))
      simp only [ev1, bind_tc_ok]
      refine ⟨v1, rfl, hv1.congr fun e _ => ?_⟩
      rw [sum_range_succ, add_assoc]
    · rintro it it' v e1 hv
      simp only [packed.products.tailed_products_loop0.body, e1, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hv.congr fun e _ => ?_⟩
      unfold tailedH
      have hsplit : (fun p => algebraMap Moulin.Fp MoulinMajority.Check.Kp (ys p) + tailAt a.val m T p) = (fun p => algebraMap Moulin.Fp MoulinMajority.Check.Kp (ys p)) + tailAt a.val m T := rfl
      rw [hsplit, H_add_y, tail_H D.second D.pos2 XS T a.val m hat]
      simp only [Hn, show ((8#usize : Usize).val) = 8 from rfl, Fin.sum_univ_eight, sum_range_succ, sum_range_zero, zero_add]
      simp
      rfl
end Refine.MoulinMajorityFull.Packed
