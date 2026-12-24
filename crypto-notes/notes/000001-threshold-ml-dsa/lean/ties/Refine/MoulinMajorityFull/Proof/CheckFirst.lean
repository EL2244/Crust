import Refine.MoulinMajorityFull.Proof.CheckLong
import Refine.MoulinMajorityFull.Proof.CheckOdd
open Moulin MoulinMajority moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable [X : MoulinMajority.Rust.Ext] {P : Plan}

theorem first_products_spec (laws : ring.HeldLaws X) (hP : Sized P) (k1 : Usize) (hk : k1.val = P.k1) {c : Pairs}
    {x : Slice Kp} {y : Slice field.Fp} {ys : ℕ → Moulin.Fp} (hx : Tab Is4 x.val (P.k1 * P.k2) c.x)
    (hy : Tab IsP y.val (P.k1 * P.k2) ys) (hc : ∀ n < P.k1 * P.k2, c.y n = algebraMap Moulin.Fp E4 (ys n)) :
    check.first_products k1 x y ⦃ r => Tab Is4 r.val (2 * P.k1 - 2) fun m =>
      P.second.H c (algebraMap Moulin.Fp E4 (P.second.at (if m < P.second.first then m else m + 1))) ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := hP.bounds
  have := hx.len; have := hy.len
  have big : 2 ^ 32 - 1 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac
  let H (m : ℕ) : E4 := P.second.H c (algebraMap Moulin.Fp E4 (P.second.at (m + 1)))
  suffices check.first_products k1 x y ⦃ r => Tab Is4 r.val (2 * P.k1 - 2) H ⦄ from this
  unfold check.first_products
  step as ⟨k2, e2⟩
  have e2 : k2.val = P.k2 := by simp [*]
  refine spec_bind (odd_products_spec laws hP k1 hk hx hy) fun odd ho => ?_
  step as ⟨i1, e1⟩
  step as ⟨i2, _⟩
  step as ⟨v0, e0⟩
  refine spec_bind (Pₘ := fun r => Tab Is4 r.val (P.k1 - 1) H) ?_ fun v1 h1 => ?_
  · unfold check.first_products_loop0
    refine span_loop _ (fun j (s : alloc.vec.Vec Kp) => Tab Is4 s.val (j - 1) H) _ _ _ _ (by simp; omega)
      (e0 ▸ Tab.nil _) ?_ ?_
    · intro i it it' s h1 hi e h
      have h1 : 1 ≤ i.val := h1
      have := h.len
      have hb : P.k2 * i.val + P.k2 ≤ P.k1 * P.k2 := by nlinarith
      simp only [check.first_products_loop0.body, e, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨a', ea'⟩
      step as ⟨b, eb⟩
      step as ⟨x1, ex, _⟩
      step as ⟨d, ed⟩
      step as ⟨y1, ey, _⟩
      rw [e2] at ea ea' eb ed
      refine spec_bind (weighted_spec (ex ▸ hx.slice (a := a.val) (b := b.val) (by omega)) (ey ▸ hy.drop d.val) (by omega) (by omega))
        fun f hf => ?_
      step as ⟨r, er⟩
      refine ⟨r, rfl, ?_⟩
      rw [er, show i.val + 1 - 1 = i.val - 1 + 1 by omega]
      refine h.push ?_
      simp only [H]
      rw [show i.val - 1 + 1 = i.val by omega, second_low P hc (by omega), mul_comm i.val]
      rwa [show b.val - a.val = P.k2 by omega, ea, ed] at hf
    · intro it it' s e h
      simp only [check.first_products_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
  step as ⟨i3, e3⟩
  unfold check.first_products_loop1
  refine span_loop _ (fun j (s : alloc.vec.Vec Kp) => Tab Is4 s.val (P.k1 - 1 + j) H) _ _ _ _ (by simp) h1 ?_ ?_
  · intro i it it' s _ hi e h
    have := h.len
    simp only [check.first_products_loop1.body, e, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (tab_vec _ _ ho (by omega)) fun row hr => ?_
    have hr : RowIs 1 row (part (H (P.k1 - 1 + i.val))) := Tab.congr hr fun u hu => by
      have : P.second.at (P.k1 - 1 + i.val + 1) = root P.k1 ^ (2 * i.val + 1) := by
        simp only [Plan.second, root]
        rw [if_neg (by omega), show P.k1 - 1 + i.val + 1 - P.k1 = i.val by omega]
      simp only [H]
      rw [this, part_fin _ ⟨u, hu⟩, second_high P hc]
      simp only [oddAt, ← part_fin]
    refine spec_bind (residues_spec hr) fun _ b => ?_
    step as ⟨r, er⟩
    exact ⟨r, rfl, er ▸ h.push b⟩
  · intro it it' s e h
    simp only [check.first_products_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show P.k1 - 1 + i3.val = 2 * P.k1 - 2 by omega] at h⟩
end Refine.MoulinMajorityFull.Check
