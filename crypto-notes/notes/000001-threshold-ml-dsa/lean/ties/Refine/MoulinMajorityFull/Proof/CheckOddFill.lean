import Refine.MoulinMajorityFull.Proof.CheckField
import Rust.MoulinMajorityFull.Funs.EngineCheck
open Moulin moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)

theorem columns_val : check.COLUMNS.val = 8 := by unfold check.COLUMNS; rfl
@[step] theorem held_spec {a : U64} {u : Moulin.Fp} (ha : IsP a u) : check.held a ⦃ r => Near 2 r u ⦄ := by
  have h : a.val < 16476570255361 := ha.1
  unfold check.held
  step as ⟨i, e⟩
  subst e
  step as ⟨j, e⟩
  have e : j.val = i.val := by
    rw [e, UScalar.hcast_val_eq, Int.bmod_eq_of_le] <;> simp <;> omega
  refine spec_mono (held_of (k := 2) j (by rw [e, abs_of_nonneg (by omega)]; push_cast; omega) (by omega)) fun r hr => ?_
  rwa [e, Int.cast_natCast, show (i.val : Moulin.Fp) = u from ha.2] at hr

theorem fill_y_spec (row : check.Row 8#usize) {piece : Slice field.Fp} {m : ℕ} {g : ℕ → Moulin.Fp} (hp : Tab IsP piece.val m g) :
    check.fill_y row piece ⦃ r => RowIs 2 r fun c => if c < m then g c else 0 ⦄ := by
  have hc := columns_val
  unfold check.fill_y check.fill_y_loop
  refine span_loop _ (fun i (r : check.Row 8#usize) => Upto (Near 2) r.held.val 8 i fun c => if c < m then g c else 0) _ _ _ _
    (by simp) (Upto.zero (by simp)) ?_ ?_
  · intro i it it' s _ hi e h
    have := hp.1
    simp only [check.fill_y_loop.body, e, bind_tc_ok]
    have k : (if i < piece.len then piece.index_usize i else ok field.Fp.ZERO) ⦃ f => IsP f (if i.val < m then g i.val else 0) ⦄ := by
      split
      · rw [if_pos (by scalar_tac)]; exact tab_slice _ _ hp (by scalar_tac)
      · rw [if_neg (by scalar_tac), spec_ok]; exact isP_zero
    refine spec_bind k fun f hf => ?_
    step as ⟨x, hx⟩
    step as ⟨a, ha⟩
    exact ⟨_, rfl, by simpa [ha] using h.set rfl hx⟩
  · intro it it' s e h
    simp only [check.fill_y_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, (hc ▸ h).tab⟩

theorem is4_repeat : Is4 (Array.repeat 8#usize field.Fp.ZERO) 0 :=
  is4_iff.2 (Tab.replicate (n := 8) fun i hi => by
    rw [show part 0 i = 0 by simp [part, Engine.nth]]; exact isP_zero)
theorem fill_x_spec (row : check.Row 64#usize) {piece : Slice Kp} {m : ℕ} {g : ℕ → E4} (hp : Tab Is4 piece.val m g) :
    check.fill_x row piece ⦃ r => RowIs 2 r fun c => part (if c / 8 < m then g (c / 8) else 0) (c % 8) ⦄ := by
  have hc := columns_val
  unfold check.fill_x check.fill_x_loop0
  refine span_loop _ (fun i (r : check.Row 64#usize) => Upto (Near 2) r.held.val 64 (8 * i)
    fun c => part (if c / 8 < m then g (c / 8) else 0) (c % 8)) _ _ _ _ (by simp) (Upto.zero (by simp)) ?_ ?_
  · intro i it it' s _ hi e h
    have := hp.1
    simp only [check.fill_x_loop0.body, e, bind_tc_ok]
    have k : (if i < piece.len then piece.index_usize i else ok (Array.repeat 8#usize field.Fp.ZERO))
        ⦃ f => Is4 f (if i.val < m then g i.val else 0) ⦄ := by
      split
      · rw [if_pos (by scalar_tac)]; exact tab_slice _ _ hp (by scalar_tac)
      · rw [if_neg (by scalar_tac), spec_ok]; exact is4_repeat
    refine spec_bind k fun f hf => ?_
    have hf := is4_iff.1 hf
    refine spec_bind (Pₘ := fun r : check.Row 64#usize => Upto (Near 2) r.held.val 64 (8 * i.val + 8)
      fun c => part (if c / 8 < m then g (c / 8) else 0) (c % 8)) ?_ fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    unfold check.fill_x_loop0_loop0
    refine span_loop _ (fun u (r : check.Row 64#usize) => Upto (Near 2) r.held.val 64 (8 * i.val + u)
      fun c => part (if c / 8 < m then g (c / 8) else 0) (c % 8)) _ _ _ _ (by simp) h ?_ ?_
    · intro u jt jt' r _ hu e hr
      have hu : u.val < 8 := hu
      simp only [check.fill_x_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (tab_array f _ hf hu) fun f0 h0 => ?_
      step as ⟨x0, hx0⟩; step as ⟨j0, d0⟩; step as ⟨i0, e0⟩; step as ⟨a0, ha0⟩
      refine ⟨_, rfl, ?_⟩
      simp only [ha0, Array.set_val_eq]
      refine hr.set (by omega) ?_
      rwa [show (8 * i.val + u.val) / 8 = i.val by omega, show (8 * i.val + u.val) % 8 = u.val by omega]
    · intro jt jt' r e hr
      simp only [check.fill_x_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, hr⟩
  · intro it it' s e h
    simp only [check.fill_x_loop0.body, e, bind_tc_ok]
    rw [hc] at h
    exact ⟨_, rfl, h.tab⟩

def entry {V : Type} [Zero V] (k2 : ℕ) (v : ℕ → V) (j n : ℕ) : V := if n < k2 then v (j * k2 + n) else 0
variable {k1 k2 : ℕ}
theorem piece_le {j : ℕ} (hj : j < k1) : k2 * j + k2 ≤ k1 * k2 := by nlinarith
theorem gather_y_spec (rows : Slice (check.Row 8#usize)) {y : Slice field.Fp} {ys : ℕ → Moulin.Fp} (first : Usize) (h0 : 0 < k1)
    (hr : rows.val.length = k1) (hy : Tab IsP y.val (k1 * k2) ys) (hf : first.val ≤ k2) :
    check.gather_y rows y first ⦃ r => Tab (RowIs 2) r.val k1 fun j c => entry k2 ys j (first.val + c) ⦄ := by
  have := hy.1
  unfold check.gather_y check.gather_y_loop
  step as ⟨q, hq⟩
  have hq : q.val = k2 := by rw [hq]; simp only [Slice.len_val, Slice.length, hr, this]; exact Nat.mul_div_cancel_left _ h0
  refine span_loop _ (fun i (r : Slice (check.Row 8#usize)) => Upto (RowIs 2) r.val k1 i
    fun j c => entry k2 ys j (first.val + c)) _ _ _ _ (by simp) (Upto.zero hr) ?_ ?_
  · intro i it it' s _ hi e h
    have hi : i.val < k1 := by scalar_tac
    have hb := piece_le (k2 := k2) hi
    have := h.1
    rw [← hq] at hb
    simp only [check.gather_y_loop.body, e, bind_tc_ok]
    step as ⟨r, back, _, hback⟩; step as ⟨a, ha⟩; step as ⟨b, hb'⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨p, hp, _⟩
    have hp : Tab IsP p.val (d.val - b.val) fun n => ys (b.val + n) := hp ▸ hy.slice (by rw [← hq]; omega)
    refine spec_bind (fill_y_spec r hp) fun r1 h1 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [hback, Slice.set_val_eq]
    refine h.set rfl (Tab.congr h1 fun n _ => ?_)
    unfold entry
    exact if_congr (by omega) (by congr 1; rw [hb', ha, hq]; ring) rfl
  · intro it it' s e h
    simp only [check.gather_y_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, Upto.tab (by simpa [hr] using h)⟩
theorem gather_x_spec (rows : Slice (check.Row 64#usize)) {x : Slice Kp} {xs : ℕ → E4} (first : Usize) (h0 : 0 < k1)
    (hr : rows.val.length = k1) (hy : Tab Is4 x.val (k1 * k2) xs) (hf : first.val ≤ k2) :
    check.gather_x rows x first ⦃ r => Tab (RowIs 2) r.val k1 fun j c => part (entry k2 xs j (first.val + c / 8)) (c % 8) ⦄ := by
  have := hy.1
  unfold check.gather_x check.gather_x_loop
  step as ⟨q, hq⟩
  have hq : q.val = k2 := by rw [hq]; simp only [Slice.len_val, Slice.length, hr, this]; exact Nat.mul_div_cancel_left _ h0
  refine span_loop _ (fun i (r : Slice (check.Row 64#usize)) => Upto (RowIs 2) r.val k1 i
    fun j c => part (entry k2 xs j (first.val + c / 8)) (c % 8)) _ _ _ _ (by simp) (Upto.zero hr) ?_ ?_
  · intro i it it' s _ hi e h
    have hi : i.val < k1 := by scalar_tac
    have hb := piece_le (k2 := k2) hi
    have := h.1
    rw [← hq] at hb
    simp only [check.gather_x_loop.body, e, bind_tc_ok]
    step as ⟨r, back, _, hback⟩; step as ⟨a, ha⟩; step as ⟨b, hb'⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩; step as ⟨p, hp, _⟩
    have hp : Tab Is4 p.val (d.val - b.val) fun n => xs (b.val + n) := hp ▸ hy.slice (by rw [← hq]; omega)
    refine spec_bind (fill_x_spec r hp) fun r1 h1 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [hback, Slice.set_val_eq]
    refine h.set rfl (Tab.congr h1 fun n _ => ?_)
    unfold entry
    exact congrArg (part · _) (if_congr (by omega) (by congr 1; rw [hb', ha, hq]; ring) rfl)
  · intro it it' s e h
    simp only [check.gather_x_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, Upto.tab (by simpa [hr] using h)⟩
end Refine.MoulinMajorityFull.Check
