import Refine.MoulinMajorityFull.Proof.KeyOpenTzSlots
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof

def accRow (f e g : ℕ → Fp) (j c n : ℕ) (x : ℕ) : Fp :=
  if 256 * j ≤ x ∧ x < 256 * j + n then f x + e (x - 256 * j) * g (256 * c + (x - 256 * j)) else f x

theorem acc_loop_spec (s1 tz entry : alloc.vec.Vec field.Fp) (j c : Usize) {f e g : ℕ → Fp} (ht : Fps tz.val 1536 f)
    (he : Fps entry.val 256 e) (hs : Fps s1.val 1280 g) (hj : j.val < 6) (hc : c.val < 5) :
    key.tz_points_loop0_loop0_loop0 ⟨0#usize, 256#usize⟩ s1 tz j c entry ⦃ r => Fps r.val 1536 (accRow f e g j.val c.val 256) ⦄ := by
  unfold key.tz_points_loop0_loop0_loop0
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => Fps s.val 1536 (accRow f e g j.val c.val k)) _ _ _ _
    (by simp) (ht.congr fun x _ => by simp [accRow]) ?_ ?_
  · intro i it it' s hi e' hs'
    have hi' : i.val < 256 := by simpa using hi
    unfold key.tz_points_loop0_loop0_loop0.body
    simp only [e', bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have li2 : i2.val < s.val.length := by rw [hs'.1, h2, h1]; omega
    step as ⟨x, hx⟩
    have fx : Fp1 x (f i2.val) := by
      have := hs'.get li2
      rw [← hx] at this
      simpa [accRow, h2, h1] using this
    step as ⟨y, hy⟩
    have fy : Fp1 y (e i.val) := by rw [hy]; exact he.get (by rw [he.1]; exact hi')
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨z, hz⟩
    have fz : Fp1 z (g (256 * c.val + i.val)) := by
      rw [hz]; have := hs.get (i := i4.val) (by rw [hs.1, h4, h3]; omega)
      convert this using 2; rw [h4, h3]
    step with Circ.mul_spec y z _ _ fy fz as ⟨p, hp⟩
    step with Circ.add_spec x p _ _ fx hp as ⟨u, hu⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨w, back, hw, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, show (s.set i6 u).val = s.val.set i6.val u by simp]
    refine (hs'.set i6.val hu).congr fun x hx => ?_
    simp only [accRow, h6, h5, h2, h1]
    by_cases xe : x = 256 * j.val + i.val
    · subst xe; simp
    · rw [if_neg xe]
      by_cases r1 : 256 * j.val ≤ x ∧ x < 256 * j.val + i.val
      · rw [if_pos r1, if_pos ⟨r1.1, by omega⟩]
      · rw [if_neg r1, if_neg (by omega)]
  · intro it it' s e' h
    unfold key.tz_points_loop0_loop0_loop0.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa using h⟩

def slotA (A : Mat) (j : Fin 6) (c : Fin 5) (k : ℕ) : Fp := ntt (fun i : Fin 256 => centredAt A j c i) (.ofNat 256 k)

def sumRow (A : Mat) (f g : ℕ → Fp) (j : Fin 6) (n : ℕ) (x : ℕ) : Fp :=
  if 256 * j.val ≤ x ∧ x < 256 * j.val + 256 then
    f x + ∑ c ∈ Finset.range n, (if h : c < 5 then slotA A j ⟨c, h⟩ (x - 256 * j.val) else 0) * g (256 * c + (x - 256 * j.val))
  else f x

theorem acc_row_spec {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} (h : MatrixIs m rho A)
    (s1 tz : alloc.vec.Vec field.Fp) (j t : Usize) (j' : Fin 6) (hj : j.val = j') (ht5 : t.val = 5) {f g : ℕ → Fp}
    (ht : Fps tz.val 1536 f) (hs : Fps s1.val 1280 g) :
    key.tz_points_loop0_loop0 ⟨0#usize, t⟩ m s1 tz j ⦃ r => Fps r.val 1536 (sumRow A f g j' 5) ⦄ := by
  unfold key.tz_points_loop0_loop0
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => Fps s.val 1536 (sumRow A f g j' k)) _ _ _ _
    (by simp) (ht.congr fun x _ => by simp [sumRow]) ?_ ?_
  · intro c it it' s hc e' hs'
    have hc' : c.val < 5 := by rw [← ht5]; exact hc
    unfold key.tz_points_loop0_loop0.body
    simp only [e', bind_tc_ok]
    step with column_spec h j c j' ⟨c.val, hc'⟩ hj rfl as ⟨en, hen⟩
    step with acc_loop_spec s1 s en j c hs' hen hs (by omega) hc' as ⟨r, hr⟩
    refine ⟨r, rfl, hr.congr fun x hx => ?_⟩
    simp only [accRow, sumRow, slotA]
    rw [hj]
    by_cases r1 : 256 * j'.val ≤ x ∧ x < 256 * j'.val + 256
    · rw [if_pos r1, if_pos r1, if_pos r1, Finset.sum_range_succ, dif_pos hc', add_assoc]
    · rw [if_neg r1, if_neg r1, if_neg r1]
  · intro it it' s e' h
    unfold key.tz_points_loop0_loop0.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by rwa [ht5] at h⟩

end Refine.MoulinMajorityFull
