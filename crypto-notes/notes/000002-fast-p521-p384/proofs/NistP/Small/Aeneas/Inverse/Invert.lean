import NistP.Small.Aeneas.Inverse.Facts
/-! # inverse -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.Inversion Inverse
set_option exponentiation.threshold 700

/-- Ends for all words; 2^scale/x for x < m, and 0 for 0. -/
@[step] theorem inverse_spec (x : Nine) (s : Slice U64) (count passes : Usize) (pub : Bool) (hs : 40 ≤ s.length) (h0 : 0 < count.val) (h : count.val ≤ 9) :
    modulus.inverse x s count passes pub ⦃ r => ∀ m scale, (m, scale, count.val, passes.val) ∈ moduli → Slots m scale count.val (nl s.val) → num x.val < m →
      num r.val = ((2 : ZMod m) ^ scale * (num x.val : ZMod m)⁻¹).val ⦄ := by
  have ten : machine.SLOT.val = 10 := by simp [machine.SLOT]
  have ten' : modulus.LIMBS.val = 10 := by simp [modulus.LIMBS, ten]
  unfold modulus.inverse modulus.NEGATED modulus.START
  step*
  step with passes_spec as ⟨f1, d1, P⟩
  step*
  step with update_spec as ⟨d2, e2, keep, U⟩
  step with leave_spec as ⟨z1, Z⟩
  step as ⟨a5, a5_post⟩
  refine spec_mono (reduce_spec _ _) fun r r_post m scale mem ⟨s0, s1, s2, s3, s4⟩ hx => ?_
  obtain ⟨hp, ⟨n2, -, p30, odd, sm, big⟩, ⟨b, hb⟩, neg, -⟩ := good mem
  obtain ⟨n, hn⟩ : ∃ n, count.val = n + 1 := ⟨count.val - 1, by omega⟩
  simp only [hn, Nat.add_sub_cancel] at *
  have slot {a : Nine} {i : ℕ} (e : a.val = (s.val.drop i).take 9) : nl a.val = ((nl s.val).drop i).take 9 := by simp [e, nl]
  have lt {v : ℕ} (h : v ≤ m) : Has (n + 1) (plain (limbs60 v)) v := plain_limbs (by omega) (by rw [Nat.mul_succ, Nat.pow_add]; omega)
  have sm' : 32 * (m : ℤ) < 2 ^ (60 * n) * 2 ^ 60 := by exact_mod_cast sm
  have mp := hp.pos
  have F : Fit m n s := ⟨by omega, by omega, by omega, sm', (lt le_rfl).congr fun i hi => by
      rw [sv_plain, ← s2, plain, plain]; congr 2; simp [nl, show i < 9 by omega],
    by rw [show s.val[9]!.val = (nl s.val).getD 9 0 by simp [nl, List.getElem?_eq_getElem (show 9 < s.val.length by scalar_tac)]]; exact_mod_cast Nat.dvd_of_mod_eq_zero s1⟩
  have c1 := Nat.mod_lt (2 ^ (scale + 6)) mp
  obtain ⟨i, hi, ⟨D, lf, ld, td, sd, z, top⟩, fin⟩ := P m (num x.val) (2 ^ (scale + 6) % m : ℕ) n rfl p30 F (by omega) (by omega)
    ⟨0, neg.congr fun l hl => by rw [f_post l (by omega), slot a_post, i_post, ten, s3]; rfl,
      (has_zero _).congr fun l hl => sv_repeat veil l (by omega), by simp [Tracks, start, run], by simp, fun _ => dvd_zero _, fun l hl _ => sv_repeat veil l hl⟩
    ⟨_, (lt hx.le).congr fun l hl => by rw [g_post l (by omega), a1_post], (lt c1.le).congr fun l hl => by rw [e_post l (by omega), slot a2_post, i1_post, ten, s4],
      by simp [Tracks, start, run, mul_comm], by rw [abs_le]; simp only [Nat.cast_zero]; omega, rfl⟩
  obtain ⟨t, ht, et, sign⟩ := Inv.sign_word (f := i3.bv)
  have e6 : i6.bv = word (t * 2 ^ 54) := by rw [← et]; simp [i6_post1, i5_post, i4_post1]
  have e7 : i7.bv = word (2 ^ 59) := i7_post1.trans (by decide)
  have sd' : |D| ≤ 31 * m := sd.trans (mul_le_mul_of_nonneg_right (by omega) (by omega))
  obtain ⟨⟨D1, _, j, ld', -, hj, rfl, er⟩, -⟩ := U ⟨t * 2 ^ 54, 2 ^ 59, 0, 0⟩ D m m (by simp only [wl, Array.make_val, List.map, e6, e7]; rfl)
    (by rcases ht with rfl | rfl <;> simp [Mat.RowsLe]) ld ((lt le_rfl).congr fun l hl => by rw [a4_post l (by omega), slot a3_post, ten', s2]) (by omega) (by rw [abs_le]; omega)
    F.limbs (by omega) (by omega) F.inv
  simp only [add_zero] at er
  rw [abs_le] at sd'
  have : 0 ≤ j * m ∧ j * m ≤ 2 ^ 60 * m := by constructor <;> nlinarith
  have d0 : 0 ≤ D1 ∧ D1 < 2 * m := by rcases ht with rfl | rfl <;> constructor <;> linarith
  have top' (l) (hl : l < 9) (h : n < l) : sv veil d2.val l = 0 := by rw [← top l hl h, sv, sv, keep l h]
  have ez : (num z1.val : ℤ) = D1 := by
    rw [Z fun l hl => if c : l < n + 1 then ld'.unsigned d0.1 (by omega) l c else by rw [top' l hl (by omega)]; omega, ← ld'.2]
    have (k) (hk : n + 1 + k ≤ 9) : Cert.Inv.num 60 (sv veil d2.val) 0 (n + 1 + k) = Cert.Inv.num 60 (sv veil d2.val) 0 (n + 1) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← Nat.add_assoc, Cert.Inv.num, ih (by omega), top' _ (by omega) (by omega)]; simp
    simpa [show n + 1 + (8 - n) = 9 by omega] using this (8 - n) (by omega)
  have em : num a5.val = m := num_digits _ _ (by simp; omega) (by rw [slot a5_post]; simpa using s0)
  refine finish hp odd hx hb fin td z (fun a ha e => sign a ha (e ▸ low_word lf (by simp_lists; simp [*]))) (by rw [r_post, em]; split <;> omega) (odd_dvd_of_dvd_pow_mul (by omega) 54 ?_)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (num r.val : ℤ) = D1 - k * m := by rw [r_post, em]; split; exacts [⟨0, by omega⟩, ⟨1, by omega⟩]
  exact ⟨2 ^ 59 + j - 2 ^ 60 * k, by rw [hk]; linear_combination er⟩


end NistP.Small.Aeneas
