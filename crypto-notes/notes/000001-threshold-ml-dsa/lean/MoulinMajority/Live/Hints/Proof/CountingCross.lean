import MoulinMajority.Live.Hints.Plan
import MoulinMajority.Proof.Correct.Arithmetic
/-! # A hint needs a crossing -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof MoulinMajority.Correct Classical Shared.Games
open scoped ENNReal

theorem slip_le (a : Fq) : |slip a| ≤ 256 := by
  have h1 : 2 * q * ((2 ^ 15 * a.val + q) / (2 * q)) ≤ 2 ^ 15 * a.val + q := Nat.mul_div_le ..
  have h2 : 2 ^ 15 * a.val ≤ 2 * q * ((2 ^ 15 * a.val + q) / (2 * q)) + q := by simp only [q]; omega
  unfold slip θ
  generalize (2 ^ 15 * a.val + q) / (2 * q) = p at *
  have h1' : (2 * q * p : ℝ) ≤ 2 ^ 15 * a.val + q := by exact_mod_cast h1
  have h2' : (2 ^ 15 * a.val : ℝ) ≤ 2 * q * p + q := by exact_mod_cast h2
  have hq : (q : ℝ) = 8380417 := by norm_num [q]
  rw [hq] at h1' h2' ⊢
  rw [abs_le]; constructor <;> linarith

theorem high_of_near {v : Fq} {w : ZMod 16} {e : ℤ} (hr : v = 523776 * (w.val : Fq) + e) (e0 : -261887 ≤ e) (e1 : e ≤ 261888) :
    useHint false v = w := by
  have hw : w.val < 16 := ZMod.val_lt w
  have hv : (v.val : ℤ) = 523776 * w.val + e ∨ (v.val : ℤ) = 523776 * w.val + e + 8380417 := by
    by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
    · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
    · refine .inr (val_of_int ?_ (by omega) (by omega))
      push_cast; rw [Correct.q_zero, add_zero]; exact hr
  have hlt : (v.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt v
  have cast : ∀ j : ℤ, (j : ZMod 16) = w ↔ j % 16 = w.val := fun j => by
    rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl
  (rewrite [useHint_fun]; beta_reduce; rewrite [decompose_fun]; beta_reduce; unfold modpm)
  simp only [q, Bool.false_eq_true, if_false, Nat.cast_ofNat]
  split_ifs <;> rw [cast] <;> simp only at * <;> omega

theorem near_of {x y z pa pb pc : ℕ} {g : ℤ} (h1 : 2 * q * pa ≤ 2 ^ 15 * x + q) (h2 : 2 ^ 15 * x ≤ 2 * q * pa + q)
    (lo : 16384 * (g - y - z) + 8380417 * ((pb : ℤ) + pc) < 8380417 * (((pa + pb + pc + 512) % 1024 : ℕ) : ℤ) - 259 * 16384)
    (hi : -(16384 * (g - y - z) + 8380417 * ((pb : ℤ) + pc)) < 8380417 * (1024 - (((pa + pb + pc + 512) % 1024 : ℕ) : ℤ)) - 259 * 16384) :
    let e : ℤ := (x + y + z : ℕ) - q * ((pa + pb + pc + 512) / 16384 : ℕ) - 523776 * ((pa + pb + pc + 512) % 16384 / 1024 : ℕ) - g
    (-261887 ≤ e ∧ e ≤ 261888) := by
  have split : pa + pb + pc + 512 = 16384 * ((pa + pb + pc + 512) / 16384) + 1024 * ((pa + pb + pc + 512) % 16384 / 1024) +
      (pa + pb + pc + 512) % 1024 := by omega
  have w : (pa + pb + pc + 512) % 16384 / 1024 ≤ 15 := by omega
  generalize (pa + pb + pc + 512) / 16384 = m at *
  generalize (pa + pb + pc + 512) % 16384 / 1024 = w' at *
  generalize (pa + pb + pc + 512) % 1024 = r at *
  have hq : (q : ℤ) = 8380417 := rfl
  have split' : (pa : ℤ) + pb + pc + 512 = 16384 * m + 1024 * w' + r := by exact_mod_cast split
  have a : (w' : ℤ) ≤ 15 := by exact_mod_cast w
  have a0 : (0 : ℤ) ≤ w' := Nat.cast_nonneg _
  have h1' : 2 * (q : ℤ) * pa ≤ 2 ^ 15 * x + q := by exact_mod_cast h1
  have h2' : 2 ^ 15 * (x : ℤ) ≤ 2 * q * pa + q := by exact_mod_cast h2
  intro e
  have he : e = x + y + z - 8380417 * m - 523776 * w' - g := by simp only [e, hq, Nat.cast_add]
  rw [hq] at h1' h2'
  constructor <;> linarith

theorem scaled {r : ℕ} {g : ℤ} {y z pb pc : ℕ} {L x : ℝ} (hx : x - L = g - (y - θ * pb + (z - θ * pc)))
    (lo : x - L < θ * r - 259) (hi : L - x < θ * (1024 - r) - 259) :
    16384 * (g - y - z) + 8380417 * ((pb : ℤ) + pc) < 8380417 * (r : ℤ) - 259 * 16384 ∧
      -(16384 * (g - y - z) + 8380417 * ((pb : ℤ) + pc)) < 8380417 * (1024 - (r : ℤ)) - 259 * 16384 := by
  have hq : θ = 8380417 / 16384 := by norm_num [θ, q]
  rw [hq] at hx lo hi
  have a : (16384 * (g - y - z) + 8380417 * ((pb : ℝ) + pc) : ℝ) < 8380417 * (r : ℝ) - 259 * 16384 := by linarith
  have b : (-(16384 * (g - y - z) + 8380417 * ((pb : ℝ) + pc)) : ℝ) < 8380417 * (1024 - (r : ℝ)) - 259 * 16384 := by linarith
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
theorem res_val (S : ℕ) : (res (S : ZMod (2 ^ 14))).val = (S + 512) % 1024 := by
  rw [res, ZMod.val_natCast 1024, ZMod.val_natCast (2 ^ 14)]; omega
theorem bucket_val (S : ℕ) : (((((S : ZMod (2 ^ 14)) + 512).val / 1024 : ℕ) : ZMod 16)).val = (S + 512) % 16384 / 1024 := by
  have : (S : ZMod (2 ^ 14)) + 512 = ((S + 512 : ℕ) : ZMod (2 ^ 14)) := by rw [Nat.cast_add, Nat.cast_ofNat]
  rw [this, ZMod.val_natCast (2 ^ 14), ZMod.val_natCast_of_lt (by omega)]; rfl
theorem no_hint_at (a b c : Fq) (pa pb pc : ℕ) (h1 : 2 * q * pa ≤ 2 ^ 15 * a.val + q) (h2 : 2 ^ 15 * a.val ≤ 2 * q * pa + q) (g : ℤ) {L x : ℝ}
    (hx : x - L = g - (b.val - θ * pb + (c.val - θ * pc))) (h : ¬ Crosses (res ((pa + pb + pc : ℕ) : ZMod (2 ^ 14))) L x) :
    useHint false (a + b + c - g) = (((((pa + pb + pc : ℕ) : ZMod (2 ^ 14)) + 512).val / 1024 : ℕ) : ZMod 16) := by
  obtain ⟨lo, hi⟩ := not_or.1 h
  rw [res_val, not_le] at lo hi
  obtain ⟨lo', hi'⟩ := scaled hx lo hi
  have n := near_of h1 h2 lo' hi'
  refine high_of_near ?_ n.1 n.2
  have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  rw [bucket_val]
  generalize (pa + pb + pc + 512) / 16384 = m
  generalize (pa + pb + pc + 512) % 16384 / 1024 = w
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hq, Int.cast_ofNat, Nat.cast_add, Int.cast_add, ZMod.natCast_zmod_val]
  ring
theorem no_hint (a b c : Vec 6 Fq) (i) (g : ℤ) {L x : ℝ} (hx : x - L = g - (slip (b i) + slip (c i)))
    (h : ¬ Crosses (res ((enc' 14 a + enc' 14 b + enc' 14 c) i)) L x) :
    useHint false ((a + b + c) i - g) = bucket (enc' 14 a + enc' 14 b + enc' 14 c) i := by
  have hs : (enc' 14 a + enc' 14 b + enc' 14 c) i = (((2 ^ 15 * (a i).val + q) / (2 * q) + (2 ^ 15 * (b i).val + q) / (2 * q) +
      (2 ^ 15 * (c i).val + q) / (2 * q) : ℕ) : ZMod (2 ^ 14)) := by
    rw [Nat.cast_add, Nat.cast_add]; rfl
  rw [hs] at h
  rw [bucket, hs]
  exact no_hint_at (a i) (b i) (c i) _ _ _ (Nat.mul_div_le ..) (by simp only [q]; omega) g hx h
end MoulinMajority.Live.Hints
