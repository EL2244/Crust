import Mathlib
/-! Centred fractions `u(x g)` for uniform `x` modulo a prime: moments, and a test for near
independence by small shifts. -/
open Finset
namespace Sylvanite.Live.Lift

/-- The mean over a finite type. -/
noncomputable def av {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

section
variable {α β : Type} [Fintype α] [Fintype β] {f g : α → ℝ}

theorem av_equiv (e : α ≃ α) (f : α → ℝ) : av (fun x => f (e x)) = av f := by
  rw [av, av, e.sum_comp]

theorem av_add (f g : α → ℝ) : av (fun x => f x + g x) = av f + av g := by
  simp [av, sum_add_distrib, add_div]

theorem av_sub (f g : α → ℝ) : av (fun x => f x - g x) = av f - av g := by
  simp [av, sum_sub_distrib, sub_div]

theorem av_const_mul (c : ℝ) (f : α → ℝ) : av (fun x => c * f x) = c * av f := by
  simp [av, ← mul_sum, mul_div_assoc]

theorem av_const [Nonempty α] (c : ℝ) : av (fun _ : α => c) = c := by
  have : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [av]

theorem av_mono (h : ∀ x, f x ≤ g x) : av f ≤ av g := by
  unfold av; gcongr; exact h _

theorem abs_av_le (f : α → ℝ) : |av f| ≤ av fun x => |f x| := by
  rw [av, av, abs_div, Nat.abs_cast]; gcongr; exact abs_sum_le_sum_abs _ _

theorem av_comm (f : α → β → ℝ) : (av fun x => av (f x)) = av fun y => av fun x => f x y := by
  simp only [av, ← sum_div]; rw [sum_comm, div_right_comm]

theorem av_sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    av (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av (f i) := by
  simp only [av, ← sum_div]; rw [sum_comm]
end

variable {p : ℕ} [hp : Fact p.Prime]

/-- The centred fraction `z / p`. -/
noncomputable def u (z : ZMod p) : ℝ := z.valMinAbs / p

theorem p_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem abs_u_le (z : ZMod p) : |u z| ≤ 1 / 2 := by
  have h := ZMod.valMinAbs_mem_Ioc z
  have h1 : (-(p : ℝ)) < z.valMinAbs * 2 := by exact_mod_cast h.1
  have h2 : (z.valMinAbs * 2 : ℝ) ≤ p := by exact_mod_cast h.2
  have := p_pos (p := p)
  rw [u, abs_div, Nat.abs_cast, div_le_iff₀ this, abs_le]; constructor <;> linarith

theorem u_neg (h2 : p % 2 = 1) (z : ZMod p) : u (-z) = -u z := by
  rw [u, u, ZMod.valMinAbs_neg_of_ne_half (by omega)]; push_cast; ring

theorem av_affine {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) (f : ZMod p → ℝ) :
    av (fun x => f (x * a + b)) = av f :=
  av_equiv ((Equiv.mulRight₀ a ha).trans (Equiv.addRight b)) f

theorem shift_one : av (fun z : ZMod p => |u (z + 1) - u z|) ≤ 2 / p := by
  classical
  have hp0 := p_pos (p := p)
  have key (z : ZMod p) : |u (z + 1) - u z| ≤ 1 / p + if z = (p / 2 : ℕ) then 1 else 0 := by
    split_ifs with h
    · have := abs_sub (u (z + 1)) (u z)
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith [abs_u_le (z + 1), abs_u_le z]
    · have hz := ZMod.valMinAbs_mem_Ioc z
      have : (z + 1).valMinAbs = z.valMinAbs + 1 := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨by simp, by have := hz.1; omega, ?_⟩
        by_contra hc
        refine h ?_
        rw [← ZMod.coe_valMinAbs z, show z.valMinAbs = (p / 2 : ℕ) by have := hz.2; omega]
        exact Int.cast_natCast _
      rw [u, u, this, ← sub_div]; push_cast
      rw [add_sub_cancel_left, add_zero, abs_of_pos (by positivity)]
  refine (av_mono key).trans ?_
  rw [av_add, av_const, av]; simp [ZMod.card]; exact le_of_eq (by ring)

theorem shift_nat (n : ℕ) : av (fun z : ZMod p => |u (z + (n : ZMod p)) - u z|) ≤ 2 * n / p := by
  induction n with
  | zero => simp [av]
  | succ n ih =>
    have h1 := av_affine one_ne_zero (n : ZMod p) fun z => |u (z + 1) - u z|
    refine (av_mono (g := fun z : ZMod p =>
      |u (z * 1 + (n : ZMod p) + 1) - u (z * 1 + (n : ZMod p))| + |u (z + (n : ZMod p)) - u z|)
      fun z => ?_).trans ?_
    · rw [mul_one, Nat.cast_succ, ← add_assoc]; exact abs_sub_le _ _ _
    · rw [av_add, h1]; push_cast
      linarith [shift_one (p := p), show 2 * ((n : ℝ) + 1) / p = 2 / p + 2 * n / p by ring]

theorem shift_le {k : ZMod p} {n : ℕ} (h : k = n ∨ k = -n) (g : ZMod p) (hg : g ≠ 0) :
    av (fun x : ZMod p => |u (x * g + k) - u (x * g)|) ≤ 2 * n / p := by
  rcases h with rfl | rfl
  · simpa using (av_affine hg 0 fun z : ZMod p => |u (z + (n : ZMod p)) - u z|).trans_le (shift_nat n)
  · refine le_trans (le_of_eq ?_) 
      ((av_affine hg (-(n : ZMod p)) fun z : ZMod p => |u (z + (n : ZMod p)) - u z|).trans_le (shift_nat n))
    congr 1; funext x; rw [abs_sub_comm]; simp

/-- If a shift `w` moves the argument of `φ` in small steps `A` and hardly changes `Ψ`, the two
are nearly uncorrelated. -/
theorem decouple {a w : ZMod p} {A : ℕ} (hA : w * a = A) (ha : a ≠ 0) {φ Ψ : ZMod p → ℝ}
    (h1 : ∀ z, |φ z| ≤ 1) (h2 : ∀ z, |Ψ z| ≤ 1) {e₁ e₂ : ℝ} (hA0 : 0 < A)
    (hφ : ∀ r < A, av (fun z => |φ (z + (r : ℕ)) - φ z|) ≤ e₁)
    (hΨ : ∀ m : ℕ, m * A ≤ p → av (fun x => |Ψ (x + m * w) - Ψ x|) ≤ e₂) :
    |av (fun x => φ (x * a) * Ψ x) - av φ * av Ψ| ≤ e₁ + e₂ := by
  have e : av φ * av Ψ = av fun k => av fun x => φ (x * a + k) * Ψ x := by
    rw [av_comm, ← av_const_mul]
    congr 1; funext x
    have := av_equiv (Equiv.addLeft (x * a)) φ
    simp only [Equiv.coe_addLeft] at this
    rw [← this, mul_comm, ← av_const_mul]; simp only [mul_comm]
  rw [e, ← av_const (α := ZMod p) (av fun x => φ (x * a) * Ψ x), ← av_sub,
    ← av_const (α := ZMod p) (e₁ + e₂)]
  refine (abs_av_le _).trans (av_mono fun k => ?_)
  set m := k.val / A
  set r := k.val % A
  have hk : k = m * A + r := by
    rw [← ZMod.natCast_zmod_val k, ← Nat.div_add_mod' k.val A]; push_cast; rfl
  have s := av_equiv (Equiv.addRight (m * w)) fun x => φ (x * a) * Ψ x
  simp only [Equiv.coe_addRight] at s
  rw [← s, ← av_sub]
  have b1 := (av_affine ha (m * A) fun z => |φ (z + r) - φ z|).trans_le (hφ r (Nat.mod_lt _ hA0))
  have b2 := hΨ m ((Nat.div_mul_le_self _ _).trans (ZMod.val_lt k).le)
  refine (abs_av_le _).trans (le_trans (av_mono fun x => ?_) ((av_add _ _).trans_le (add_le_add b1 b2)))
  rw [add_mul, mul_assoc, hA, hk, ← add_assoc]
  set s := φ (x * a + m * A); set s' := φ (x * a + m * A + r)
  rw [show s * Ψ (x + m * w) - s' * Ψ x = -((s' - s) * Ψ x) + s * (Ψ (x + m * w) - Ψ x) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (h2 _)
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (h1 _)

theorem av_u (h2 : p % 2 = 1) : av (u (p := p)) = 0 := by
  have := av_equiv (Equiv.neg (ZMod p)) u
  simp only [Equiv.neg_apply, u_neg h2] at this
  have e := av_const_mul (-1) (u (p := p))
  simp only [neg_mul, one_mul] at e
  linarith

theorem sum_centred {h : ℕ} (hh : p = 2 * h + 1) (f : ℝ → ℝ) :
    ∑ z : ZMod p, f z.valMinAbs = ∑ i ∈ range p, f (i - h) := by
  symm
  refine sum_nbij' (fun i => (i : ZMod p) - h) (fun z => (z + h).val) (by simp)
    (fun z _ => by simpa using ZMod.val_lt _) (fun i hi => ?_) (by simp) fun i hi => ?_
  · simpa using Nat.mod_eq_of_lt (mem_range.1 hi)
  · have hi := mem_range.1 hi
    have : ((i : ZMod p) - h).valMinAbs = (i : ℤ) - h := by
      rw [ZMod.valMinAbs_spec]; exact ⟨by simp, by omega, by omega⟩
    rw [this]; push_cast; rfl

theorem sum_telescope (F f : ℝ → ℝ) (hF : ∀ x, F (x + 1) - F x = f x) (c : ℝ) (n : ℕ) :
    ∑ i ∈ range n, f (i - c) = F (n - c) - F (-c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, ← hF]; push_cast; rw [add_sub_right_comm]; ring

theorem av_u2 (h2 : p % 2 = 1) : av (fun z : ZMod p => u z ^ 2) = 1 / 12 - 1 / (12 * p ^ 2) := by
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  have := p_pos (p := p)
  simp only [av, u, div_pow, ← sum_div, ZMod.card]
  rw [sum_centred hh (· ^ 2), sum_telescope (fun x => x * (x - 1) * (2 * x - 1) / 6) (· ^ 2)
    fun x => by ring,
    show (h : ℝ) = (p - 1) / 2 by rw [hh]; push_cast; ring]
  field_simp; ring

theorem av_u4 (h2 : p % 2 = 1) :
    av (fun z : ZMod p => u z ^ 4) = 1 / 80 - 1 / (24 * p ^ 2) + 7 / (240 * p ^ 4) := by
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  have := p_pos (p := p)
  simp only [av, u, div_pow, ← sum_div, ZMod.card]
  rw [sum_centred hh (· ^ 4), sum_telescope
    (fun x => x * (x - 1) * (2 * x - 1) * (3 * x ^ 2 - 3 * x - 1) / 30) (· ^ 4) fun x => by ring,
    show (h : ℝ) = (p - 1) / 2 by rw [hh]; push_cast; ring]
  field_simp; ring

end Sylvanite.Live.Lift
