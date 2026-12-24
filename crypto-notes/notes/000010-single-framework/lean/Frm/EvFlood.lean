import Base.ResThm
namespace Frm.Ev
open Skel Skel.Dist

/-- The uniform distribution on the B integers from a on. -/
def ival (a : Int) (B : Nat) : Dist Int := (unif (List.range B)).map fun u : Nat => a + (u : Int)

theorem sum_shift (h : Nat → Rat) (B : Nat) : lsum (List.range B) (fun u => h (u + 1)) + h 0 = lsum (List.range B) h + h B := by
  induction B with
  | zero => simp
  | succ B ih => simp only [List.range_succ, lsum_append, lsum_cons, lsum_nil]; grind
theorem ar_s {s s' x y i : Rat} (e : s' + x = s + y) (hx : 0 ≤ x) (hy : y ≤ 1) (hi : 0 ≤ i) : i * s' ≤ i * s + i := by
  have : s' ≤ s + 1 := by grind
  have := Rat.mul_le_mul_of_nonneg_left this hi
  grind
theorem E_ival (a : Int) (B : Nat) (g : Int → Rat) : (ival a B).E g = (B : Rat)⁻¹ * lsum (List.range B) fun u => g (a + (u : Int)) := by
  unfold ival; rw [E_map, E_unif, List.length_range]
theorem step_up (a : Int) (B : Nat) : Close (B : Rat)⁻¹ (ival (a + 1) B) (ival a B) ∧ Close (B : Rat)⁻¹ (ival a B) (ival (a + 1) B) := by
  have e : ∀ g : Int → Rat, (fun u : Nat => g (a + 1 + (u : Int))) = fun u : Nat => (fun v : Nat => g (a + (v : Int))) (u + 1) :=
    fun g => funext fun u => congrArg g (by omega)
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩ <;> rw [E_ival, E_ival, e]
  · exact ar_s (sum_shift (fun v => g (a + (v : Int))) B) (hg _).1 (hg _).2 (Comp.natInv_nonneg B)
  · exact ar_s (sum_shift (fun v => g (a + (v : Int))) B).symm (hg _).1 (hg _).2 (Comp.natInv_nonneg B)
theorem ar_c (n : Nat) (i : Rat) : (n : Rat) * i + i = ((n + 1 : Nat) : Rat) * i := by rw [Rat.natCast_add]; grind
theorem shift_nat (a : Int) (B n : Nat) :
    Close (n * (B : Rat)⁻¹) (ival (a + n) B) (ival a B) ∧ Close (n * (B : Rat)⁻¹) (ival a B) (ival (a + n) B) := by
  induction n with
  | zero => simp only [Int.natCast_zero, Int.add_zero]; exact ⟨(Close.refl _).mono (by simp), (Close.refl _).mono (by simp)⟩
  | succ n ih =>
    have e : a + ((n + 1 : Nat) : Int) = a + n + 1 := by omega
    rw [e, ← ar_c]
    exact ⟨((step_up (a + n) B).1.trans ih.1).mono (le_of_eq' (Rat.add_comm _ _)), ih.2.trans (step_up (a + n) B).2⟩

/-- **Flooding.** A shift by z with |z| ≤ b moves the uniform distribution on B consecutive integers by at most b / B. -/
theorem flood_ival (a z : Int) (B b : Nat) (hz : z.natAbs ≤ b) : Close (b / B) (ival (a + z) B) (ival a B) := by
  have m : (z.natAbs : Rat) * (B : Rat)⁻¹ ≤ b / B := by
    rw [Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hz) (Comp.natInv_nonneg B)
  rcases Int.natAbs_eq z with e | e
  · have := (shift_nat a B z.natAbs).1
    rw [← e] at this; exact this.mono m
  · have := (shift_nat (a + z) B z.natAbs).2
    rw [show a + z + (z.natAbs : Int) = a by omega] at this; exact this.mono m
theorem ival_mass (a : Int) {B : Nat} (h : 0 < B) : (ival a B).mass = 1 := by
  unfold ival mass; rw [E_map]; exact mass_unif fun e => Nat.ne_of_gt h (List.range_eq_nil.1 e)

end Frm.Ev
