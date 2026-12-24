import Rime.Counted.Kept.Proof.Typed.Close
import Rime.Counted.Kept.Proof.Typed.End
open Cost
noncomputable section
namespace Rime.Counted.Kept
open Classical Rime.Counted Rime.Counted.Answers Rime.Counted.Kept.Typed
open Rime.Counted.Strings (underCode)
variable {x : Caps}

theorem typed_tests (r : x.ρ ∈ Rime.rows) : Tests (fun y => if typed x y then 1 else 0) (feedT x) (testT x) 257 17004 27 45200 41 := by
  refine ⟨Typed.kept x, Carry, fun _ => if_pos rfl, .inl rfl, fun _ => Carry.whole, fun E w z m => ?_, fun E w y m j hj hy => ?_, fun L a g m => ?_, fun L a g m j h => ?_⟩
  · exact feed_kept
  · intro z; rw [show z = pack y from rfl]; exact test_value r y hj hy
  · exact ((feed_lay r).from fun _ h => h.mono (fun _ u => u.mono (fun _ => id) fun _ => Reg.num) fun _ => id).into fun _ => .inr
  · exact test_lay r (row_ok r) h
theorem Typed.take_size {c S e : ℕ} (hc : c < 2 ^ 9) (hS : S < 2 ^ 14) (he : e < 2 ^ 19) : (takeC c S e).size ≤ 4260 := by
  have a : (barrel 144 8).size = 456 ∧ (barrel 64 8).size = 445 ∧ (underCode 5).size = 1820 ∧ (underCode 4).size = 894 ∧ Nat.size 144 = 8 ∧ Nat.size 162 = 8 := by decide +kernel
  have := Nat.size_le.2 hc; have := Nat.size_le.2 hS; have := Nat.size_le.2 he
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, -, -, -, -, s13⟩ := sizes
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  simp only [takeC, windowC, pickC, failC, fieldsC, freshC, openC, spotC]
  generalize barrel 144 8 = b₁ at a1 ⊢; generalize barrel 64 8 = b₂ at a2 ⊢; generalize underCode 5 = b₃ at a3 ⊢; generalize underCode 4 = b₄ at a4 ⊢
  generalize spell "rime/masked-65/session" = h at s13 ⊢
  simp only [Code.size, Nat.size_zero, Nat.size_one, a1, a2, a3, a4, a5, a6, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]; omega
theorem feedT_size (r : x.ρ ∈ Rime.rows) : (feedT x).size ≤ 4260 :=
  have ⟨_, _, _⟩ := row_places r; take_size (by omega) (by omega) (by omega)
theorem Typed.parts_size {k : ℕ} {c : Code} (hk : k < 500000) : (partsC k c).size ≤ c.size + 302 := by
  have a : lengthC.size ≤ 110 := by decide +kernel
  have : k.size ≤ 19 := Nat.size_le.2 (by omega)
  obtain ⟨s1, -, -, s4, -, -, -, -, -, -, -, -, s2, s3, -⟩ := sizes
  unfold partsC; generalize lengthC = l at a ⊢
  simp only [Code.size, Nat.size_zero, Nat.size_one, s1, s2, s3, s4]; omega
theorem testT_size (r : x.ρ ∈ Rime.rows) : (testT x).size ≤ 29850 := by
  have := gated_size (row_ok r); have := parts_size (c := feedT x) (row_facts r).1.wraps; have := feedT_size r
  have : shortC.size ≤ 41 := by decide +kernel
  rw [testT, Code.size, Code.size]; omega
end Rime.Counted.Kept
