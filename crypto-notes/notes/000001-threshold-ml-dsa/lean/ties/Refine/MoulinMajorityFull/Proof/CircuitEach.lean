import Refine.MoulinMajorityFull.Proof.CircuitBase
import Refine.MoulinMajorityFull.Proof.ProgramModel
open Moulin
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Moulin.Proof
variable {l l' : List U64} {n b : ℕ} {f : ℕ → Fp}

noncomputable def upTo (p : Mapping) (f : ℕ → Fp) (b g : ℕ) : Fp := if g < p.size * b then p.whole f g else f g
theorem size_pos (p : Mapping) : 0 < p.size := by cases p <;> decide
theorem upTo_zero (p : Mapping) (h : Fps l n f) : Fps l n (upTo p f 0) := h.congr fun _ _ => by simp [upTo]
theorem upTo_all (p : Mapping) (h : Fps l n (upTo p f (n / p.size))) : Fps l n (p.apply n f) := h.congr fun g _ => by
  have := Nat.div_add_mod n p.size
  rw [upTo, Mapping.apply, show n - n % p.size = p.size * (n / p.size) by omega]
theorem block_le (p : Mapping) (hb : b < n / p.size) : p.size * (b + 1) ≤ n :=
  (Nat.mul_le_mul_left _ hb).trans (Nat.mul_div_le ..)
theorem Fps.slice (h : Fps l n f) {a c : ℕ} (hc : c ≤ n) : Fps (l.slice a c) (c - a) fun i => f (a + i) :=
  ⟨by simp [List.slice, h.1]; omega, fun i hi => by
    have := h.2 (a + i) (by omega)
    rwa [List.getElem!_slice _ _ _ _ (by rw [h.1]; omega)]⟩
theorem upTo_block (p : Mapping) (h : Fps l n (upTo p f b)) (hb : b < n / p.size) :
    Fps (l.slice (p.size * b) (p.size * (b + 1))) p.size fun i => f (p.size * b + i) := by
  have := Fps.slice h (a := p.size * b) (block_le p hb)
  rw [show p.size * (b + 1) - p.size * b = p.size by rw [mul_add]; omega] at this
  exact this.congr fun i _ => if_neg (by omega)
theorem whole_block (p : Mapping) (f : ℕ → Fp) (b : ℕ) {i : ℕ} (hi : i < p.size) :
    p.whole (fun i => f (p.size * b + i)) i = p.whole f (p.size * b + i) := by
  simp only [Mapping.whole, Nat.div_eq_of_lt hi, Nat.mul_add_div (size_pos p), Nat.mul_add_mod, mul_zero, zero_add, add_zero]
theorem upTo_step (p : Mapping) (h : Fps l n (upTo p f b)) (hb : b < n / p.size)
    (h' : Fps l' p.size (p.whole fun i => f (p.size * b + i))) : Fps (l.setSlice! (p.size * b) l') n (upTo p f (b + 1)) := by
  have le := block_le p hb
  rw [mul_add, mul_one] at le
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  unfold upTo
  rw [mul_add, mul_one]
  by_cases a : i < p.size * b
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ a, if_pos (by omega)]
    simpa [upTo, a] using h.2 i hi
  by_cases c : i < p.size * b + p.size
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by rw [h'.1, h.1]; omega), if_pos c]
    have := h'.2 (i - p.size * b) (by omega)
    rwa [whole_block p f b (by omega), show p.size * b + (i - p.size * b) = i by omega] at this
  · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by rw [h'.1]; omega), if_neg c]
    simpa [upTo, a] using h.2 i hi
end Refine.MoulinMajorityFull.Circ
