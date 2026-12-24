import Glaze.Game.Proof.Line.Plan
/-! # Code that divides an integer by a power of two -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Data (code)
variable {E : Library} {v : Val} {c : Cost.Code} {a k m n : ℕ} {x : ℤ}

theorem shift_eq (x : ℤ) (k : ℕ) :
    Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k) = x / 2 ^ k := by
  have := ediv_nat x (2 ^ k)
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  rw [← this]; congr 1; split_ifs with e
  · rw [show x.natAbs + 2 ^ k - 1 = x.natAbs - 1 + 2 ^ k from Nat.sub_add_comm (by omega), Nat.add_div_right _ (by positivity)]
  · rfl
theorem shift_le (h : x.natAbs ≤ 2 ^ (n + k)) : (x / 2 ^ k).natAbs ≤ 2 ^ n := by
  have p : (0 : ℤ) < 2 ^ k := by positivity
  zify at h ⊢
  rw [abs_le, pow_add] at h
  exact abs_le.2 ⟨Int.le_ediv_of_mul_le p (by linarith [h.1]), Int.ediv_le_of_le_mul p h.2⟩
theorem int_of (h : x.natAbs < 2 ^ a) : sized (a + 4) x (code x) := Leak.near_sized h
/-- On (the integer, the exponent). -/
theorem shift_made : Cost.Made 60 fun g => ∀ a b E (x : ℤ) (k : ℕ) u w, sized a x u → sized b k w →
    Ev E (pair u w) (x / 2 ^ k) (sized (a - k + 5)) g (3 * a + b + 60) :=
  ⟨_, fun a b E x k u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ k w := ⟨p'⟩
    have s := (inferInstance : Ev E (pair u w) (x.natAbs - 1) (sized _) _ _).shr (ev_snd p')
    have t := (inferInstance : Ev E (pair u w) x.natAbs (sized _) _ _).shr (ev_snd p')
    have h := (inferInstance : Ev E (pair u w) (Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k)) _ _ _)
    rw [shift_eq] at h
    have l : x.natAbs ≤ 2 ^ (a - k + k) := (int_lt (k := a - k + k) (sized_le (by omega) p)).le
    exact (h.tight (int_of (a := a - k + 1) ((shift_le l).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega)))).2).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
instance fixedCut : Fixed (P - k) := ⟨⟩
instance (priority := 1300) evShift [Fixed k] [h : Ev E v x (sized a) c m] : Ev E v (x / 2 ^ k) (sized (a - k + 5))
    (.comp shift_made.code (.pair c (.num k))) (m + wd k + 1 + (3 * a + wd k + 60) + 1) :=
  h.via evFixed (shift_made.spec a _ E x k)

end Glaze.Game.Line
