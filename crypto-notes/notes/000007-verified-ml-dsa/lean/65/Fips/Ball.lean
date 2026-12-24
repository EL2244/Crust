import Ring.Bounds
import OnLists.Dsa
import Fips.Set
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Sig
open Lean.Grind NP
attribute [local irreducible] sumTo

export OnLists (sibStep sibLoop)
theorem sibLoop_cons (sign : Nat → Bool) (j : Nat) (rest : List Nat) (i : Nat) (c : Nat → Int) : sibLoop sign (j :: rest) i c =
    if 256 ≤ i then (c, i) else if i < j then sibLoop sign rest i c
    else sibLoop sign rest (i + 1) (sibStep c i j (sign (i + 49 - 256))) := rfl

/-- SampleInBall at τ = 49 on the bytes that follow the 8 sign bytes (248 of them in the cut form). -/
def sampleInBall (sign : Nat → Bool) (bytes : List Nat) : NP Int :=
  ofCoeffs (sibLoop sign bytes 207 (fun _ => 0)).1
def sibFilled (sign : Nat → Bool) (bytes : List Nat) : Nat := (sibLoop sign bytes 207 (fun _ => 0)).2 - 207

structure SibInv (c : Nat → Int) (i : Nat) : Prop where
  lo : 207 ≤ i
  hi : i ≤ 256
  tern : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1
  zero : ∀ k, i ≤ k → c k = 0
  count : sumTo 256 (fun k => (iv (c k ≠ 0) : Int)) = (i : Int) - 207

theorem SibInv.step {c : Nat → Int} {i j : Nat} (h : SibInv c i) (hi : i < 256) (hj : j ≤ i) (b : Bool) :
    SibInv (sibStep c i j b) (i + 1) where
  lo := by have := h.lo; omega
  hi := by omega
  tern k := by
    unfold sibStep
    split
    · split <;> simp
    · split
      · exact h.tern j
      · exact h.tern k
  zero k hk := by
    unfold sibStep
    rw [if_neg (by omega), if_neg (by omega)]; exact h.zero k (by omega)
  count := by
    have e : ∀ k, k < 256 → (iv (sibStep c i j b k ≠ 0) : Int)
        = iv (c k ≠ 0) + ((if k = j then 1 - iv (c j ≠ 0) else 0) + (if k = i then iv (c j ≠ 0) else 0)) := by
      intro k _
      have hz := h.zero i (Nat.le_refl i)
      unfold sibStep iv
      by_cases h1 : k = j
      · subst h1
        by_cases h2 : k = i
        · subst h2; cases b <;> simp [hz]
        · cases b <;> simp [h2] <;> split <;> omega
      · by_cases h2 : k = i
        · subst h2; simp [h1, hz]
        · simp [h1, h2]
    rw [sumTo_congr e, sumTo_add, sumTo_add, h.count,
      sumTo_single 256 j _ (by omega) (fun k _ hk => if_neg hk),
      sumTo_single 256 i _ hi (fun k _ hk => if_neg hk), if_pos rfl, if_pos rfl]
    omega

theorem sibLoop_inv (sign : Nat → Bool) (bytes : List Nat) {i : Nat} {c : Nat → Int} (h : SibInv c i) :
    SibInv (sibLoop sign bytes i c).1 (sibLoop sign bytes i c).2 := by
  induction bytes generalizing i c with
  | nil => exact h
  | cons j rest ih =>
    unfold sibLoop
    split
    · exact h
    · split
      · exact ih h
      · exact ih (h.step (by omega) (by omega) _)

theorem sampleInBall_challenge (sign : Nat → Bool) (bytes : List Nat) :
    IsChallenge (sibFilled sign bytes) (sampleInBall sign bytes) ∧ sibFilled sign bytes ≤ 49 ∧
    (sampleInBall sign bytes * (sampleInBall sign bytes).conj).coeff 0 = sibFilled sign bytes := by
  have h := sibLoop_inv sign bytes (i := 207) (c := fun _ => 0)
    ⟨by omega, by omega, fun _ => by simp, fun _ _ => rfl, sumTo_eq_zero (fun _ _ => by simp [iv])⟩
  have hc : IsChallenge (sibFilled sign bytes) (sampleInBall sign bytes) := by
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [sampleInBall, coeff_ofCoeffs _ hj]; exact h.tern j
    · rw [sumTo_congr (g := fun k => iv ((sibLoop sign bytes 207 (fun _ => 0)).1 k ≠ 0))
        (fun k hk => by simp only [sampleInBall, coeff_ofCoeffs _ hk]), h.count]
      have := h.lo
      unfold sibFilled; omega
  exact ⟨hc, by have := h.hi; unfold sibFilled; omega, challenge_cc0 hc⟩

theorem challenge_mul_abs_le {n b : Int} {c s : NP Int} (hc : IsChallenge n c)
    (hs : ∀ j, j < 256 → -b ≤ s.coeff j ∧ s.coeff j ≤ b) (k : Nat) :
    -(n * b) ≤ (c * s).coeff k ∧ (c * s).coeff k ≤ n * b := by
  have hs' : ∀ m : Int, -b ≤ s.f m ∧ s.f m ≤ b := fun m => by
    rw [← ofCoeffs_coeff s]
    have := hs (m % 256).toNat (by omega)
    simp only [ofCoeffs]; split <;> omega
  have hup : sumTo 256 (fun i => c.f i * s.f (k - i)) ≤ sumTo 256 (fun i => iv (c.coeff i ≠ 0) * b) :=
    sumTo_le (fun i hi => by
      have := hs' (k - i)
      rcases hc.1 i hi with e | e | e <;> rw [show c.f i = c.coeff i from rfl, e] <;> simp [iv] <;> omega)
  have hdn : sumTo 256 (fun i => iv (c.coeff i ≠ 0) * -b) ≤ sumTo 256 (fun i => c.f i * s.f (k - i)) :=
    sumTo_le (fun i hi => by
      have := hs' (k - i)
      rcases hc.1 i hi with e | e | e <;> rw [show c.f i = c.coeff i from rfl, e] <;> simp [iv] <;> omega)
  rw [sumTo_mul_right, hc.2] at hup hdn
  rw [coeff, mul_f]
  rw [Int.mul_neg] at hdn
  exact ⟨hdn, hup⟩

end Sig
