import Model.PF.KoOf
import Model.PF.FilterA
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist

theorem bytesOf_length {n : Nat} (y : Fin n → Fin 256) : (bytesOf y).length = n := by simp [bytesOf]
theorem bytesOf_getD {n : Nat} (y : Fin n → Fin 256) {i : Nat} (h : i < n) : (bytesOf y).getD i 0 = (y ⟨i, h⟩).val := by
  simp [bytesOf, List.getD_eq_getElem?_getD, h]
theorem bytesOf_inj {n : Nat} {y y' : Fin n → Fin 256} (h : bytesOf y = bytesOf y') : y = y' := by
  funext i
  have a := bytesOf_getD y i.isLt
  rw [h, bytesOf_getD y' i.isLt] at a
  exact Fin.ext a.symm

theorem exists_bits (n : Nat) : ∀ f : Nat → Bool, ∃ v, v < 2 ^ n ∧ ∀ b, b < n → v.testBit b = f b := by
  induction n with
  | zero => exact fun _ => ⟨0, by decide, fun _ h => by omega⟩
  | succ n ih =>
    intro f
    obtain ⟨v, h1, h2⟩ := ih fun b => f (b + 1)
    refine ⟨2 * v + (f 0).toNat, by rw [Nat.pow_succ]; cases f 0 <;> simp <;> omega, fun b hb => ?_⟩
    cases b with
    | zero => rw [Nat.testBit_zero]; cases f 0 <;> simp <;> omega
    | succ b =>
      rw [Nat.testBit_succ, show (2 * v + (f 0).toNat) / 2 = v by cases f 0 <;> simp <;> omega]
      exact h2 b (by omega)

abbrev Strm256 := Fin 256 → Fin 256
def Good (g : Strm256) : Prop :=
  Sig.Filter (Sig.sampleInBall (fun t => ((bytesOf g).getD (t / 8) 0).testBit (t % 8)) ((bytesOf g).drop 8))

theorem bern {ρ x : Rat} (h0 : 0 ≤ ρ) (hx : 0 ≤ x) (h : ρ ≤ 1 - x) (n : Nat) : ρ ^ n * (1 + n * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have a : 0 ≤ (n : Rat) * x := Rat.mul_nonneg hn hx
    have b := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + (n + 1) * x by grind)
    have c := Rat.mul_nonneg hx hx
    have d := Rat.mul_nonneg a hx
    have e : ρ * (1 + (n + 1) * x) ≤ 1 + n * x := by grind
    have f := Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg (n := n) h0)
    rw [Rat.pow_succ, Rat.natCast_add]
    have g : ((1 : Nat) : Rat) = 1 := rfl
    rw [g]; grind

theorem ind_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : ind (decide p) ≤ ind (decide q) := by
  by_cases a : p
  · rw [decide_eq_true a, decide_eq_true (h a)]; exact Rat.le_refl
  · rw [decide_eq_false a]; exact ind_nonneg _
end E2E.PF
