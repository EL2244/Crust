import MoulinCores.Proof.Fit
import MoulinCores.Statement.Claims

/-! # A small profile for controls, and two challenges -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.Negacyclic Finset

/-- One holder, no corrupt party and one block on all places. The rule takes the plain lift, and the block opens in stage 0. -/
abbrev tiny (last : ℕ) : Profile where
  N := 1
  f := 0
  T := 1
  k := 320
  r := 11
  r₂ := 10
  slots := 1
  last := last
  dev := deviation 320 1
  Crew := Unit
  Named := Unit
  Coins := Unit
  signers _ := univ
  slot _ := 0
  stage _ := 0
  openers _ _ := univ
  below _ := 0
  above _ := 0
  coins _ _ := pure ()
  lift _ _ J ξ _ i := (ξ i + 16 * (((q - 1) / 2 ^ 11 * J i : ℕ) : Fq)).val

/-- The small profile meets all bounds. -/
theorem tiny_ok (last : ℕ) : (tiny last).Ok where
  scale := .inl rfl
  sizes := ⟨le_rfl, by norm_num, fun _ => by simp⟩
  widths := ⟨le_rfl, le_rfl⟩
  stages _ := Nat.zero_le _
  openers _ _ := ⟨subset_rfl, by simp⟩
  places _ j _ := by simp [Subsingleton.elim j 0]
  range v v' J ξ ω i _ := by
    refine ⟨(Int.cast_natCast _).trans (ZMod.natCast_zmod_val _), ?_, ?_⟩
    · exact (neg_nonpos.2 (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    · exact lt_of_lt_of_le (Nat.cast_lt.2 (ZMod.val_lt _)) (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem tiny_grid (last : ℕ) : (tiny last).OnGrid 0 := fun _ => by simp

theorem forall_slot {last : ℕ} {P : (tiny last).Slot → Prop} : (∀ b, P b) ↔ P 0 := Fin.forall_fin_one
theorem exists_slot {last : ℕ} {P : (tiny last).Slot → Prop} : (∃ b, P b) ↔ P 0 := Fin.exists_fin_one
theorem univ_slot {last : ℕ} : (univ : Finset (tiny last).Slot) = {0} := rfl

/-- The challenge `1`. -/
def one : Chal := Pi.single 0 1

theorem mul_one_conj : mul one (conj one) = one := by
  have h : conj one = one := funext fun m => by by_cases h : m = 0 <;> simp [conj, one, h]
  rw [h]
  funext k
  simp only [mul, one]
  rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem mul_neg_conj (c : Chal) : mul (-c) (conj (-c)) = mul c (conj c) := by
  funext k
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = 0 <;> by_cases h' : e ≤ k <;> simp [conj, h, h']

theorem Fit.neg {c : Chal} (h : Fit c) : Fit (-c) :=
  ⟨by rw [Admitted, mul_neg_conj]; exact h.1, fun i => by simpa using h.2.1 i, by simpa using h.2.2⟩

theorem fit_one : Fit one := by
  refine ⟨?_, fun i => by by_cases h : i = 0 <;> simp [one, h], ?_⟩
  · rw [Admitted, mul_one_conj, sideSquares, sum_eq_zero]
    · norm_num
    · intro i hi
      have : i ≠ 0 := fun e => by simp [e] at hi
      simp [one, this]
  · rw [sum_eq_single 0 (fun b _ hb => by simp [one, hb]) (by simp)]
    simp [one]

theorem fit_zero : Fit 0 := by
  refine ⟨?_, by simp, by simp⟩
  rw [Admitted, sideSquares, sum_eq_zero]
  · norm_num
  · intro i _
    simp [mul]

theorem scale_one {n : ℕ} {S : Type} [CommRing S] (v : Vec n S) : scale one v = v := one_scale v

end MoulinCores.Witness
