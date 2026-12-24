import Ml87.Glaze.JointTest.Proof.Share.MainsTable
-- A copy of `JointTest.Proof.Share.Mains`, cut to what is used here, with no constant changed. It reads a changed constant through its imports.
/-! # The main part of the moments -/
noncomputable section
namespace JointTest.Share
open Finset Polynomial Classical
namespace Main

theorem poly_upTo (f : ℕ → List ℤ) : ∀ n, poly (upTo f n) = ∑ i ∈ range (n + 1), poly (f i)
  | 0 => by simp [upTo]
  | n + 1 => by rw [upTo, poly_padd, poly_upTo f n, sum_range_succ _ (n + 1), add_comm]
theorem sum_box {M : Type} [AddCommMonoid M] (a : Fin 5 → ℕ) (F : (Fin 5 → ℕ) → M) : ∑ b ∈ Iic a, F b =
    ∑ b₀ ∈ range (a 0 + 1), ∑ b₁ ∈ range (a 1 + 1), ∑ b₂ ∈ range (a 2 + 1), ∑ b₃ ∈ range (a 3 + 1), ∑ b₄ ∈ range (a 4 + 1),
      F ![b₀, b₁, b₂, b₃, b₄] := by
  simp only [← sum_product']
  refine sum_nbij' (fun b => (b 0, b 1, b 2, b 3, b 4)) (fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2]) (fun b h => ?_) (fun x h => ?_)
    (fun b _ => ?_) (fun _ _ => rfl) fun b _ => congrArg F ?_
  · have h := mem_Iic.1 h
    simp only [mem_product, mem_range, Nat.lt_succ_iff]
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · simp only [mem_product, mem_range, Nat.lt_succ_iff] at h
    refine mem_Iic.2 fun i => ?_
    fin_cases i
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
theorem poly_box (a : Fin 5 → ℕ) (f) : poly (box (a 0) (a 1) (a 2) (a 3) (a 4) f) = ∑ b ∈ Iic a, poly (f (b 0) (b 1) (b 2) (b 3) (b 4)) := by
  rw [sum_box]
  simp only [box, poly_upTo]
  rfl
theorem of_allTo {f : ℕ → Bool} : ∀ {n}, allTo f n = true → ∀ i ≤ n, f i = true
  | 0, h, i, hi => by rwa [Nat.le_zero.1 hi]
  | n + 1, h, i, hi => by
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.of_le_succ hi with l | e
    exacts [of_allTo h.2 i l, e ▸ h.1]
theorem of_good {B a : Fin 5 → ℕ} (h : good (B 0) (B 1) (B 2) (B 3) (B 4) = true) (le : a ≤ B) : holds (a 0) (a 1) (a 2) (a 3) (a 4) = true :=
  of_allTo (of_allTo (of_allTo (of_allTo (of_allTo h _ (le 0)) _ (le 1)) _ (le 2)) _ (le 3)) _ (le 4)

/-- The entry of the table at a place. -/
def row (a : Fin 5 → ℕ) : ℝ[X] := poly (entry (a 0) (a 1) (a 2) (a 3) (a 4))
theorem size_diag (a : Fin 5 → ℕ) : size (diag a) = 2 * ∑ i, a i := by simp only [size, diag, mul_sum, two_mul]
theorem step {a : Fin 5 → ℕ} (h : holds (a 0) (a 1) (a 2) (a 3) (a 4) = true) : (size (diag a) : ℝ) • row a =
    ∑ b ∈ Iic a, ((size (diag b) * (∏ i, (a i).choose (b i)) ^ 2 : ℕ) : ℝ) • (poly (cum (size (diag b))) * row (a - b)) := by
  have := poly_eq h
  rw [poly_box, poly_pscale'] at this
  simp only [poly_pscale', poly_pmul, Int.cast_natCast] at this
  simp only [size_diag, Fin.sum_univ_five, Fin.prod_univ_five]
  exact this
theorem fact_split {a b : Fin 5 → ℕ} (h : b ≤ a) : fact (diag a) = (∏ i, (a i).choose (b i)) ^ 2 * fact (diag b) * fact (diag (a - b)) := by
  simp only [fact, diag, ← prod_pow, ← prod_mul_distrib, Pi.sub_apply]
  exact prod_congr rfl fun i _ => by rw [← Nat.choose_mul_factorial_mul_factorial (h i)]; ring
theorem fact_ne (α : Deg) : (fact α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ => by positivity)
theorem sum_level (a : Fin 5 → ℕ) (F : Deg → ℝ[X]) (h : ∀ β, ¬ Level β → F β = 0) : ∑ β ∈ Iic (diag a), F β = ∑ b ∈ Iic a, F (diag b) := by
  refine (sum_of_injOn diag (fun b _ b' _ e => funext fun i => congrArg Prod.fst (congrFun e i)) (fun b hb => ?_) (fun β hβ no => h β fun l => no ?_)
    fun _ _ => rfl).symm
  · exact mem_Iic.2 fun i => ⟨mem_Iic.1 hb i, mem_Iic.1 hb i⟩
  · exact ⟨fun i => (β i).1, mem_coe.2 (mem_Iic.2 fun i => (mem_Iic.1 hβ i).1), funext fun i => Prod.ext rfl (l i)⟩

variable {z : Deg → ℝ[X]} (hz : IsExp (block Level) z)
include hz
theorem eq_row {B : Fin 5 → ℕ} (h : good (B 0) (B 1) (B 2) (B 3) (B 4) = true) (n : ℕ) :
    ∀ a ≤ B, ∑ i, a i = n → n ≤ 10 → (fact (diag a) : ℝ) • z (diag a) = row a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a le sa small
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · obtain rfl : a = 0 := funext fun i => sum_eq_zero_iff.1 sa i (mem_univ i)
    rw [show diag 0 = 0 from rfl, hz.1, show fact 0 = 1 by simp [fact], Nat.cast_one, one_smul]
    exact poly_one.symm
  have ne : (size (diag a) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [size_diag]; omega)
  refine smul_right_injective _ ne ?_
  have e := hz.2 (diag a) (by rw [size_diag]; omega)
  dsimp only
  rw [step (of_good h le), smul_comm, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul ℝ (size _), nsmul_eq_mul (size _), e, conv,
    sum_level _ _ fun β l => by rw [block, if_neg l, mul_zero, zero_mul], smul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb := mem_Iic.1 hb
  by_cases z0 : ∑ i, b i = 0
  · simp [size_diag, z0]
  have split : ∑ i, (a - b) i + ∑ i, b i = n := by
    rw [← sum_add_distrib, ← sa]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hb i)
  rw [← ih _ (by omega) (a - b) (tsub_le_self.trans le) rfl (by omega), block, if_pos (show Level (diag b) from fun _ => rfl), show diag a - diag b = diag (a - b) from rfl,
    fact_split hb, ← Nat.cast_smul_eq_nsmul ℝ, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have := fact_ne (diag b)
  push_cast
  field_simp
theorem read_eq {B μ : Fin 5 → ℕ} (h : good (B 0) (B 1) (B 2) (B 3) (B 4) = true) (le : (fun i => 2 * μ i) ≤ B) (small : ∑ i, B i ≤ 10) :
    read μ (fun α => Λ (z α)) = lam (joined μ) := by
  rw [← Λ_poly, joined, poly_box fun i => 2 * μ i, map_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha := (mem_Iic.1 ha).trans le
  rw [poly_pscale', map_smul, ← row, ← eq_row hz h _ a ha rfl ((sum_le_sum fun i _ => ha i).trans small), map_smul, Fin.prod_univ_five]
  push_cast
  rfl
end Main
open Main

theorem mains : Mains := by
  intro z hz k hk
  have cover : ∀ k ∈ kinds, ∃ B ∈ [![10, 0, 0, 0, 0], ![8, 2, 0, 0, 0], ![6, 4, 0, 0, 0], ![6, 2, 2, 0, 0], ![4, 4, 2, 0, 0], ![4, 2, 2, 2, 0],
      ![2, 2, 2, 2, 2]], ∀ i, 2 * k.μ i ≤ B i := by decide +kernel
  obtain ⟨B, hB, le⟩ := cover k hk
  have ok : good (B 0) (B 1) (B 2) (B 3) (B 4) = true ∧ ∑ i, B i ≤ 10 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨good₁, by decide⟩, ⟨good₂, by decide⟩, ⟨good₃, by decide⟩, ⟨good₄, by decide⟩, ⟨good₅, by decide⟩, ⟨good₆, by decide⟩,
      ⟨good₇, by decide⟩]
  rw [read_eq hz ok.1 le ok.2]
  have := (Rat.cast_le (K := ℝ)).2 (near k hk)
  push_cast at this
  exact this

end JointTest.Share
