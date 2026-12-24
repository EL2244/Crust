import Moulin.Model.Renyi.Defs
/-! # The distribution of one nonce coordinate, and the mixing matrix

A coordinate takes 14 signs and seven bits. Its value is `t = a + b c`, where `a` and `b` are signed sums of fixed
weights and `c` counts the set bits. A Hadamard matrix of order 11,264 mixes the coordinates of a block. -/

open Finset

namespace Moulin.Proof.Nonce

/-- The random bits of one coordinate: 14 signs, then seven bits. -/
abbrev Om := (Fin 14 → Bool) × (Fin 7 → Bool)

/-- The weights of the first signed sum. -/
def M : Fin 14 → ℤ :=
  ![3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430]

/-- The weights of the second signed sum. -/
def V : Fin 14 → ℤ :=
  ![102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440]

/-- A sign: true is `1` and false is `-1`. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

/-- A bit as 0 or 1. -/
def bt (b : Bool) : ℤ := if b then 1 else 0

/-- The signed sum of the weights `w`. -/
def dot (w : Fin 14 → ℤ) (η : Fin 14 → Bool) : ℤ := ∑ k, w k * sg (η k)

/-- Half the first signed sum. -/
def la (ω : Om) : ℤ := dot M ω.1 / 2

/-- Half the second signed sum. -/
def lb (ω : Om) : ℤ := dot V ω.1 / 2

/-- The number of set bits. -/
def lc (ω : Om) : ℤ := ∑ k, bt (ω.2 k)

/-- The value of a coordinate. -/
def tv (ω : Om) : ℤ := la ω + lb ω * lc ω

/-- Four times the variance of a coordinate. -/
def V4 : ℕ := 167767695

/-- The deviation of a coordinate. -/
noncomputable def σ : ℝ := √((V4 : ℝ) / 4)

lemma σ_sq : σ ^ 2 = (V4 : ℝ) / 4 := Real.sq_sqrt (by unfold V4; positivity)
lemma σ_pos : 0 < σ := Real.sqrt_pos.2 (by unfold V4; positivity)

lemma sg_eq (b : Bool) : sg b = 1 - 2 * bt (!b) := by cases b <;> rfl

lemma dot_eq (w : Fin 14 → ℤ) (η : Fin 14 → Bool) :
    dot w η = ∑ k, w k - 2 * ∑ k, w k * bt (!η k) := by
  unfold dot
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [sg_eq]; ring

lemma sumM : ∑ k, M k = -11136 := by decide
lemma sumV : ∑ k, V k = 9750 := by decide

lemma two_la (ω : Om) : 2 * la ω = dot M ω.1 := by
  unfold la
  rw [dot_eq, sumM]
  omega

lemma two_lb (ω : Om) : 2 * lb ω = dot V ω.1 := by
  unfold lb
  rw [dot_eq, sumV]
  omega

lemma two_tv (ω : Om) : 2 * tv ω = dot M ω.1 + lc ω * dot V ω.1 := by
  unfold tv
  have h1 := two_la ω
  have h2 := two_lb ω
  linear_combination h1 + lc ω * h2

/-- Flips all 14 signs. -/
def flipE : (Fin 14 → Bool) ≃ (Fin 14 → Bool) where
  toFun η k := !η k
  invFun η k := !η k
  left_inv η := funext fun k => Bool.not_not (η k)
  right_inv η := funext fun k => Bool.not_not (η k)

lemma dot_flip (w : Fin 14 → ℤ) (η : Fin 14 → Bool) : dot w (flipE η) = -dot w η := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show w k * sg (!η k) = -(w k * sg (η k))
  cases η k <;> simp [sg]

lemma tv_flip (η : Fin 14 → Bool) (β : Fin 7 → Bool) : tv (flipE η, β) = -tv (η, β) := by
  have h := two_tv (flipE η, β)
  have h' := two_tv (η, β)
  simp only [dot_flip] at h
  have e : lc (flipE η, β) = lc (η, β) := rfl
  rw [e] at h
  linarith

def flipAt (k : Fin 14) : (Fin 14 → Bool) ≃ (Fin 14 → Bool) :=
  Function.Involutive.toPerm (fun η => Function.update η k (!η k)) (by
    intro η
    funext m
    by_cases hm : m = k
    · subst hm; simp
    · simp [Function.update_of_ne hm] :
      Function.Involutive fun (η : Fin 14 → Bool) => Function.update η k (!η k))

lemma sum_sg_sg (k l : Fin 14) :
    ∑ η : Fin 14 → Bool, sg (η k) * sg (η l) = if k = l then 2 ^ 14 else 0 := by
  split_ifs with h
  · subst h
    have : ∀ η : Fin 14 → Bool, sg (η k) * sg (η k) = 1 := fun η => by cases η k <;> simp [sg]
    simp [this]
  · have hneg : ∀ η, sg ((flipAt k η) k) * sg ((flipAt k η) l) = -(sg (η k) * sg (η l)) := by
      intro η
      have hl : (flipAt k η) l = η l := by
        show Function.update η k (!η k) l = η l
        exact Function.update_of_ne (Ne.symm h) _ _
      have hk : (flipAt k η) k = !η k := by
        show Function.update η k (!η k) k = !η k
        simp
      rw [hl, hk]; cases η k <;> cases η l <;> simp [sg]
    have hs := Equiv.sum_comp (flipAt k) (fun η => sg (η k) * sg (η l))
    simp only [hneg, Finset.sum_neg_distrib] at hs
    linarith

lemma sum_dot_dot (a b : Fin 14 → ℤ) :
    ∑ η : Fin 14 → Bool, dot a η * dot b η = 2 ^ 14 * ∑ k, a k * b k := by
  have e : ∀ η : Fin 14 → Bool,
      dot a η * dot b η = ∑ k, ∑ l, a k * b l * (sg (η k) * sg (η l)) := by
    intro η; unfold dot; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∀ k l : Fin 14, ∑ η : Fin 14 → Bool, a k * b l * (sg (η k) * sg (η l)) =
      a k * b l * (if k = l then 2 ^ 14 else 0) := fun k l => by
    rw [← Finset.mul_sum, sum_sg_sg]
  calc ∑ η : Fin 14 → Bool, dot a η * dot b η
      = ∑ k, ∑ l, ∑ η : Fin 14 → Bool, a k * b l * (sg (η k) * sg (η l)) := by
        simp only [e]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, a k * b k * 2 ^ 14 := by
        simp only [e2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

lemma sum_lc1 : ∑ β : Fin 7 → Bool, lc ((fun _ => false), β) = 448 := by decide +kernel
lemma sum_lc2 : ∑ β : Fin 7 → Bool, lc ((fun _ => false), β) ^ 2 = 1792 := by decide +kernel
lemma lc_indep (η η' : Fin 14 → Bool) (β : Fin 7 → Bool) : lc (η, β) = lc (η', β) := rfl

lemma sMM : ∑ k, M k * M k = 547404134 := by decide
lemma sMV : ∑ k, M k * V k = -106393897 := by decide
lemma sVV : ∑ k, V k * V k = 26080060 := by decide

lemma sum_four_tv_sq : ∑ ω : Om, (2 * tv ω) ^ 2 = 2 ^ 21 * (V4 : ℤ) := by
  simp only [two_tv]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hβ : ∀ β : Fin 7 → Bool, ∑ η : Fin 14 → Bool, (dot M η + lc (η, β) * dot V η) ^ 2 =
      2 ^ 14 * (∑ k, M k * M k) + 2 * lc ((fun _ => false), β) * (2 ^ 14 * ∑ k, M k * V k) +
        lc ((fun _ => false), β) ^ 2 * (2 ^ 14 * ∑ k, V k * V k) := by
    intro β
    have e : ∀ η : Fin 14 → Bool, (dot M η + lc (η, β) * dot V η) ^ 2 =
        dot M η * dot M η + 2 * lc ((fun _ => false), β) * (dot M η * dot V η) +
          lc ((fun _ => false), β) ^ 2 * (dot V η * dot V η) := by
      intro η; rw [lc_indep η (fun _ => false) β]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_dot_dot]
  simp only [hβ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_lc2, sMM, sMV, sVV]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [sum_lc1]
  unfold V4
  norm_num

/-- The distribution of `t/σ`: each of the `2^21` outcomes has equal weight, the flip of all signs negates the value, and
the variance is one. -/
noncomputable def law : Renyi.Law Om where
  w _ := 1 / 2 ^ 21
  val ω := (tv ω : ℝ) / σ
  w_nonneg _ := by positivity
  sum_w := by
    rw [Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_prod]
    norm_num
  neg := Equiv.prodCongr flipE (Equiv.refl _)
  w_neg _ := rfl
  val_neg ω := by
    obtain ⟨η, β⟩ := ω
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    rw [tv_flip]; push_cast; ring
  var := by
    have h := congrArg (fun x : ℤ => (x : ℝ)) sum_four_tv_sq
    push_cast at h
    have hs := σ_sq
    have hσ := σ_pos
    rw [← Finset.mul_sum]
    have e : ∀ ω : Om, ((tv ω : ℝ) / σ) ^ 2 = (2 * (tv ω : ℝ)) ^ 2 / (4 * σ ^ 2) := fun ω => by
      field_simp; ring
    simp only [e, ← Finset.sum_div, h, hs]
    unfold V4
    norm_num

/-- The share `√(r'/(1 + r'))` of the deviation that the nonce carries before the dither, at `r' = 160`. -/
noncomputable def rho : ℝ := √(160 / 161)

lemma rho_sq : rho ^ 2 = 160 / 161 := Real.sq_sqrt (by norm_num)
lemma rho_nonneg : 0 ≤ rho := Real.sqrt_nonneg _
lemma rho_lt : rho < 1 := by
  rw [rho, Real.sqrt_lt' (by norm_num)]; norm_num

/-- The number of set bits among the lowest bits of a number. -/
def pop : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, k + 1 => x % 2 + pop (x / 2) k

/-- Whether `d` is a square modulo 43. -/
def sq43 (d : ℕ) : Bool := (List.range 43).any fun k => k * k % 43 == d % 43

/-- The entries of Paley's Hadamard matrix of order 44. -/
def Pal (a b : ℕ) : ℤ :=
  if a = b ∨ a = 0 then 1 else if b = 0 then -1 else if sq43 (b + 43 - a) then 1 else -1

/-- The mixing matrix: the product of Paley's matrix of order 44 with Sylvester's of order 256. -/
def Hd : Matrix (Fin 11264) (Fin 11264) ℤ := fun r c =>
  Pal (r.val / 256) (c.val / 256) *
    (if pop (r.val % 256 &&& c.val % 256) 8 % 2 = 0 then 1 else -1)

end Moulin.Proof.Nonce
