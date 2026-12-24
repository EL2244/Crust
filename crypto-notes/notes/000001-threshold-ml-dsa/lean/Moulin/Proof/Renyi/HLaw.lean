import Moulin.Model.Renyi.Defs
import Moulin.Proof.Renyi.HTabDefs

open Finset

namespace Moulin.Proof.Renyi.H

def sg (b : Bool) : ℤ := if b then 1 else -1
def bt (b : Bool) : ℤ := if b then 1 else 0

def row (i : Fin 4) (k : Fin 14) : ℤ := (Htab.rows.getD i []).getD k 0

def dotR (i : Fin 4) (η : Fin 14 → Bool) : ℤ := ∑ k, row i k * sg (η k)

abbrev Om := (Fin 14 → Bool) × (Fin 3 → Bool)

def tv (ω : Om) : ℤ :=
  dotR 0 ω.1 + bt (ω.2 0) * ((dotR 1 ω.1 - dotR 0 ω.1) + bt (ω.2 1) * ((dotR 2 ω.1 - dotR 1 ω.1) +
    bt (ω.2 2) * (dotR 3 ω.1 - dotR 2 ω.1)))

def sel (β : Fin 3 → Bool) : Fin 4 :=
  if β 0 = false then 0 else if β 1 = false then 1 else if β 2 = false then 2 else 3

lemma tv_eq (ω : Om) : tv ω = dotR (sel ω.2) ω.1 := by
  obtain ⟨η, β⟩ := ω
  unfold tv sel
  cases h0 : β 0 <;> cases h1 : β 1 <;> cases h2 : β 2 <;> simp [bt, h0, h1, h2] <;> ring

def V : ℕ := Htab.V

noncomputable def σ : ℝ := √((V : ℝ) / 2)

lemma V_pos : (0 : ℝ) < V := by unfold V Htab.V; norm_num
lemma σ_sq : σ ^ 2 = (V : ℝ) / 2 := Real.sq_sqrt (by have := V_pos; positivity)
lemma σ_pos : 0 < σ := Real.sqrt_pos.2 (by have := V_pos; positivity)

def flipE : (Fin 14 → Bool) ≃ (Fin 14 → Bool) where
  toFun η k := !η k
  invFun η k := !η k
  left_inv η := funext fun k => Bool.not_not (η k)
  right_inv η := funext fun k => Bool.not_not (η k)

lemma flipE_apply (η : Fin 14 → Bool) (k : Fin 14) : flipE η k = !η k := rfl

def flipAt (k : Fin 14) : (Fin 14 → Bool) ≃ (Fin 14 → Bool) :=
  Function.Involutive.toPerm (fun η => Function.update η k (!η k)) (by
    intro η
    funext m
    by_cases hm : m = k
    · subst hm; simp
    · simp [Function.update_of_ne hm] :
      Function.Involutive fun (η : Fin 14 → Bool) => Function.update η k (!η k))

lemma dotR_flip (i : Fin 4) (η : Fin 14 → Bool) : dotR i (flipE η) = -dotR i η := by
  unfold dotR
  simp only [flipE_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases η k <;> simp [sg]

lemma tv_neg (η : Fin 14 → Bool) (β : Fin 3 → Bool) : tv (flipE η, β) = -tv (η, β) := by
  rw [tv_eq, tv_eq]; exact dotR_flip _ _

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

lemma sum_dotR_sq (i : Fin 4) :
    ∑ η : Fin 14 → Bool, dotR i η ^ 2 = 2 ^ 14 * ∑ k, row i k ^ 2 := by
  have e : ∀ η : Fin 14 → Bool,
      dotR i η ^ 2 = ∑ k, ∑ l, row i k * row i l * (sg (η k) * sg (η l)) := by
    intro η; unfold dotR; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∀ k l : Fin 14, ∑ η : Fin 14 → Bool, row i k * row i l * (sg (η k) * sg (η l)) =
      row i k * row i l * (if k = l then 2 ^ 14 else 0) := fun k l => by
    rw [← Finset.mul_sum, sum_sg_sg]
  calc ∑ η : Fin 14 → Bool, dotR i η ^ 2
      = ∑ k, ∑ l, ∑ η : Fin 14 → Bool, row i k * row i l * (sg (η k) * sg (η l)) := by
        simp only [e]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, row i k * row i k * 2 ^ 14 := by
        simp only [e2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

lemma sum_sel {M : Type} [AddCommMonoid M] (g : Fin 4 → M) :
    ∑ β : Fin 3 → Bool, g (sel β) = 4 • g 0 + 2 • g 1 + g 2 + g 3 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := sel) (t := univ) (fun _ _ => mem_univ _)]
  have c : ∀ i : Fin 4, (univ.filter fun β : Fin 3 → Bool => sel β = i).card =
      [4, 2, 1, 1].getD i 0 := by decide
  simp only [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β hβ =>
    congrArg g (Finset.mem_filter.1 hβ).2, Finset.sum_const, c, Fin.sum_univ_four]
  simp

lemma sum_om {M : Type} [AddCommMonoid M] (f : ℤ → M) :
    ∑ ω : Om, f (tv ω) = 4 • ∑ η, f (dotR 0 η) + 2 • ∑ η, f (dotR 1 η) + ∑ η, f (dotR 2 η) +
      ∑ η, f (dotR 3 η) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [tv_eq]
  exact sum_sel (fun i => ∑ η, f (dotR i η))

lemma rows_sq : 4 * ∑ k, row 0 k ^ 2 + 2 * ∑ k, row 1 k ^ 2 + ∑ k, row 2 k ^ 2 + ∑ k, row 3 k ^ 2
    = 4 * (V : ℤ) := by decide

noncomputable def law : Law Om where
  w _ := 1 / 2 ^ 17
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
    rw [tv_neg]; push_cast; ring
  var := by
    have h := sum_om (fun t : ℤ => ((t : ℝ) / σ) ^ 2)
    rw [← Finset.mul_sum, h]
    have hr : ∀ i : Fin 4, ∑ η : Fin 14 → Bool, ((dotR i η : ℝ) / σ) ^ 2 =
        2 ^ 14 * (∑ k, (row i k : ℝ) ^ 2) / σ ^ 2 := by
      intro i
      have := congrArg (fun x : ℤ => (x : ℝ)) (sum_dotR_sq i)
      push_cast at this
      simp only [div_pow, ← Finset.sum_div, this]
      norm_num
    simp only [hr, nsmul_eq_mul, σ_sq]
    have hq := congrArg (fun x : ℤ => (x : ℝ)) rows_sq
    push_cast at hq
    have := V_pos
    field_simp
    linear_combination hq

noncomputable def rho : ℝ := √(160 / 161)

lemma rho_sq : rho ^ 2 = 160 / 161 := Real.sq_sqrt (by norm_num)
lemma rho_lt : rho < 1 := by
  rw [rho, Real.sqrt_lt' (by norm_num)]; norm_num

end Moulin.Proof.Renyi.H
