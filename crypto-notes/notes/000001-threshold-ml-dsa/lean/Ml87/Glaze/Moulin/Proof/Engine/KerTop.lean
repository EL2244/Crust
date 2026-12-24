import Ml87.Glaze.Moulin.Proof.Engine.KerCount
import Ml87.Glaze.Moulin.Proof.Engine.KerLaw
import Ml87.Glaze.Moulin.Proof.Engine.KerThin
-- A copy of `Moulin.Proof.Engine.KerTop`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Base Moulin.Engine Moulin.Engine.Ker
noncomputable section
namespace Shared.Circuit
namespace Stock
namespace Moulin
namespace Four
namespace Ker
open Classical Finset Module
open scoped ENNReal
variable {G : Setup}

def _root_.Moulin.Engine.Ker.BindsA (A : Fin 6 → Fin 6 → O) : Prop :=
  ∀ d f : Fin 6 → O, (∀ i, In 16 (d i) ∧ In 16 (f i) ∧ Moulin.Engine.size (d i) ≤ 256 * 4600 ∧ Moulin.Engine.size (f i) ≤ 256 * 4600) →
    (∀ i, cen Q0 (∑ e, A i e * d e + f i) = 0) → d = 0 ∧ f = 0
def _root_.Moulin.Engine.Ker.BindsC (c : O) : Prop :=
  ∀ d f : O, Moulin.Engine.size d ≤ 128 * 256 * 4600 → Moulin.Engine.size f ≤ 128 * 256 * 4600 → cen Q0 (c * d + f) = 0 → d = 0 ∧ f = 0

theorem _root_.Moulin.Engine.Ker.ratio_pow_le {a N e : ℕ} (k : ℕ) (h : a * 2 ^ e ≤ N) (hN : 0 < N) :
    ((a : ℝ≥0∞) / (N : ℝ≥0∞)) ^ k ≤ 1 / 2 ^ (e * k) := by
  have h1 : (a : ℝ≥0∞) / N ≤ (2 ^ e)⁻¹ := by
    rw [ENNReal.div_le_iff (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N), ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))]
    exact_mod_cast h
  calc _ ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ ^ k := pow_le_pow_left₀ bot_le h1 k
    _ = 1 / 2 ^ (e * k) := by rw [one_div, ENNReal.inv_pow, ENNReal.inv_pow, pow_mul]

theorem _root_.Moulin.Engine.Ker.zero_of_cond {d : ℕ} (hd : d ∣ 16384) {k D F M : ℕ} {A : Fin k → Fin k → sub hd}
    (hA : ∀ x y : Fin k → sub hd, (∀ i, Box (basis hd) D (x i) ∧ Box (basis hd) F (y i)) →
      (∀ i, Null (basis hd) M (∑ e, A i e * x e + y i)) → x = 0 ∧ y = 0)
    (x y : Fin k → O) (hx : ∀ i, In d (x i) ∧ In d (y i) ∧ Moulin.Engine.size (x i) ≤ D ∧ Moulin.Engine.size (y i) ≤ F)
    (h : ∀ i, cen M (∑ e, (A i e : O) * x e + y i) = 0) : x = 0 ∧ y = 0 := by
  have := hA (fun i => ⟨x i, (hx i).1⟩) (fun i => ⟨y i, (hx i).2.1⟩)
    (fun i => ⟨(box_iff hd _).2 (hx i).2.2.1, (box_iff hd _).2 (hx i).2.2.2⟩)
    (fun i => (null_iff hd _).2 (by push_cast; exact h i))
  exact ⟨funext fun i => congrArg Subtype.val (congrFun this.1 i), funext fun i => congrArg Subtype.val (congrFun this.2 i)⟩

theorem _root_.Moulin.Engine.Ker.bindsA_le (H : Bytes → Out) : mean (lawH H (family fun _ : Fin 6 => family fun _ : Fin 6 => elt 16 (below Q0)))
    (fun A => if BindsA A then 0 else 1) ≤ 1 / 2 ^ 98304 := by
  have hd : (16 : ℕ) ∣ 16384 := by norm_num
  have hQ : Q0 - 1 + 1 = Q0 := by norm_num
  have h2 := lawOf_family_flat (ι := Fin 6) (fun x => PMF.pure (H x)) _ _ (lawOf_elt_below_basis _ hd Q0)
  have h3 := lawOf_family_flat (ι := Fin 6) (fun x => PMF.pure (H x)) _ _ h2
  rw [lawH_eq, h3, mean_map]
  refine le_trans (mean_mono _ fun A _ => ?_) ((matrix_le (basis hd) (turns hd) (thin_sixteen hd (Q0 - 1 + 1))
    (D := 256 * 4600) (F := 256 * 4600) (by norm_num)).trans ?_)
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · exact absurd (fun x y hxy heq => zero_of_cond hd h2 x y hxy fun i => heq i) h1
    · exact le_rfl
  · refine (ratio_pow_le (e := 16) _ (by norm_num) (by norm_num)).trans (le_of_eq ?_)
    rw [show 16 * (16384 / 16 * 6) = 98304 by norm_num]

theorem _root_.Moulin.Engine.Ker.bindsC_le (H : Bytes → Out) : mean (lawH H (elt 1 (below Q0))) (fun c => if BindsC c then 0 else 1) ≤
    1 / 2 ^ 98304 := by
  have hd : (1 : ℕ) ∣ 16384 := by norm_num
  have hQ : Q0 - 1 + 1 = Q0 := by norm_num
  have hin (x : O) : In 1 x := (In_iff hd).2 fun i h => absurd (one_dvd i) h
  rw [lawH_eq, lawOf_elt_below_basis _ hd Q0, mean_map]
  let e : (Fin 1 → Fin 1 → Fin (16384 / 1) → Fin (Q0 - 1 + 1)) ≃ (Fin (16384 / 1) → Fin (Q0 - 1 + 1)) :=
    (Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _)
  rw [← mean_flat_equiv e]
  refine le_trans (mean_mono _ fun A _ => ?_) ((matrix_le (basis hd) (turns hd) (k := 1) (by rw [hQ]; exact thin_one hd)
    (D := 128 * 256 * 4600) (F := 128 * 256 * 4600) (by norm_num)).trans ?_)
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · refine absurd (fun x y hx hy heq => ?_) h1
      have := zero_of_cond hd h2 (fun _ => x) (fun _ => y) (fun _ => ⟨hin x, hin y, hx, hy⟩) fun i => by
        rw [Fin.eq_zero i, Fin.sum_univ_one]
        exact heq
      exact ⟨congrFun this.1 0, congrFun this.2 0⟩
    · exact le_rfl
  · refine (ratio_pow_le (e := 6) _ (by norm_num) (by norm_num)).trans (le_of_eq ?_)
    rw [show 6 * (16384 / 1 * 1) = 98304 by norm_num]

theorem _root_.Moulin.Engine.Ker.mean_string_Ae (H : Bytes → Out) (g : (Fin 6 → Fin 6 → O) → ℝ≥0∞) : mean (lawH H (crs (G := G))) (fun s => g s.Ae) =
    mean (lawH H (family fun _ : Fin 6 => family fun _ : Fin 6 => elt 16 (below Q0))) g := by
  simp only [lawH_eq, crs, lawOf_bind, lawOf_pure, mean_bind, mean_pure, mean_const]
theorem _root_.Moulin.Engine.Ker.mean_string_ca (H : Bytes → Out) (g : O → ℝ≥0∞) : mean (lawH H (crs (G := G))) (fun s => g s.ca) =
    mean (lawH H (elt 1 (below Q0))) g := by
  simp only [lawH_eq, crs, lawOf_bind, lawOf_pure, mean_bind, mean_pure, mean_const]
end Ker
open Classical
open scoped ENNReal

theorem _root_.Moulin.Engine.kernels : Kernels := by
  intro G
  have split (s : Crs G) : ((if s.Binding then 0 else 1) : ℝ≥0∞) ≤
      (if Ker.BindsA s.Ae then 0 else 1) + (if Ker.BindsC s.ca then 0 else 1) := by
    by_cases hA : Ker.BindsA s.Ae
    · by_cases hC : Ker.BindsC s.ca
      · rw [if_pos (show s.Binding from ⟨hA, hC⟩)]; exact bot_le
      · rw [if_neg hC]; split_ifs <;> simp
    · rw [if_neg hA]; split_ifs <;> simp
  refine (mean_mono _ fun s _ => split s).trans ?_
  rw [mean_add, Ker.mean_string_Ae 0 fun A => if Ker.BindsA A then 0 else 1,
    Ker.mean_string_ca 0 fun c => if Ker.BindsC c then 0 else 1]
  refine (add_le_add (Ker.bindsA_le 0) (Ker.bindsC_le 0)).trans ?_
  have h2 : (1 : ℝ≥0∞) / 2 ^ 98304 ≤ 1 / 2 ^ 93000 / 2 := by
    rw [div_eq_mul_inv (1 / 2 ^ 93000), one_div, one_div, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_succ]
    exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (by norm_num)
  calc (1 : ℝ≥0∞) / 2 ^ 98304 + 1 / 2 ^ 98304 ≤ 1 / 2 ^ 93000 / 2 + 1 / 2 ^ 93000 / 2 := add_le_add h2 h2
    _ = 1 / 2 ^ 93000 := ENNReal.add_halves _
end Four
end Moulin
end Stock
end Shared.Circuit
