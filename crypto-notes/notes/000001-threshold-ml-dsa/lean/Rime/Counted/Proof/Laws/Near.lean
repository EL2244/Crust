import Rime.Counted.Proof.Laws.Cell
import Rime.Counted.Proof.Library.TightLaw
import Rime.Proof.ExpandA.HideHost
import Rime.Proof.ExpandA.MathNtt
import Rime.Proof.ExpandA.MathRare
open Common Cost
noncomputable section
set_option maxRecDepth 20000
set_option exponentiation.threshold 1500
namespace Rime.Counted.Laws
open Classical Function Common
open Rime
open Common (unif each)
open Rime.Wide (Full Poly Stream fill ntt intt rej)
open scoped ENNReal
variable {α β : Type} {δ ε : ℝ≥0∞}

def Nigh (p q : PMF α) (δ : ℝ≥0∞) : Prop := ∀ G : α → ℝ≥0∞, (∀ a, G a ≤ 1) → avg p G ≤ avg q G + δ
theorem Nigh.refl (p : PMF α) : Nigh p p δ := fun _ _ => le_self_add
theorem Nigh.map {p q : PMF α} (h : Nigh p q δ) (f : α → β) : Nigh (p.map f) (q.map f) δ := fun G u => by
  rw [avg_map, avg_map]; exact h _ fun _ => u _
theorem Nigh.bind {p q : PMF α} {k k' : α → PMF β} (h : Nigh p q δ) (e : ∀ a, Nigh (k a) (k' a) ε) : Nigh (p.bind k) (q.bind k') (δ + ε) := fun G u => by
  rw [avg_bind', avg_bind', ← add_assoc]
  refine (avg_mono _ fun a _ => e a G u).trans ?_
  rw [avg_add]
  exact add_le_add_left (h _ fun _ => avg_le_one _ u) _
theorem Nigh.each : ∀ {n : ℕ} {f g : Fin n → PMF α}, (∀ i, Nigh (f i) (g i) δ) → Nigh (Common.each n f) (Common.each n g) (n * δ)
  | 0, _, _, _ => Nigh.refl _
  | n + 1, f, g, h => by
    rw [Nat.cast_add_one, add_mul, one_mul, add_comm _ δ]
    exact (h 0).bind fun a => (Nigh.each fun i => h i.succ).map _
theorem nigh_sub {_ : Fintype α} [Nonempty α] (P : α → Prop) {_ : Fintype {a // P a}} [Nonempty {a // P a}] {S : Set α}
    (e : ∀ a, a ∈ S ↔ ¬ P a) (h : (unif α).toOuterMeasure S ≤ δ) : Nigh ((unif {a // P a}).map (·.1)) (unif α) δ := fun G u => by
  have m : avg (unif α) (fun a => if P a then 0 else 1) ≤ δ := by
    refine le_trans (le_of_eq ?_) h
    rw [PMF.toOuterMeasure_apply, avg]
    exact tsum_congr fun a => by by_cases c : P a <;> simp [c, Set.indicator, e]
  refine le_trans ?_ (add_le_add_right m _)
  rw [← Cost.Tight.avg_const (unif α) (avg _ G)]
  conv => rhs; lhs; rw [← Wide.Hid.mix P, avg_map, avg_bind']
  refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) ENNReal.tsum_add.le
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  by_cases c : P a
  · simp only [c, if_true, avg_map, add_zero, le_refl]
  · simp only [c, if_false]; exact (avg_le_one _ u).trans le_add_self
theorem nigh_full {i j} : Nigh ((@unif Full i _).map (·.1)) (@unif Wide.Stream j _) (1 / 2 ^ 1400) := by
  rw [unif_any (i := j)]
  refine nigh_sub (fun x => 256 ≤ (Wide.taken x).length) (fun _ => not_le.symm) (Wide.rare.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
theorem fill_law {i j} : ((@unif Wide.Poly i _).bind fun a => (@unif Full j _).map fun u => Wide.fill (ntt a) u.1) = (@unif Full j _).map (·.1) := by
  let t (y : Wide.Poly × Full) : Wide.Poly × Full := (intt (rej y.2.1), ⟨Wide.fill (ntt y.1) y.2.1, by rw [Wide.taken_fill]; exact y.2.2⟩)
  have inv : Involutive t := fun y => Prod.ext ((congrArg intt (Wide.rej_fill _ _)).trans (Wide.leftInverse _))
    (Subtype.ext (by simp only [t]; rw [Wide.rightInverse]; exact (Wide.fills _ _).2.2))
  have := snd_law (i := j) (l := unif (Wide.Poly × Full)) t (unif_bij inv.bijective)
  refine Eq.trans ?_ (congrArg (PMF.map (·.1)) this)
  rw [unif_pair, PMF.map_comp, PMF.map_bind]
  simp only [PMF.map_comp]; rfl
theorem card_keys {n : ℕ} {i : Fintype (B n × Fin 6 × Fin 5)} : @Fintype.card _ i = 256 ^ n * 30 := by
  rw [Subsingleton.elim i (instFintypeProd _ _), Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact congrArg (· * 30) ((congrArg (@Fintype.card (B n)) (Subsingleton.elim _ _)).trans (Whole.card_B n))
theorem card_spot {i : Fintype Wide.Spot} : @Fintype.card _ i = 2 ^ 256 * 30 := card_keys.trans (by norm_num)
theorem small : ((2 ^ 256 * 30 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 1400) + (6 : ℕ) * ((5 : ℕ) * (1 / 2 ^ 1400)) ≤ 1 / 2 ^ 1100 := by
  have e : (1 / 2 ^ 1100 : ℝ≥0∞) = (2 ^ 300 : ℕ) * (1 / 2 ^ 1400) := by
    rw [show 1400 = 300 + 1100 from rfl, pow_add, one_div, one_div, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, Nat.cast_pow,
      Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [e, ← mul_assoc, ← add_mul, ← Nat.cast_mul, ← Nat.cast_add]
  exact mul_le_mul_left (Nat.cast_le.2 (by norm_num)) _
end Rime.Counted.Laws
