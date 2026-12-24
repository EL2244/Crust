import MoulinMajority.Model.Field
open MoulinMajority.Check
noncomputable section
namespace MoulinMajority
open Classical Finset Polynomial
open Common (q Fq)
open Moulin.Engine (nth)

theorem card_F8 : Fintype.card Kq = q ^ 16 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr coordsq.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]
theorem nth_fin {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (c : Fin n) : nth v c = v c := by simp [nth]
theorem nth_eq {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (i : ℕ) : nth v i = if h : i < n then v ⟨i, h⟩ else 0 := rfl
theorem wide_narrow (x : Kp × Kq) : wide (narrow x) = x := by
  simp only [wide, narrow, nth_fin]
  exact Prod.ext (coords.symm_apply_apply x.1) (coordsq.symm_apply_apply x.2)
theorem narrow_wide (v : Vals) : narrow (wide v) = cut (8, 16) v := by
  funext i
  simp only [narrow, wide, cut, ofCoords, LinearEquiv.apply_symm_apply, nth_eq]
  ext <;> simp only [dite_eq_ite]
theorem narrow_injective : Function.Injective narrow := fun x y h => by
  rw [← wide_narrow x, h, wide_narrow]

def wideAdd : Vals →+ Kp × Kq where
  toFun := wide
  map_zero' := by simp only [wide]; exact Prod.ext (map_zero ofCoords) (map_zero coordsq.symm)
  map_add' v w := Prod.ext (map_add ofCoords (fun c : Fin 8 => (v c).1) (fun c : Fin 8 => (w c).1))
    (map_add coordsq.symm (fun c : Fin 16 => (v c).2) (fun c : Fin 16 => (w c).2))
theorem wide_add (v w : Vals) : wide (v + w) = wide v + wide w := wideAdd.map_add v w
theorem wide_zero : wide 0 = 0 := wideAdd.map_zero
theorem wide_neg (v : Vals) : wide (-v) = -wide v := wideAdd.map_neg v
theorem wide_sub (v w : Vals) : wide (v - w) = wide v - wide w := wideAdd.map_sub v w
theorem wide_sum {ι : Type} (s : Finset ι) (v : ι → Vals) : wide (∑ i ∈ s, v i) = ∑ i ∈ s, wide (v i) :=
  map_sum wideAdd v s
theorem wide_smul (c : Twin) (v : Vals) : wide (c • v) = (c.1 • (wide v).1, c.2 • (wide v).2) :=
  Prod.ext (map_smul ofCoords c.1 (fun k : Fin 8 => (v k).1)) (map_smul coordsq.symm c.2 (fun k : Fin 16 => (v k).2))
def narrowAdd : Kp × Kq →+ Vals where
  toFun := narrow
  map_zero' := by funext i; simp [narrow, nth_eq]
  map_add' x y := by funext i; simp only [narrow, Prod.fst_add, Prod.snd_add, map_add, nth_eq, Pi.add_apply]; ext <;> split_ifs <;> simp
theorem narrowAdd_apply (x : Kp × Kq) : narrowAdd x = narrow x := rfl
theorem narrow_add (x y : Kp × Kq) : narrow (x + y) = narrow x + narrow y := narrowAdd.map_add x y
theorem narrow_zero : narrow 0 = 0 := narrowAdd.map_zero
theorem narrow_sum {ι : Type} (s : Finset ι) (x : ι → Kp × Kq) : narrow (∑ i ∈ s, x i) = ∑ i ∈ s, narrow (x i) :=
  map_sum narrowAdd x s
theorem narrow_smul (c : Twin) (x : Kp × Kq) : narrow (c.1 • x.1, c.2 • x.2) = c • narrow x := by
  funext i; simp only [narrow, map_smul, nth_eq, Pi.smul_apply]; ext <;> split_ifs <;> simp

def cutL (n : ℕ × ℕ) : Vals →ₗ[Twin] Vals where
  toFun := cut n
  map_add' v w := by funext i; simp only [cut, Pi.add_apply]; ext <;> split_ifs <;> simp
  map_smul' c v := by funext i; simp only [cut, Pi.smul_apply, RingHom.id_apply]; ext <;> split_ifs <;> simp
theorem cutL_apply (n : ℕ × ℕ) (v : Vals) : cutL n v = cut n v := rfl
def skipL (n : ℕ × ℕ) : Vals →ₗ[Twin] Vals where
  toFun := skip n
  map_add' v w := by funext i; simp [skip]
  map_smul' c v := by funext i; ext <;> simp [skip]
theorem skipL_apply (n : ℕ × ℕ) (v : Vals) : skipL n v = skip n v := rfl
theorem cat_add (n : ℕ × ℕ) (x x' y y' : Vals) : cat n (x + x') (y + y') = cat n x y + cat n x' y' := by
  funext i; simp only [cat, Pi.add_apply]; ext <;> split_ifs <;> simp
theorem cat_zero (n : ℕ × ℕ) : cat n 0 0 = 0 := by
  funext i; simp only [cat, Pi.zero_apply]; ext <;> split_ifs <;> simp
theorem cat_smul (n : ℕ × ℕ) (c : Twin) (x y : Vals) : cat n (c • x) (c • y) = c • cat n x y := by
  funext i; simp only [cat, Pi.smul_apply]; ext <;> split_ifs <;> simp
theorem cut_cat (n : ℕ × ℕ) (x y : Vals) : cut n (cat n x y) = cut n x := by
  funext i; simp only [cut, cat]; ext <;> split_ifs <;> simp
theorem skip_cat (n : ℕ × ℕ) (x y : Vals) : skip n (cat n x y) = y := by
  funext i; simp [skip, cat]
theorem cat_cut_skip (n : ℕ × ℕ) (v : Vals) : cat n (cut n v) (skip n v) = v := by
  funext i; simp only [cat, cut, skip]; ext <;> split_ifs with h1 h2 <;> simp <;> congr 2 <;> omega
theorem cut_cut (m n : ℕ × ℕ) (v : Vals) : cut m (cut n v) = cut (min m.1 n.1, min m.2 n.2) v := by
  funext i; simp only [cut, lt_min_iff]; ext <;> split_ifs <;> simp_all
theorem skip_skip (m n : ℕ × ℕ) (v : Vals) : skip m (skip n v) = skip (n.1 + m.1, n.2 + m.2) v := by
  funext i; simp [skip, add_assoc]
theorem cut_narrow {n : ℕ × ℕ} (h1 : 8 ≤ n.1) (h2 : 16 ≤ n.2) (x : Kp × Kq) : cut n (narrow x) = narrow x := by
  funext i; simp only [cut, narrow, nth_eq]; ext <;> split_ifs <;> first | rfl | omega
theorem skip_narrow (x : Kp × Kq) : skip (8, 16) (narrow x) = 0 := by
  funext i; simp only [skip, narrow, nth_eq]; ext <;> simp
theorem wide_cut {n : ℕ × ℕ} (h1 : 8 ≤ n.1) (h2 : 16 ≤ n.2) (v : Vals) : wide (cut n v) = wide v := by
  have e : ((min (8, 16).1 n.1, min (8, 16).2 n.2) : ℕ × ℕ) = (8, 16) := by simp [h1, h2]
  rw [← wide_narrow (wide (cut n v)), narrow_wide, cut_cut, e, ← narrow_wide, wide_narrow]

theorem wide_fitSum (n : ℕ × ℕ) (r : Kp × Kq) (v : Vals) : wide (fitSum n r v) = wide (skip n v) +
    (∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + 1), ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + 1)) := wide_narrow _
def fitSumL (n : ℕ × ℕ) (r : Kp × Kq) : Vals →ₗ[Twin] Vals where
  toFun := fitSum n r
  map_add' v w := by
    simp only [fitSum, ← narrow_add]; congr 1
    rw [← skipL_apply, map_add, skipL_apply, skipL_apply, wide_add]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib] <;> abel
  map_smul' c v := by
    simp only [fitSum, RingHom.id_apply, ← narrow_smul]; congr 1
    rw [← skipL_apply, map_smul, skipL_apply, wide_smul]
    ext <;> simp [smul_add, Finset.smul_sum, mul_smul]
theorem fitSumL_apply (n : ℕ × ℕ) (r : Kp × Kq) (v : Vals) : fitSumL n r v = fitSum n r v := rfl
theorem cut_fitSum {m : ℕ × ℕ} (h1 : 8 ≤ m.1) (h2 : 16 ≤ m.2) (n : ℕ × ℕ) (r : Kp × Kq) (v : Vals) :
    cut m (fitSum n r v) = fitSum n r v := cut_narrow h1 h2 _
end MoulinMajority
