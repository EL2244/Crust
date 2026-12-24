import SeedEngine.Specified.Statement.Strings
import Common.Tools.StatDistBind
import Common.Tools.Product
/-! Uniform draws from products, and the number in a uniform string of bytes. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Strings
open Finset Function Classical Common
open scoped ENNReal

section Products
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A B : κ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]

theorem unif_pi : unif (∀ k, A k) = Subgaussian.pi fun k => unif (A k) := by
  ext y
  rw [Subgaussian.pi_apply, unif_apply, Fintype.card_pi, Nat.cast_prod,
    ENNReal.prod_inv_distrib fun i _ j _ _ => .inr (ENNReal.natCast_ne_top _)]
  exact prod_congr rfl fun k _ => (unif_apply _).symm

theorem mean_unif_pi (g : ∀ k, A k → ℝ≥0∞) : mean (unif (∀ k, A k)) (fun y => ∏ k, g k (y k)) = ∏ k, mean (unif (A k)) (g k) := by
  rw [unif_pi]
  simp only [mean, Subgaussian.pi_apply, ← prod_mul_distrib]
  exact Subgaussian.tsum_pi fun k b => unif (A k) b * g k b

theorem unif_pi_map (f : ∀ k, A k → B k) (h : ∀ k, (unif (A k)).map (f k) = unif (B k)) :
    (unif (∀ k, A k)).map (fun y k => f k (y k)) = unif (∀ k, B k) := by
  rw [unif_pi, unif_pi, ← Subgaussian.pi_map]
  exact congrArg _ (funext h)

theorem mean_unif_at (k : κ) (g : A k → ℝ≥0∞) : mean (unif (∀ k, A k)) (fun y => g (y k)) = mean (unif (A k)) g := by
  refine (mean_unif_congr (Equiv.piSplitAt k A) fun y => g y.1).trans ?_
  simp only [mean_unif_prod, mean_const]

omit [DecidableEq κ] in
theorem ind_forall (p : κ → Prop) : ind (∀ k, p k) = ∏ k, ind (p k) := by
  by_cases h : ∀ k, p k
  · rw [ind_pos h, prod_eq_one fun k _ => ind_pos (h k)]
  · obtain ⟨k, e⟩ := not_forall.1 h
    rw [ind_neg h, prod_eq_zero (mem_univ k) (ind_neg e)]
end Products

section Uniform
variable {V T : Type} [Fintype V] [Nonempty V] [Fintype T] [Nonempty T]

/-- Equal masses make a distribution uniform. -/
theorem eq_unif {p : PMF V} (h : ∀ x y, p x = p y) : p = unif V := by
  ext x
  have s := p.tsum_coe
  rw [tsum_fintype, sum_congr rfl fun y _ => h y x, sum_const, card_univ, nsmul_eq_mul] at s
  rw [unif_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact s)

theorem unif_snd : (unif (V × T)).map Prod.snd = unif T := ext_mean fun g => by simp [mean_unif_prod]

/-- The chance of an event is its share. -/
theorem mean_ind_toReal (E : T → Prop) : (mean (unif T) fun t => ind (E t)).toReal = #{t | E t} / Fintype.card T := by
  rw [mean_unif]
  simp only [ind, sum_boole, ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- A value to fall back on serves only on a rare set. -/
theorem near_of_fallback (f : V × T → V) (bad : T → Prop) (h : (unif (V × T)).map f = unif V) (v : V)
    (hf : ∀ u t, ¬ bad t → f (u, t) = f (v, t)) :
    statDist ((unif T).map fun t => f (v, t)) (unif V) ≤ (mean (unif T) fun t => ind (bad t)).toReal := by
  rw [← h, ← unif_snd (V := V), PMF.map_comp]
  refine (statDist_map_map ..).trans (ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_)
  rw [← mean_ind, mean_map]
  exact mean_ind_mono _ fun a _ ne => by_contra fun k => ne (hf a.1 a.2 k).symm
end Uniform

/-! ## Strings of bytes -/

/-- The mean over the numbers under `n`. -/
def avg (n : ℕ) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ := (∑ y ∈ range n, g y) / n

theorem mean_fin (n : ℕ) [NeZero n] (g : ℕ → ℝ≥0∞) : mean (unif (Fin n)) (fun y => g y) = avg n g := by
  rw [mean_unif, Fintype.card_fin, avg, Fin.sum_univ_eq_sum_range]

theorem sum_mod (M : ℕ) (g : ℕ → ℝ≥0∞) : ∀ k : ℕ, ∑ y ∈ range (k * M), g (y % M) = k * ∑ y ∈ range M, g y
  | 0 => by simp
  | k + 1 => by
    rw [add_mul, one_mul, sum_range_add, sum_mod M g k, Nat.cast_add, add_mul, Nat.cast_one, one_mul]
    exact congrArg _ (sum_congr rfl fun y hy => by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (mem_range.1 hy)])

theorem avg_mod {M k : ℕ} (hk : k ≠ 0) (g : ℕ → ℝ≥0∞) : avg (k * M) (fun y => g (y % M)) = avg M g := by
  rw [avg, avg, sum_mod, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hk) (ENNReal.natCast_ne_top _)]

/-- The part under `m` and the refused part. -/
theorem avg_split {n m : ℕ} (h : m ≤ n) (g : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    avg n (fun y => if y < m then g y else c) = (∑ y ∈ range m, g y + (n - m : ℕ) * c) / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [avg, sum_range_add, Nat.add_sub_cancel_left, sum_congr rfl fun y hy => if_pos (mem_range.1 hy),
    sum_congr (s₁ := range k) rfl fun y _ => if_neg (by omega), sum_const, card_range, nsmul_eq_mul]

/-- Uniform strings of `L` bytes. -/
def bytes (L : ℕ) : PMF (List (Fin 256)) := (unif (Fin L → Fin 256)).map List.ofFn

theorem mean_bytes (L : ℕ) (g : List (Fin 256) → ℝ≥0∞) :
    mean (bytes L) g = mean (unif (Fin L → Fin 256)) fun x => g (List.ofFn x) := mean_map ..

theorem length_bytes {L : ℕ} {w} (h : w ∈ (bytes L).support) : w.length = L := by
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact List.length_ofFn

theorem mean_bytes_add (a b : ℕ) (g : List (Fin 256) → ℝ≥0∞) :
    mean (bytes (a + b)) g = mean (bytes a) fun x => mean (bytes b) fun y => g (x ++ y) := by
  simp only [mean_bytes]
  rw [← mean_unif_congr (Fin.appendEquiv a b), mean_unif_prod]
  simp only [← List.ofFn_fin_append]
  rfl

theorem digits_ofFn : ∀ {L : ℕ} (x : Fin L → Fin 256),
    Nat.ofDigits 256 ((List.ofFn x).map Fin.val) = ∑ i : Fin L, (x i : ℕ) * 256 ^ (i : ℕ)
  | 0, _ => by simp
  | L + 1, x => by
    rw [List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, digits_ofFn, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)

/-- The number in a uniform string is uniform. -/
theorem mean_string {d : Rule} (ok : d.Ok) (g : ℕ → ℝ≥0∞) : mean (bytes d.bytes) (fun x => g (d.string x)) = avg (2 ^ d.bits) g := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ok.2.1
  have e : 256 ^ d.bytes = 2 ^ k * 2 ^ d.bits := by rw [← pow_add, add_comm, ← hk, pow_mul]; norm_num
  rw [← avg_mod (k := 2 ^ k) (by positivity), ← e, ← mean_fin, ← mean_unif_congr finFunctionFinEquiv, mean_bytes]
  refine mean_congr _ fun x _ => ?_
  rw [Rule.string, List.take_of_length_le (by simp), digits_ofFn, finFunctionFinEquiv_apply]

end SeedEngine.Specified.Proof.Strings
