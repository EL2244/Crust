import Quantum.Phases.Statement
import Quantum.Proof.UnrollLift
import Quantum.Puncture.Proof.Base
/-! # The copies of the bit: states, operations and the reading -/
noncomputable section
namespace Quantum.Phases
open Classical Common Matrix Puncture
open Textbook (M M_op M_shift)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem all_ne : (allBits false : Bits S) ≠ allBits true := fun h => by simpa [allBits] using congrArg Prod.snd h
theorem sum_twin {N : Type} [AddCommMonoid N] (F : (twin S).Basis → N) :
    ∑ z, F z = ∑ y, ∑ c, F (apart.symm (y, c)) := by
  rw [← Fintype.sum_prod_type']; exact Fintype.sum_equiv apart _ _ fun z => by simp
@[simp] theorem split_symm (y : S.Basis) (c : Bits S) : apart (apart.symm (y, c)) = (y, c) := Equiv.apply_symm_apply _ _
theorem onBits_copy (m : Matrix (Bits S) (Bits S) ℂ) (c : Bits S) (ψ : S.Basis → ℂ) :
    onBits m *ᵥ Unrolled.beside apart c ψ = ∑ c', m c' c • Unrolled.beside apart c' ψ := by
  funext z
  simp only [mulVec, dotProduct, onBits, Unrolled.beside, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_twin]; simp only [split_symm]
  rw [Finset.sum_eq_single (apart z).1 (fun y _ hy => Finset.sum_eq_zero fun c'' _ => by simp [Ne.symm hy]) (by simp)]
  rw [Finset.sum_eq_single c (fun c'' _ h => by simp [h]) (by simp)]
  rw [Finset.sum_eq_single (apart z).2 (fun c'' _ h => by simp [Ne.symm h]) (by simp)]
  simp
theorem onBits_mul (m m' : Matrix (Bits S) (Bits S) ℂ) : onBits m * onBits m' = onBits (m * m') := by
  ext z z'
  simp only [mul_apply, onBits]
  rw [sum_twin]; simp only [split_symm]
  rw [Finset.sum_eq_single (apart z).1 (fun y _ hy => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hy]) (by simp)]
  by_cases e : (apart z).1 = (apart z').1 <;> simp [e, mul_apply]
theorem onBits_one : onBits (1 : Matrix (Bits S) (Bits S) ℂ) = 1 := by
  ext z z'
  have : z = z' ↔ (apart z).1 = (apart z').1 ∧ (apart z).2 = (apart z').2 :=
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨a, b⟩ => apart.injective (Prod.ext a b)⟩
  simp only [onBits, one_apply, this]; split_ifs <;> tauto
theorem onBits_sub (m m' : Matrix (Bits S) (Bits S) ℂ) : onBits (m - m') = onBits m - onBits m' := by
  ext z z'; simp only [onBits, Matrix.sub_apply]; split_ifs <;> simp
theorem onBits_conj (m : Matrix (Bits S) (Bits S) ℂ) : (onBits m)ᴴ = onBits mᴴ := by
  ext z z'; simp only [conjTranspose_apply, onBits, eq_comm (a := (apart z').1)]; split_ifs <;> simp
theorem minus_conj : (minus : Matrix (Bits S) (Bits S) ℂ)ᴴ = minus := by
  ext c c'; simp only [conjTranspose_apply, minus, eq_comm (a := c')]; split_ifs <;> simp_all
theorem minus_mul : (minus : Matrix (Bits S) (Bits S) ℂ) * minus = minus := by
  ext c c''
  simp only [mul_apply, minus]
  have two (F : Bits S → ℂ) (hF : ∀ c', ¬ (c' = allBits false ∨ c' = allBits true) → F c' = 0) : ∑ c', F c' = F (allBits false) + F (allBits true) := by
    rw [← Finset.sum_subset (Finset.subset_univ {allBits false, allBits true}) fun c' _ h => hF c' (by simpa using h),
      Finset.sum_pair all_ne]
  rw [two _ fun c' h => by simp [h]]
  have ne := (all_ne (S := S))
  by_cases a : c = allBits false ∨ c = allBits true <;> by_cases b : c'' = allBits false ∨ c'' = allBits true
  · rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp [ne, Ne.symm ne] <;> ring
  all_goals simp [a, b]
theorem read_keeps : ∑ o, (readBit (S := S) o)ᴴ * readBit o = 1 := by
  rw [Fin.sum_univ_two]
  simp only [readBit, conjTranspose_sub, conjTranspose_one, onBits_conj, minus_conj]
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, onBits_mul, minus_mul]; abel
theorem mass_copy_add (x y : S.Basis → ℂ) : mass (copy false x + copy true y) = mass x + mass y := by
  have ne := all_ne (S := S)
  unfold mass copy Unrolled.beside
  rw [sum_twin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, split_symm]
  rw [← Finset.sum_subset (Finset.subset_univ {allBits false, allBits true}) fun c _ h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [h.1, h.2], Finset.sum_pair ne]
  simp [ne, Ne.symm ne]
theorem copy_sub (b : Bool) (x y : S.Basis → ℂ) : copy b (x - y) = copy b x - copy b y := by
  funext z; simp only [copy, Unrolled.beside, Pi.sub_apply]; split_ifs <;> simp
theorem copy_smul (b : Bool) (c : ℂ) (x : S.Basis → ℂ) : copy b (c • x) = c • copy b x := by
  funext z; simp only [copy, Unrolled.beside, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
theorem minus_copy (b : Bool) (x : S.Basis → ℂ) :
    onBits minus *ᵥ copy b x = ((1 / 2 : ℂ)) • (copy b x - copy (!b) x) := by
  have ne := all_ne (S := S)
  unfold copy
  rw [onBits_copy, ← Finset.sum_subset (Finset.subset_univ {allBits false, allBits true}) fun c _ h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [minus, h.1, h.2], Finset.sum_pair ne]
  cases b <;> simp [minus, ne, Ne.symm ne, smul_sub, sub_eq_add_neg, add_comm, neg_smul]
theorem read_pair (u v : S.Basis → ℂ) : M (readBit 1 *ᵥ pair u v) = M (u - v) * .ofReal (1 / 4) := by
  have e : readBit 1 *ᵥ pair u v = ((2 * √2 : ℝ)⁻¹ : ℂ) • (copy false (u - v) + copy true (-(u - v))) := by
    simp only [readBit, pair, mulVec_smul, mulVec_add, minus_copy, Bool.not_false, Bool.not_true, smul_add, smul_smul, copy_sub]
    have : ((√2 : ℝ)⁻¹ : ℂ) * (1 / 2) = ((2 * √2 : ℝ)⁻¹ : ℂ) := by push_cast; ring
    rw [this, ← smul_add]
    congr 1
    funext z; simp only [copy, Unrolled.beside, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    split_ifs <;> ring
  have m := mass_copy_add (u - v) (-(u - v))
  have mn : mass (-(u - v)) = mass (u - v) := by unfold mass; exact Finset.sum_congr rfl fun z _ => by rw [Pi.neg_apply, norm_neg]
  rw [e, M, M, ← ENNReal.ofReal_mul (mass_nonneg _), mass_smul, m, mn]
  congr 1
  have : ‖((2 * √2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 / 8 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [this]; ring
/-- The input x with the bit b. -/
def tag (x : S.X) (b : Bool) : (twin S).X := Prod.mk x b
theorem shift_copy (l : Finset (Fin S.K)) (w : (twin S).X → (twin S).V) (b : Bool) (ψ : S.Basis → ℂ) :
    (shift l w (copy b ψ) : (twin S).Basis → ℂ) = copy b (shift l (fun x => w (tag x b)) ψ) := by
  funext z
  unfold copy Unrolled.beside
  by_cases c : (apart z).2 = allBits b
  · have ci (i) : (z.1 i).2 = b := congrFun (congrArg Prod.fst c) i
    simp only [shift, apart, Equiv.coe_fn_mk] at c ⊢
    simp only [c, if_true]
    congr 1
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    show (if i ∈ l then z.2.1 i - w (z.1 i) else z.2.1 i) = if i ∈ l then z.2.1 i - w (tag (z.1 i).1 b) else z.2.1 i
    have : z.1 i = tag (z.1 i).1 b := by rw [← ci i]; rfl
    rw [← this]
  · simp only [shift, apart, Equiv.coe_fn_mk] at c ⊢
    simp only [c, if_false]
theorem shift_pair (l : Finset (Fin S.K)) (w : (twin S).X → (twin S).V) (u v : S.Basis → ℂ) :
    (shift l w (pair u v) : (twin S).Basis → ℂ) = pair (shift l (fun x => w (tag x false)) u) (shift l (fun x => w (tag x true)) v) := by
  simp only [pair, shift_smul, shift_add, shift_copy]
theorem widen_pair {m : ℕ} (op : Matrix S.Basis S.Basis ℂ) (u v : S.Basis → ℂ) :
    Unrolled.widen apart op *ᵥ pair u v = pair (op *ᵥ u) (op *ᵥ v) := by
  simp only [pair, mulVec_smul, mulVec_add, copy, Unrolled.widen_mulVec]

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (halt : σ → Q → Prop)
/-- The squared distance of the two runs over their leaves: the end and the calls in halt. -/
def gap : Tree S Q R α → σ → (S.Basis → ℂ) → (S.Basis → ℂ) → ε → ℝ≥0∞
  | .ret _, _, u, v, _ => M (u - v)
  | .draw p k, s, u, v, e => ∑' b, p b * gap (k b) s u v e
  | .ask x k, s, u, v, e => if halt s x then M (u - v) else ∑' r, lawWith E (h false x s) e r * gap (k r.1.1) r.1.2 u v r.2
  | .act _ op k, s, u, v, e => ∑ o, gap (k o) s (op o *ᵥ u) (op o *ᵥ v) e
  | .layer l f k, s, u, v, e => gap k s (shift l (adds val (h false) f s e) u) (shift l (adds val (h true) f s e) v) e
/-- The chance of reading |0> - |1> is a quarter of the gap. -/
theorem dual_gap (t : Tree S Q R α) (s u v e) :
    fm (S := twin S) E val (dual h halt t s) (Textbook.ind (· = true)) (pair u v) e = gap E val h halt t s u v e * .ofReal (1 / 4) := by
  have leaf (u v : S.Basis → ℂ) : ∑ o : Fin 2, Textbook.ind (· = true) (decide (o = 1)) * M (readBit o *ᵥ pair u v) = M (u - v) * .ofReal (1 / 4) := by
    rw [Fin.sum_univ_two]; simp [Textbook.ind, read_pair]
  induction t generalizing s u v e with
  | ret a =>
    rw [dual, gap]
    simp only [fm_act, fm_ret, leaf]
  | draw p k ih => simp only [dual, gap, fm_draw, ih, ← ENNReal.tsum_mul_right, mul_assoc]
  | ask x k ih =>
    simp only [dual, gap]; split_ifs
    · simp only [fm_act, fm_ret, leaf]
    · simp only [fm_after, ih, ← ENNReal.tsum_mul_right, mul_assoc]
  | act m op k ih => simp only [dual, gap, fm_act, widen_pair (m := m), ih, Finset.sum_mul]
  | layer l f k ih =>
    rw [dual, gap, fm_layer, ← ih]
    congr 1
    exact shift_pair l _ u v
end Quantum.Phases
