import Refine.Freshet.Statement.Prepare.Caught
import RangeKeys.Proof.Decode
/-! # Uniform weights in blocks, and weighted sums of values on polynomials -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Polynomial Finset
open scoped ENNReal
open _root_.RangeKeys.Progress (linear_le score_le all_le)

/-- Distinct places of a uniform vector are uniform. -/
theorem mean_comp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {f : κ → ι} (hf : f.Injective)
    (G : (κ → Fq) → ℝ≥0∞) : mean (unif (ι → Fq)) (fun W => G (W ∘ f)) = mean (unif (κ → Fq)) G := by
  have a (W : ι → Fq) : mean (unif (κ → Fq)) G = mean (unif (κ → Fq)) fun t => G (W ∘ f + t) := by
    conv_lhs => rw [← unif_map_add (W ∘ f), mean_map]
  rw [← mean_const (unif (ι → Fq)) (mean (unif (κ → Fq)) G), mean_congr _ fun W _ => a W, mean_comm,
    ← mean_const (unif (κ → Fq)) (mean (unif (ι → Fq)) fun W => G (W ∘ f))]
  refine mean_congr _ fun t _ => ?_
  obtain ⟨V, rfl⟩ := hf.surjective_comp_right t
  conv_lhs => rw [← unif_map_add V, mean_map]
  exact mean_congr _ fun W _ => congrArg G (funext fun k => add_comm _ _)
theorem ofFn_at {n k : ℕ} (W : Fin n → Fq) (h : k < n) : (List.ofFn W)[k]! = W ⟨k, h⟩ := by
  rw [getElem!_pos _ k (by simpa using h), List.getElem_ofFn]
/-- Events on disjoint blocks of c weights. -/
theorem blocks_le {n o c R : ℕ} (hn : o + c * R ≤ n) {b : ℝ≥0∞} (P : ℕ → (ℕ → Fq) → Prop)
    (near : ∀ r w w', (∀ k < c, w k = w' k) → P r w → P r w')
    (one : ∀ r, mean (unif (Fin c → Fq)) (fun V => ind (P r ((List.ofFn V)[·]!))) ≤ b) :
    mean (unif (Fin n → Fq)) (fun W => ind (∀ r < R, P r fun k => (List.ofFn W)[o + c * r + k]!)) ≤ b ^ R := by
  have lt (r : Fin R) (k : Fin c) : o + c * r + k < n := by
    have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt r.isLt); have := k.isLt; rw [Nat.mul_succ] at *; omega
  let f (x : Fin R × Fin c) : Fin n := ⟨o + c * x.1 + x.2, lt _ _⟩
  have hf : f.Injective := fun x y e => finProdFinEquiv.injective (Fin.ext (by
    have := congrArg Fin.val e
    simp only [f, finProdFinEquiv_apply_val] at this ⊢; omega))
  refine le_trans (mean_ind_mono _ (E' := fun W => ∀ r : Fin R, P r ((List.ofFn fun k => (W ∘ f) (r, k))[·]!))
    fun W _ h r => near _ _ _ (fun k hk => ?_) (h r r.isLt)) ?_
  · rw [ofFn_at _ hk, ofFn_at _ (lt r ⟨k, hk⟩)]; rfl
  rw [mean_comp hf fun t => ind (∀ r : Fin R, P r ((List.ofFn fun k => t (r, k))[·]!))]
  refine (mean_unif_congr (Equiv.curry (Fin R) (Fin c) Fq) fun t => ind (∀ r : Fin R, P r ((List.ofFn (t r))[·]!))).le.trans ?_
  convert all_le (fun (r : Fin R) (V : Fin c → Fq) => P r ((List.ofFn V)[·]!)) fun r => one r

/-- The sum of α(a) β(k) times value k of chunk a, in any space. -/
def combo {M : Type} [AddCommMonoid M] [Module Fq M] (w : ℕ → Fq) (K len : ℕ) (P : ℕ → M) : M :=
  ∑ a ∈ range ((len + K - 1) / K), ∑ k ∈ range (min K (len - K * a)), (w (K + a) * w k) • P (K * a + k)
section
variable {M : Type} [AddCommGroup M] [Module Fq M] {K len : ℕ} {P : ℕ → M}
theorem combo_near {w w' : ℕ → Fq} (h : ∀ k < weightCount len K, w k = w' k) : combo w K len P = combo w' K len P :=
  sum_congr rfl fun a ha => sum_congr rfl fun k hk => by
    have := mem_range.1 ha; have := mem_range.1 hk
    rw [h _ (by unfold weightCount; omega), h k (by unfold weightCount; omega)]
theorem combo_mem {S : Submodule Fq M} (h : ∀ a < len, P a ∈ S) (w : ℕ → Fq) : combo w K len P ∈ S :=
  S.sum_mem fun _ _ => S.sum_mem fun _ hk => S.smul_mem _ (h _ (by have := mem_range.1 hk; omega))
theorem combo_map {N : Type} [AddCommGroup N] [Module Fq N] (φ : M →ₗ[Fq] N) (w : ℕ → Fq) :
    φ (combo w K len P) = combo w K len fun a => φ (P a) := by simp only [combo, map_sum, map_smul]
end
theorem combo_le {K len a₀ : ℕ} (hK : 0 < K) (ha : a₀ < len) {u : ℕ → Fq} (h : u a₀ ≠ 0) (m : Fq) :
    mean (unif (Fin (weightCount len K) → Fq)) (fun V => ind (m + combo ((List.ofFn V)[·]!) K len u = 0)) ≤ 2 / q := by
  set A := (len + K - 1) / K with hA
  have lt : a₀ / K < A := by
    have := Nat.add_div_right a₀ hK
    exact Nat.lt_of_succ_le (this.symm.trans_le (Nat.div_le_div_right (by omega)))
  let U (a : Fin A) (k : Fin K) : Fq := if K * a + k < len then u (K * a + k) else 0
  have hU : U ⟨a₀ / K, lt⟩ ⟨a₀ % K, Nat.mod_lt _ hK⟩ ≠ 0 := by simpa only [U, Nat.div_add_mod, if_pos ha] using h
  let e : (Fin A → Fq) × (Fin K → Fq) ≃ (Fin (K + A) → Fq) := (Equiv.prodComm _ _).trans (Fin.appendEquiv K A)
  refine le_trans (le_of_eq ?_) (score_le U hU m)
  refine (mean_unif_congr e _).symm.trans ?_
  convert rfl using 3 with w
  refine congrArg (fun y => ind (m + y = 0)) (Eq.symm ?_)
  rw [combo, Finset.sum_range]
  refine sum_congr rfl fun a _ => ?_
  have ea : (List.ofFn (e w))[K + a.val]! = w.1 a := (ofFn_at _ (Nat.add_lt_add_left a.isLt K)).trans (Fin.append_right w.2 w.1 a)
  have ek (k : Fin K) : (List.ofFn (e w))[k.val]! = w.2 k := (ofFn_at _ (k.isLt.trans_le (Nat.le_add_right K A))).trans (Fin.append_left w.2 w.1 k)
  rw [mul_sum, show range (min K (len - K * a)) = (range K).filter (K * a + · < len) from
    Finset.ext fun k => by simp only [mem_range, mem_filter]; omega, sum_filter, Finset.sum_range]
  refine sum_congr rfl fun k _ => ?_
  simp only [U, smul_eq_mul]
  split
  · exact (congrArg₂ (fun x y => x * y * u (K * a + k)) ea (ek k)).trans (mul_assoc ..)
  · ring

/-- The pairs of values at the slots and at the parties that lie on one polynomial. -/
def curves (d m : ℕ) (H : List ℕ) : Submodule Fq ((ℕ → Fq) × (ℕ → Fq)) where
  carrier := {p | OnCurve d m H p.1 p.2}
  add_mem' := fun ⟨Q, a, b, c⟩ ⟨Q', a', b', c'⟩ => ⟨Q + Q', (natDegree_add_le ..).trans (max_le a a'),
    fun u hu => by rw [eval_add, b u hu, b' u hu]; rfl, fun l hl => by rw [eval_add, c l hl, c' l hl]; rfl⟩
  zero_mem' := ⟨0, Nat.zero_le _, fun _ _ => eval_zero, fun _ _ => eval_zero⟩
  smul_mem' := fun t _ ⟨Q, a, b, c⟩ => ⟨C t * Q, (natDegree_C_mul_le ..).trans a,
    fun u hu => by rw [eval_mul, eval_C, b u hu]; rfl, fun l hl => by rw [eval_mul, eval_C, c l hl]; rfl⟩
theorem OnCurve.same {d m : ℕ} {H : List ℕ} {z y z' y' : ℕ → Fq} (h : OnCurve d m H z y) (a : ∀ u < m, z u = z' u) (b : ∀ l ∈ H, y l = y' l) :
    OnCurve d m H z' y' := h.imp fun _ c => ⟨c.1, fun u hu => (c.2.1 u hu).trans (a u hu), fun l hl => (c.2.2 l hl).trans (b l hl)⟩
/-- If a value or a mask lies outside a subspace, R masked sums lie inside with chance at most (2/q)^R. -/
theorem miss {M : Type} [AddCommGroup M] [Module Fq M] (S : Submodule Fq M) (P m : ℕ → M) {K len n o R : ℕ} (hK : 0 < K)
    (hn : o + weightCount len K * R ≤ n) (h : (∃ a < len, P a ∉ S) ∨ ∃ r < R, m r ∉ S) :
    mean (unif (Fin n → Fq)) (fun W => ind (∀ r < R,
      m r + combo (fun k => (List.ofFn W)[o + weightCount len K * r + k]!) K len P ∈ S)) ≤ (2 / q) ^ R := by
  by_cases c : ∃ a < len, P a ∉ S
  · obtain ⟨a, ha, out⟩ := c
    obtain ⟨φ, h1, h2⟩ := S.exists_dual_map_eq_bot_of_notMem out inferInstance
    refine le_trans (mean_ind_mono _ fun W _ hw r hr => ?_) (blocks_le hn (fun r w => φ (m r) + combo w K len (fun a => φ (P a)) = 0)
      (fun r w w' e => by rw [combo_near e]; exact id) fun r => combo_le hK ha h1 _)
    have := Submodule.mem_map_of_mem (f := φ) (hw r hr)
    rwa [h2, Submodule.mem_bot, map_add, combo_map] at this
  · obtain ⟨r, hr, out⟩ := h.resolve_left c
    refine mean_le _ fun W _ => (ind_neg fun hw => out ?_).le.trans zero_le
    exact (S.add_mem_iff_left (combo_mem (fun a ha => not_not.1 fun n => c ⟨a, ha, n⟩) _)).1 (hw r hr)

end Refine.Freshet.Prepare.Caught
