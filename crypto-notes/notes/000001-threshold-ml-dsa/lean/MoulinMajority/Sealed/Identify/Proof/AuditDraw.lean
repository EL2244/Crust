import MoulinMajority.Sealed.Identify.Proof.AuditPlan
import MoulinMajority.Sealed.Identify.Proof.FindRowLaw
import MoulinMajority.Sealed.Identify.Proof.FindRowJudge
/-! # The draw of the audit catches far pairs -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
open Common.Hop (avg_le_avg avg_const)

theorem avg_unif [Fintype α] [Nonempty α] (φ : α → ℝ≥0∞) : avg (unif α) φ = (∑ a, φ a) / Fintype.card α := by
  simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, ← mul_sum]
  rw [ENNReal.div_eq_inv_mul]
theorem avg_rows {ι : Type} [Fintype ι] [Fintype β] [Nonempty β] [inst : Fintype (ι → β)] (f : β → ℝ≥0∞) :
    avg (unif (ι → β)) (fun x => ∏ i, f (x i)) = avg (unif β) f ^ Fintype.card ι := by
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  rw [avg_unif, avg_unif, Fintype.card_fun, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow, ← card_univ (α := ι), ← prod_const (b := ∑ a, f a), prod_univ_sum,
    Fintype.piFinset_univ]
theorem ind_le {a b : Prop} (u : a → b) : Row.ind a ≤ Row.ind b := by
  unfold Row.ind; split_ifs with x y
  exacts [le_rfl, (y (u x)).elim, zero_le, le_rfl]
theorem avg_given [Fintype α] [Nonempty α] {T : α → Prop} (ne : ∃ x, T x) (E : α → Prop) :
    avg (given (unif α) T) (fun u => Row.ind (E u)) = (#{u | T u ∧ E u} : ℕ) / (#{u | T u} : ℕ) := by
  have c₀ : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have c₁ : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have all : ∑' a, {x | T x}.indicator (unif α) a = (#{u | T u} : ℕ) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [tsum_fintype, card_filter, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun a _ => by by_cases x : T a <;> simp [x]
  rw [given, dif_pos (let ⟨x, hx⟩ := ne; ⟨x, hx, PMF.mem_support_uniformOfFintype x⟩), avg, tsum_fintype, card_filter, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [PMF.filter_apply, all, ENNReal.mul_inv (.inr c₁) (.inr c₀)]
  by_cases x : T a <;> by_cases y : E a <;> simp only [Row.ind, x, y, Set.indicator, Set.mem_ofPred_eq, if_true, if_false, and_self, and_false, false_and, mul_zero, zero_mul,
    Nat.cast_zero, Nat.cast_one, mul_one, one_mul]
  rw [PMF.uniformOfFintype_apply, mul_left_comm, ENNReal.mul_inv_cancel c₀ c₁, mul_one]
/-- Two sums that differ by e are not both small if e is large. -/
theorem twice {m : ℕ} [NeZero m] {a e : ZMod m} {B : ℤ} (u : 500 * a.valMinAbs ^ 2 ≤ B) (v : 500 * (e + a).valMinAbs ^ 2 ≤ B) : 500 * e.valMinAbs ^ 2 ≤ 4 * B := by
  have k := ZMod.natAbs_valMinAbs_add_le (e + a) (-a)
  have n := ZMod.natAbs_valMinAbs_neg a
  rw [add_neg_cancel_right] at k
  have n' : (-a).valMinAbs ^ 2 = a.valMinAbs ^ 2 := by rw [← Int.natAbs_sq, n, Int.natAbs_sq]
  have k' : e.valMinAbs ^ 2 ≤ ((e + a).valMinAbs + (-a).valMinAbs) ^ 2 := Int.natAbs_le_iff_sq_le.1 k
  nlinarith [sq_nonneg ((e + a).valMinAbs - (-a).valMinAbs)]
theorem one_row {m M N n₀ : ℕ} [NeZero m] [NeZero M] [Fintype (Fin M → Bool)] (hN : N ≤ M) (hn : n₀ < N) (F : ℕ → ZMod m) {B : ℤ} (big : 4 * B < 500 * (F n₀).valMinAbs ^ 2) :
    avg (unif (Fin M → Bool)) (fun x => Row.ind (500 * (∑ n ∈ range N with x (.ofNat M n), F n).valMinAbs ^ 2 ≤ B)) ≤ 2⁻¹ := by
  rename_i inst
  obtain rfl : inst = Pi.instFintype := Subsingleton.elim _ _
  refine (Find.mean_unif_update (Fin.ofNat M n₀) _).symm.trans_le ((Common.Hop.Key.avg_comm ..).trans_le ((avg_le_avg fun x _ => ?_).trans (avg_const ..).le))
  have ne {n} (a : n ∈ range N) (b : n ≠ n₀) : Fin.ofNat M n ≠ Fin.ofNat M n₀ := fun e => b (by
    have := congrArg Fin.val e
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ((mem_range.1 a).trans_le hN), Nat.mod_eq_of_lt (hn.trans_le hN)] at this)
  have split : (∑ n ∈ range N with update x (Fin.ofNat M n₀) true (.ofNat M n), F n) = F n₀ + ∑ n ∈ range N with update x (Fin.ofNat M n₀) false (.ofNat M n), F n := by
    rw [← sum_insert (by simp)]
    refine sum_congr (Finset.ext fun n => ?_) fun _ _ => rfl
    by_cases e : n = n₀
    · simp [e, hn]
    · simp only [mem_filter, mem_insert, e, false_or]
      exact and_congr_right fun a => by rw [update_of_ne (ne a e), update_of_ne (ne a e)]
  rw [avg_unif, Fintype.sum_bool, split, Fintype.card_bool, Nat.cast_ofNat, ← one_div]
  refine ENNReal.div_le_div_right ?_ _
  unfold Row.ind
  split_ifs with u v
  exacts [(big.not_ge (twice v u)).elim, (add_zero _).le, (zero_add _).le, (add_zero _).trans_le zero_le]
theorem choose_falls {N a : ℕ} {p : ℝ} (hp : 0 ≤ p) (h : ((N - a : ℕ) : ℝ) ≤ p * N) : ∀ s ≤ N, ((N - s).choose a : ℝ) ≤ N.choose a * p ^ s
  | 0, _ => by simp
  | s + 1, le => by
    have ih := choose_falls hp h s (by omega)
    obtain ⟨M, e⟩ : ∃ M, N - s = M + 1 := ⟨N - s - 1, by omega⟩
    rw [show N - (s + 1) = M by omega, pow_succ, ← mul_assoc]
    rw [e] at ih
    have k : (M.choose a : ℝ) * (M + 1 : ℕ) = (M + 1).choose a * (M + 1 - a : ℕ) := by exact_mod_cast Nat.choose_mul_succ_eq M a
    have pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have posN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have cross : ((M + 1 - a : ℕ) : ℝ) * N ≤ (N - a : ℕ) * (M + 1 : ℕ) := by
      have : (M + 1 - a) * N ≤ (N - a) * (M + 1) := by
        rw [Nat.sub_mul, Nat.sub_mul, mul_comm N]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
      exact_mod_cast this
    have share : ((M + 1 - a : ℕ) : ℝ) ≤ p * (M + 1 : ℕ) := le_of_mul_le_mul_right (cross.trans (by nlinarith)) posN
    refine le_trans (le_of_mul_le_mul_right ?_ pos) (mul_le_mul_of_nonneg_right ih hp)
    rw [k, mul_assoc]
    exact mul_le_mul_of_nonneg_left share (Nat.cast_nonneg _)
theorem misses_all {N a s : ℕ} {p : ℝ} (hp : 0 ≤ p) (hN : N ≤ 64) (ha : a ≤ N) (h : ((N - a : ℕ) : ℝ) ≤ p * N) {F : Finset (Fin 64)} (sub : ∀ c ∈ F, c.1 < N) (hs : s ≤ #F) :
    avg (given (unif (Finset (Fin 64))) fun u => #u = a ∧ ∀ c ∈ u, c.val < N) (fun u => Row.ind (Disjoint u F)) ≤ .ofReal (p ^ s) := by
  let R : Finset (Fin 64) := {c | c.1 < N}
  have cR : #R = N := by simp only [R]; rw [Fin.card_filter_val_lt]; omega
  have FR : F ⊆ R := fun c hc => mem_filter.2 ⟨mem_univ _, sub c hc⟩
  have e₁ : ({u | #u = a ∧ ∀ c ∈ u, c.val < N} : Finset (Finset (Fin 64))) = powersetCard a R := Finset.ext fun u => by
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_iff, R]; exact and_comm
  have e₂ : ({u | (#u = a ∧ ∀ c ∈ u, c.val < N) ∧ Disjoint u F} : Finset (Finset (Fin 64))) = powersetCard a (R \ F) := Finset.ext fun u => by
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_sdiff]
    simp only [subset_iff, R, mem_filter, mem_univ, true_and]; tauto
  have pos : 0 < N.choose a := Nat.choose_pos ha
  obtain ⟨u, hu⟩ : (powersetCard a R).Nonempty := card_pos.1 (by rwa [card_powersetCard, cR])
  rw [avg_given ⟨u, (mem_filter.1 (e₁ ▸ hu)).2⟩]
  refine le_trans (le_of_eq (congrArg₂ (fun x y : ℕ => (x / y : ℝ≥0∞)) (x' := (N - #F).choose a) (y' := N.choose a) ?_ ?_)) ?_
  · refine Eq.trans ?_ ((card_powersetCard a (R \ F)).trans (by rw [card_sdiff_of_subset FR, cR]))
    rw [← e₂]; congr
  · rw [← cR, ← card_powersetCard, cR, ← e₁]; congr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by exact_mod_cast pos)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by exact_mod_cast pos)).2 ?_)
  rw [mul_comm]
  exact le_trans (by exact_mod_cast Nat.choose_le_choose a (by omega)) (choose_falls hp h s (hs.trans (cR ▸ card_le_card FR)))
theorem draws : Draws := fun G t p s Met E hp => by
  by_cases pre : t.Batch ∧ (t.attempts : ℝ) ≤ p * t.candidates ∧ s ≤ #(farSet t Met E)
  swap
  · exact ((avg_le_avg fun r _ => (if_neg fun u => pre ⟨u.1, u.2.1, u.2.2.1⟩).le).trans (avg_const _ 0).le).trans zero_le
  obtain ⟨hb, share, many⟩ := pre
  have a32 := Find.audits_le32 t (Identify.Row.attempts_le hb)
  have miss := misses_all (N := t.candidates) (a := t.audits) hp (Identify.Row.cands_le hb) (Nat.le_add_left ..) (by rwa [Task.candidates, Nat.add_sub_cancel])
    (fun c hc => (mem_filter.1 hc).2.1) many
  rw [ENNReal.ofReal_add (pow_nonneg hp _) (by positivity), rowDraw, Common.Hop.Key.avg_bind']
  refine le_trans (avg_le_avg (F' := fun u => Row.ind (Disjoint u (farSet t Met E)) + .ofReal (1 / 2 ^ 40)) fun u hu => ?_)
    ((Common.Hop.Key.avg_add _ _ fun _ => .ofReal (1 / 2 ^ 40)).trans_le (add_le_add miss (avg_const ..).le))
  rw [Common.Hop.Key.avg_bind']
  simp only [avg_pure]
  by_cases dis : Disjoint u (farSet t Met E)
  · refine le_trans ((avg_le_avg fun _ _ => ind_le fun _ => dis).trans (avg_const ..).le) le_self_add
  obtain ⟨c, cu, cf⟩ := not_disjoint_iff.1 dis
  have cm : c.1 ∈ u.image (·.val) := mem_image_of_mem _ cu
  rcases (mem_filter.1 cf).2.2 with no | ⟨k, hk, big⟩
  · exact ((avg_le_avg fun _ _ => (if_neg fun v => no (v.2.2.2.1 _ cm)).le).trans (avg_const _ 0).le).trans zero_le
  have card : #u = t.audits := by
    obtain ⟨v, hv, cv⟩ := exists_subset_card_eq (s := ({c | c.1 < t.candidates} : Finset (Fin 64))) (n := t.audits) (by
      rw [Fin.card_filter_val_lt]; have := Identify.Row.cands_le hb; unfold Task.candidates at *; omega)
    rw [given, dif_pos ⟨v, ⟨cv, fun c hc => (mem_filter.1 (hv hc)).2⟩, PMF.mem_support_uniformOfFintype v⟩, PMF.mem_support_filter_iff] at hu
    exact hu.1.1
  let L := (u.image (·.val)).sort (· ≤ ·)
  have mL : c.1 ∈ L := (mem_sort _).2 cm
  have lt : L.idxOf c.1 < t.audits := (List.idxOf_lt_length_of_mem mL).trans_eq (by rw [length_sort, card_image_of_injective _ Fin.val_injective, card])
  have at' : L.getD ((2816 * L.idxOf c.1 + k) / 2816) 0 = c.1 := by
    rw [show (2816 * L.idxOf c.1 + k) / 2816 = L.idxOf c.1 by omega, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem mL), List.getElem_idxOf]
  have row := one_row (M := 90112) (N := 2816 * t.audits) (n₀ := 2816 * L.idxOf c.1 + k) (by omega) (by omega)
    (fun n => E (2816 * L.getD (n / 2816) 0 + n % 2816)) (B := bound t) (by rwa [at', show (2816 * L.idxOf c.1 + k) % 2816 = k by omega])
  generalize hf : (fun x : Fin 90112 → Bool => Row.ind _) = f at row
  have all := avg_rows (ι := Fin 40) (inst := inferInstance) f
  refine le_trans (le_trans (avg_le_avg (F' := fun g => ∏ i, f (g i)) fun g _ => ?_) ?_) le_add_self
  · unfold Row.ind
    split_ifs with v
    swap; · exact zero_le
    refine (prod_eq_one fun i _ => ?_).ge
    have := v.2.2.2.2 i i.2
    rw [← hf]
    simp only [Fin.ofNat_val_eq_self] at this
    exact if_pos this
  · rw [all, Fintype.card_fin, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]
    exact pow_le_pow_left' row _
end MoulinMajority.Sealed.Identify.Sure.Audit
