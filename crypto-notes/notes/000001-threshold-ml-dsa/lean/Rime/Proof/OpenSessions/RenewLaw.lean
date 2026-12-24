import Common.Laws
import Common.Tools.Mean
open Common
noncomputable section
namespace Rime.Sess.Renew
open Classical Finset Function
open scoped ENNReal
variable {α β γ : Type} {n k : ℕ}

theorem mean_succ (p : Fin (n + 1) → PMF α) (h : (Fin (n + 1) → α) → ℝ≥0∞) : mean (each (n + 1) p) h =
    mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => h (Fin.cons a w) := by
  show mean ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons a w)) h = _
  simp
theorem each_unif [Fintype α] [Nonempty α] : each n (fun _ => unif α) = unif (Fin n → α) := by
  ext v
  rw [each_apply]
  simp only [PMF.uniformOfFintype_apply, prod_const, card_univ, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, ENNReal.inv_pow]
def rate (p : PMF α) (test : α → Prop) : ℝ≥0∞ := mean p fun x => if test x then 1 else 0
theorem mean_given (p : PMF α) (test : α → Prop) (G : α → ℝ≥0∞) :
    mean p (fun x => if test x then G x else 0) = rate p test * mean (given p test) G := by
  unfold given
  split
  · rename_i h
    have e : rate p test = ∑' x, Set.indicator {x | test x} p x :=
      tsum_congr fun x => by by_cases t : test x <;> simp [Set.indicator, t]
    have h0 : (∑' x, Set.indicator {x | test x} p x) ≠ 0 := by
      obtain ⟨x, hx, hs⟩ := h
      exact fun z => hs (by simpa [Set.indicator_of_mem hx] using ENNReal.tsum_eq_zero.1 z x)
    have h1 : (∑' x, Set.indicator {x | test x} p x) ≠ ⊤ := p.tsum_coe_indicator_ne_top _
    rw [e, mean, mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [PMF.filter_apply, ← mul_assoc, mul_left_comm, ENNReal.mul_inv_cancel h0 h1, mul_one]
    by_cases t : test x <;> simp [Set.indicator, t]
  · rename_i h
    have z (F : α → ℝ≥0∞) : mean p (fun x => if test x then F x else 0) = 0 :=
      (mean_congr p fun x hx => if_neg fun t => h ⟨x, t, hx⟩).trans (mean_const p 0)
    rw [z, rate, z, zero_mul]
theorem mean_each_given (p : PMF α) (test : α → Prop) (G : (Fin n → α) → ℝ≥0∞) :
    mean (each n fun _ => p) (fun x => if ∀ j, test (x j) then G x else 0) =
      rate p test ^ n * mean (each n fun _ => given p test) G := by
  induction n with
  | zero => simp [each, Subsingleton.elim _ (Fin.elim0 : Fin 0 → α)]
  | succ n ih =>
    rw [mean_succ, mean_succ, pow_succ', mul_assoc, ← mean_mul, ← mean_given]
    refine congrArg _ (funext fun a => ?_)
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases t : test a
    · simp only [t, true_and, if_true]; exact ih _
    · simp [t]
def splice (e : Fin k → Fin n) (y : Fin k → α) (a : Fin n → α) (j : Fin n) : α :=
  ((List.finRange k).find? (e · = j)).elim (a j) y
theorem splice_succ (e : Fin (k + 1) → Fin n) (b : α) (y : Fin k → α) (a : Fin n → α) :
    splice e (Fin.cons b y) a = update (splice (fun i => e i.succ) y a) (e 0) b := by
  funext j
  unfold splice
  rw [List.finRange_succ, List.find?_cons]
  by_cases h : e 0 = j
  · subst h; simp
  · rw [update_of_ne (Ne.symm h)]
    simp only [h, decide_false, List.find?_map, comp_def]
    cases List.find? (fun x : Fin k => decide (e x.succ = j)) (List.finRange k) <;> rfl
theorem mean_splice (p : PMF α) (e : Fin k → Fin n) (G : (Fin n → α) → ℝ≥0∞) :
    mean (each n fun _ => p) G = mean (each n fun _ => p) fun a => mean (each k fun _ => p) fun y => G (splice e y a) := by
  induction k generalizing G with
  | zero => simp only [each, mean_pure']; rfl
  | succ k ih =>
    simp only [mean_succ, splice_succ]
    rw [mean_each_update _ (e 0), mean_comm]
    rw [mean_comm]
    refine (congrArg _ (funext fun b => ih (fun i => e i.succ) fun v => G (update v (e 0) b))).trans (mean_comm ..)
theorem splice_at {e : Fin k → Fin n} (h : Injective e) (y : Fin k → α) (a : Fin n → α) (i : Fin k) : splice e y a (e i) = y i := by
  unfold splice
  cases hf : List.find? (fun x => decide (e x = e i)) (List.finRange k) with
  | none => simpa using List.find?_eq_none.1 hf i (List.mem_finRange i)
  | some m =>
    have := List.find?_some hf
    obtain rfl : m = i := h (of_decide_eq_true this)
    rfl
theorem splice_off {e : Fin k → Fin n} {j : Fin n} (h : ∀ i, e i ≠ j) (y : Fin k → α) (a : Fin n → α) : splice e y a j = a j := by
  unfold splice; rw [List.find?_eq_none.2 fun i _ => by simpa using h i]; rfl
theorem splice_map (f : α → β) (e : Fin k → Fin n) (y : Fin k → α) (a : Fin n → α) :
    splice e (fun i => f (y i)) (fun j => f (a j)) = fun j => f (splice e y a j) := by
  funext j; unfold splice; cases List.find? _ (List.finRange k) <;> rfl
theorem mean_each_map (p : PMF α) (f : α → β) (G : (Fin n → β) → ℝ≥0∞) :
    mean (each n fun _ => p.map f) G = mean (each n fun _ => p) fun y => G fun i => f (y i) := by
  induction n with
  | zero => simp only [each, mean_pure']; congr 1; funext i; exact i.elim0
  | succ n ih =>
    simp only [mean_succ, mean_map, ih]
    refine congrArg _ (funext fun a => congrArg _ (funext fun w => congrArg _ (funext fun i => ?_)))
    refine Fin.cases rfl (fun _ => rfl) i
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem mean_unif_comp {e : Fin k → Fin n} (h : Injective e) (G : (Fin k → α) → ℝ≥0∞) :
    mean (unif (Fin n → α)) (fun a => G fun i => a (e i)) = mean (unif (Fin k → α)) G := by
  rw [← each_unif, ← each_unif, mean_splice _ e]
  simp only [splice_at h, mean_const]
theorem mean_unif_pi (G : (Fin n → α × β) → ℝ≥0∞) : mean (unif (Fin n → α × β)) G =
    mean (unif (Fin n → α)) fun a => mean (unif (Fin n → β)) fun b => G fun i => (a i, b i) := by
  rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => α) fun _ => β).symm, mean_unif_prod]; rfl
theorem mean_unif_invol (f : Fin n → α → α) (h : ∀ i, Involutive (f i)) (G : (Fin n → α) → ℝ≥0∞) :
    mean (unif (Fin n → α)) (fun a => G fun i => f i (a i)) = mean (unif (Fin n → α)) G :=
  mean_unif_equiv (Involutive.toPerm (fun (a : Fin n → α) i => f i (a i)) fun a => funext fun i => h i (a i)) G
end Rime.Sess.Renew
