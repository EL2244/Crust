import Honest.Chance
import Model.PE.LawGen
/-! The lower tail of a count over groups of fair bits. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon E2E.PE Fields MM Spec Classical Skel Skel.Dist
open Sig.Circ (numN)

def cntT (n : Nat) (e : Nat → Bool) : Nat := ((List.range n).filter e).length
theorem cntT_succ (n : Nat) (e : Nat → Bool) : cntT (n + 1) e = cntT n e + (if e n then 1 else 0) := by
  unfold cntT; rw [List.range_succ, List.filter_append, List.length_append]
  cases h : e n <;> simp [h]
theorem cntT_congr {n : Nat} {e e' : Nat → Bool} (h : ∀ i, i < n → e i = e' i) : cntT n e = cntT n e' := by
  unfold cntT; rw [List.filter_congr fun i hi => h i (List.mem_range.1 hi)]
theorem moment (d : Dist Bool) (l : Rat) (n : Nat) :
    (draws d false n).E (fun e => l ^ cntT n e) = (d.E fun x => if x then l else 1) ^ n := by
  unfold draws
  induction n with
  | zero => simp only [List.range_zero, prodF, E_pure, cntT, List.filter_nil, List.length_nil, Rat.pow_zero]
  | succ n ih =>
    rw [prodF_succ, Rat.pow_succ, ← ih, ← E_mul_right]
    refine E_congr _ fun e => ?_
    rw [← E_mul_left]
    refine E_congr _ fun x => ?_
    rw [cntT_succ, cntT_congr (e' := e) fun i hi => setAt_ne _ _ (by omega), setAt_self]
    cases x
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero, Rat.mul_one]
    · simp only [if_true, Rat.pow_succ]
theorem markov {l : Rat} (h0 : 0 < l) (h1 : l ≤ 1) (c k : Nat) : ind (decide (c < k + 1)) ≤ (l ^ k)⁻¹ * l ^ c := by
  have p : ∀ m : Nat, 0 < l ^ m := fun m => Rat.pow_pos h0
  by_cases h : c < k + 1
  · obtain ⟨r, rfl⟩ : ∃ r, k = c + r := ⟨k - c, by omega⟩
    have a : l ^ r ≤ 1 := by have := pow_le_pow_left (Rat.le_of_lt h0) h1 r; rwa [one_pow'] at this
    have b : l ^ (c + r) ≤ l ^ c := by
      rw [pow_add']; have := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (p c)); rwa [Rat.mul_one] at this
    have := Rat.mul_le_mul_of_nonneg_left b (inv_nonneg' (Rat.le_of_lt (p (c + r))))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (p _))] at this
    simpa only [h, decide_true, ind, if_true] using this
  · simp only [h, decide_false, ind, Bool.false_eq_true, if_false]
    exact Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt (p _))) (Rat.le_of_lt (p _))
theorem sum_below (l : Rat) (T : Nat) : ∀ r : Nat, Skel.lsum (List.range (T + r)) (fun x => if x < T then l else 1) = T * l + r
  | 0 => by
    rw [Nat.add_zero, Skel.lsum_congr (g := fun _ => l) fun x hx => if_pos (List.mem_range.1 hx), Skel.lsum_const, List.length_range]
    simp
  | r + 1 => by
    rw [← Nat.add_assoc, List.range_succ, Skel.lsum_append, sum_below l T r]
    simp only [Skel.lsum, if_neg (show ¬ T + r < T by omega), Rat.natCast_add]
    grind
theorem numN_dep (b : Nat) : Dep b fun w : Nat → Bool => numN w b := fun _ _ h => Sig.Circ.numN_congr h
theorem tail {N a b T r k : Nat} (hN : N = a * b) (hT : 2 ^ b = T + r) {l : Rat} (h0 : 0 < l) (h1 : l ≤ 1) :
    (unifT (Fin N → Bool)).E (fun g => ind (decide (cntT a (fun i => decide (numN (fun t => ofFin g false (b * i + t)) b < T)) < k + 1)))
      ≤ (l ^ k)⁻¹ * (((T + r : Nat) : Rat)⁻¹ * (T * l + r)) ^ a := by
  let ψ : (Nat → Bool) → Bool := fun w => decide (numN w b < T)
  have e := unifT_groups hN false ψ (fun x y h => by simp only [ψ, numN_dep b x y h])
    (d := (unifT (Fin b → Bool)).map fun w => ψ (ofFin w false)) false (fun G => (E_map _ _ _).symm) fun e => l ^ cntT a e
  rw [moment, E_map] at e
  have m : ((unifT (Fin b → Bool)).E fun w => if ψ (ofFin w false) = true then l else 1) = ((T + r : Nat) : Rat)⁻¹ * (T * l + r) := by
    have := unifT_num b fun x => if x < T then l else 1
    rw [hT] at this
    unfold unifNat at this
    rw [E_unif, sum_below, List.length_range] at this
    rw [← this]
    exact E_congr _ fun w => by simp only [ψ, decide_eq_true_eq]
  rw [m] at e
  rw [← e, ← E_mul_left]
  refine E_mono _ fun g => ?_
  have c := cntT_congr (n := a) (e := fun i => decide (numN (fun t => ofFin g false (b * i + t)) b < T))
    (e' := fun i => if i < a then ψ (fun t => ofFin g false (b * i + t)) else false) fun i hi => by rw [if_pos hi]
  rw [c]
  exact markov h0 h1 _ _
theorem window {α : Type} [FinT α] [Nonempty α] (m n : Nat) (G : (Fin n → α) → Rat) :
    (unifT (Fin (m + n) → α)).E (fun a => G fun i => a ⟨m + i, by omega⟩) = (unifT (Fin n → α)).E G := by
  have := unifT_bij (α := Fin (m + n) → α) (β := (Fin m → α) × (Fin n → α))
    (fun a => (fun i => a ⟨i, by omega⟩, fun i => a ⟨m + i, by omega⟩))
    (fun x i => if h : i.val < m then x.1 ⟨i, h⟩ else x.2 ⟨i - m, by omega⟩)
    (fun a => funext fun i => by
      by_cases h : i.val < m
      · simp only [h, dite_true]
      · simp only [h, dite_false]; exact congrArg a (Fin.ext (by simp only; omega)))
    (fun x => Prod.ext (funext fun i => dif_pos i.isLt) (funext fun i => by
      simp only [show ¬ m + i.val < m by omega, dite_false]; exact congrArg x.2 (Fin.ext (by simp only; omega))))
    fun x => G x.2
  rw [this, unifT_prod]
  simp only [E_const, unifT_mass, Rat.one_mul]
theorem point (c : FP) : (unifT (Fin 1 → FP)).E (fun a => ind (decide (a 0 = c))) = 1 / 16291530649 := by
  have := unifT_bij (α := Fin 1 → FP) (β := FP) (fun a => a 0) (fun x _ => x)
    (fun a => funext fun i => congrArg a (Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega))) (fun _ => rfl) fun x => ind (decide (x = c))
  rw [this, unifT_E, card_Zp, Skel.lsum_congr (g := fun x => if c = x then (fun _ => (1 : Rat)) x else 0) fun x _ => by
    by_cases h : c = x
    · subst h; simp [ind]
    · have : ¬ x = c := fun e => h e.symm
      simp [ind, h, this], Skel.lsum_ite_eq nodup_univ (mem_univ c)]
  rfl
end Threshold.Moulin.Hon
