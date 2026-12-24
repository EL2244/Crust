import LowerBounds.Joint.Statement.Votes
import LowerBounds.Joint.Proof.Order

/-! # A pool of nonces

Among `K + 1` rows in `F^K`, take the first that depends on the earlier ones. The relation cancels the nonces and leaves
the key times a factor, which is the challenge of that row less a value fixed before it. -/

open Finset Module

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Span

variable {F : Type*} [Field F] {K : ℕ}

def spanPrev (a : ℕ → Fin K → F) (j : ℕ) : Submodule F (Fin K → F) :=
  Submodule.span F (Set.range fun i : Fin j => a i)

def DepRow (a : ℕ → Fin K → F) (j : ℕ) : Prop := a j ∈ spanPrev a j

theorem spanPrev_mono (a : ℕ → Fin K → F) (j : ℕ) : spanPrev a j ≤ spanPrev a (j + 1) := by
  apply Submodule.span_mono; rintro _ ⟨i, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩

theorem mem_spanPrev_succ (a : ℕ → Fin K → F) (j : ℕ) : a j ∈ spanPrev a (j + 1) :=
  Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩

theorem exists_dep (a : ℕ → Fin K → F) : ∃ j, j ≤ K ∧ DepRow a j := by
  by_contra hno; simp only [not_exists, not_and] at hno
  have key : ∀ j, j ≤ K + 1 → j ≤ finrank F (spanPrev a j) := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h1 := ih (by omega)
      have hlt : spanPrev a j < spanPrev a (j + 1) :=
        lt_of_le_of_ne (spanPrev_mono a j) fun h => hno j (by omega) (by unfold DepRow; rw [h]; exact mem_spanPrev_succ a j)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have h1 := key (K + 1) le_rfl
  have h2 := Submodule.finrank_le (spanPrev a (K + 1))
  simp at h2; omega

open Classical in
noncomputable def jstar (a : ℕ → Fin K → F) : ℕ := Nat.find (exists_dep a)

theorem jstar_le (a : ℕ → Fin K → F) : jstar a ≤ K := by
  classical exact (Nat.find_spec (exists_dep a)).1

theorem jstar_dep (a : ℕ → Fin K → F) : DepRow a (jstar a) := by
  classical exact (Nat.find_spec (exists_dep a)).2

noncomputable def coefR (j : ℕ) (prev : Fin j → Fin K → F) (cur : Fin K → F) : Fin j → F := by
  classical exact if h : cur ∈ Submodule.span F (Set.range prev) then
    Classical.choose ((Submodule.mem_span_range_iff_exists_fun F).1 h) else 0

noncomputable def coef (a : ℕ → Fin K → F) (j : ℕ) : Fin j → F := coefR j (fun i => a i) (a j)

theorem coef_spec (a : ℕ → Fin K → F) (j : ℕ) (h : DepRow a j) : ∑ i : Fin j, coef a j i • a i = a j := by
  classical
  have h' : a j ∈ Submodule.span F (Set.range fun i : Fin j => a i) := h
  unfold coef coefR; rw [dif_pos h']; exact Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun F).1 h')

theorem coef_congr {a b : ℕ → Fin K → F} {j : ℕ} (h : ∀ i ≤ j, a i = b i) : coef a j = coef b j := by
  unfold coef
  have e1 : (fun i : Fin j => a i) = fun i : Fin j => b i := funext fun i => h i (by have := i.2; omega)
  rw [e1, h j le_rfl]

theorem DepRow_congr {a b : ℕ → Fin K → F} {j : ℕ} (h : ∀ i ≤ j, a i = b i) : DepRow a j ↔ DepRow b j := by
  unfold DepRow spanPrev
  have e1 : (fun i : Fin j => a i) = fun i : Fin j => b i := funext fun i => h i (by have := i.2; omega)
  rw [e1, h j le_rfl]

theorem jstar_eq_iff (a : ℕ → Fin K → F) (j : ℕ) :
    jstar a = j ↔ (j ≤ K ∧ DepRow a j) ∧ ∀ i < j, ¬ (i ≤ K ∧ DepRow a i) := by
  classical unfold jstar; exact Nat.find_eq_iff _

noncomputable def factor (a : ℕ → Fin K → F) (c : ℕ → F) : F :=
  c (jstar a) - ∑ i : Fin (jstar a), coef a (jstar a) i * c i

variable {M : Type*} [AddCommGroup M] [Module F M]

theorem weights (a : ℕ → Fin K → F) (c : ℕ → F) (h : factor a c ≠ 0) : ∃ wt : ℕ → F, ∀ (Y : Fin K → M) (s : M),
    ∑ j ∈ range (K + 1), wt j • (∑ k, a j k • Y k + c j • s) = s := by
  set J := jstar a with hJ
  refine ⟨fun j => (factor a c)⁻¹ * if hj : j < J then -coef a J ⟨j, hj⟩ else if j = J then 1 else 0, fun Y s => ?_⟩
  set z : ℕ → M := fun j => ∑ k, a j k • Y k + c j • s with hz
  have key : z J - ∑ i : Fin J, coef a J i • z i = factor a c • s := by
    have hd := coef_spec a J (jstar_dep a)
    have h1 : ∑ k, a J k • Y k = ∑ i : Fin J, coef a J i • ∑ k, a i k • Y k := by
      rw [← hd]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_smul, smul_sum, mul_smul]
      rw [sum_comm]
    simp only [hz, factor, ← hJ, smul_add, sum_add_distrib, h1, sub_smul, sum_smul, mul_smul]; abel
  show ∑ j ∈ range (K + 1), ((factor a c)⁻¹ * if hj : j < J then -coef a J ⟨j, hj⟩ else if j = J then 1 else 0) • z j = s
  rw [sum_congr rfl fun j _ => mul_smul _ _ (z j), ← smul_sum]
  rw [← sum_subset (range_subset_range.2 (Nat.succ_le_succ (show J ≤ K from jstar_le a))) fun j _ hj => by
    rw [mem_range] at hj; rw [dif_neg (by omega), if_neg (by omega), zero_smul], sum_range_succ,
    dif_neg (lt_irrefl _), if_pos rfl, one_smul, ← Fin.sum_univ_eq_sum_range fun j =>
      (if hj : j < J then -coef a J ⟨j, hj⟩ else if j = J then 1 else 0) • z j]
  rw [sum_congr rfl fun (i : Fin J) _ => by rw [dif_pos i.2, neg_smul], sum_neg_distrib, neg_add_eq_sub, key, inv_smul_smul₀ h]

end LowerBounds.Joint.Span

namespace LowerBounds.Joint
open Span Var Function

/-- A sequence on `Fin n`, continued by zero. -/
def pad {n : ℕ} {α : Type*} [Zero α] (v : Fin n → α) (j : ℕ) : α := if h : j < n then v ⟨j, h⟩ else 0

theorem pad_before {n : ℕ} {C R α : Type} [Zero α] {a : Fin n → (Fin n → C) → R} (ha : Before a) (g : R → α)
    (c : Fin n → C) (j : Fin n) (x : C) : ∀ i ≤ j.1, pad (fun i => g (a i (update c j x))) i = pad (fun i => g (a i c)) i :=
  fun i hi => by
    unfold pad; split_ifs with h
    · exact congrArg g (ha _ _ _ fun k hk => update_of_ne (ne_of_lt (lt_of_lt_of_le hk hi)) _ _)
    · rfl

theorem pad_update {n : ℕ} {C α : Type} [Zero α] (g : C → α) (c : Fin n → C) (j : Fin n) (x : C) :
    pad (fun i => g (update c j x i)) j = g x ∧
      ∀ i < j.1, pad (fun i => g (update c j x i)) i = pad (fun i => g (c i)) i := by
  refine ⟨by simp [pad], fun i hi => ?_⟩
  unfold pad; split_ifs with h
  · exact congrArg g (update_of_ne (ne_of_lt (show (⟨i, h⟩ : Fin n) < j from hi)) _ _)
  · rfl

open Classical in
theorem factor_zero_le {F C : Type} [Field F] [DecidableEq F] [Fintype C] {K : ℕ} (P : Inputs fun _ : Fin (K + 1) => C)
    (φ : C → F) {ε : ℝ} (hε : Spread P φ ε) {R : Type} {a : Fin (K + 1) → (Fin (K + 1) → C) → R} (ha : Before a)
    (g : R → Fin K → F) :
    P.mean (fun c => if factor (pad fun i => g (a i c)) (pad fun i => φ (c i)) = 0 then 1 else 0) ≤ ε := by
  set A : (Fin (K + 1) → C) → ℕ → Fin K → F := fun c => pad fun i => g (a i c) with hA
  set c' : (Fin (K + 1) → C) → ℕ → F := fun c => pad fun i => φ (c i) with hc'
  have split : ∀ (c : Fin (K + 1) → C) (t : ℝ), t = ∑ j : Fin (K + 1), if jstar (A c) = j then t else 0 := fun c t => by
    rw [sum_eq_single ⟨jstar (A c), Nat.lt_succ_of_le (jstar_le _)⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm))
      (by simp), if_pos rfl]
  have one : ∀ j : Fin (K + 1), P.mean (fun c => if jstar (A c) = j then (if factor (A c) (c' c) = 0 then 1 else 0) else 0) ≤
      P.mean fun c => if jstar (A c) = j then ε else 0 := fun j => by
    refine (mean_avg P.isDist j _).trans_le (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (P.wt_nonneg c))
    have row : ∀ x, ∀ i ≤ j.1, A (update c j x) i = A c i := fun x => pad_before ha g c j x
    have js : ∀ x, jstar (A (update c j x)) = j ↔ jstar (A c) = j := fun x => by
      rw [jstar_eq_iff, jstar_eq_iff, DepRow_congr (row x)]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by
        rw [DepRow_congr fun i' hi' => row x i' (by omega)]
    rw [avg_apply]
    beta_reduce
    by_cases e : jstar (A c) = j
    · rw [if_pos e]
      refine le_trans (le_of_eq ?_) (hε j (∑ i : Fin j, coef (A c) j i * c' c i))
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      have f : factor (A (update c j x)) (c' (update c j x)) = φ x - ∑ i : Fin j, coef (A c) j i * c' c i := by
        unfold factor
        rw [(js x).2 e, coef_congr (row x)]
        congr 1
        · exact (pad_update φ c j x).1
        · exact sum_congr rfl fun i _ => congrArg _ ((pad_update φ c j x).2 i i.2)
      simp only [(js x).2 e, if_true, f, sub_eq_zero, mul_ite, mul_one, mul_zero]
    · simp [js, e]
  calc _ = ∑ j : Fin (K + 1), P.mean fun c => if jstar (A c) = j then (if factor (A c) (c' c) = 0 then 1 else 0) else 0 := by
        simp only [Inputs.mean]; rw [sum_comm]
        exact sum_congr rfl fun c _ => by rw [← mul_sum, ← split c]
    _ ≤ ∑ j : Fin (K + 1), P.mean fun c => if jstar (A c) = j then ε else 0 := sum_le_sum fun j _ => one j
    _ = ε := by
        simp only [Inputs.mean]; rw [sum_comm, sum_congr rfl fun c _ => by rw [← mul_sum, ← split c], ← sum_mul,
          P.wt_sum, one_mul]

theorem claimPool : ClaimPool := by
  intro F C M _ _ _ _ _ K L P φ ε a hε ha
  classical
  refine le_trans (sum_le_sum (g := fun c => P.wt c * ∑ p, if factor (pad fun i => a i c p) (pad fun i => φ p (c i)) = 0
    then 1 else 0) fun c _ => mul_le_mul_of_nonneg_left ?_ (P.wt_nonneg c)) ?_
  · beta_reduce
    split_ifs with h
    · exact sum_nonneg fun p _ => by split_ifs <;> norm_num
    · obtain ⟨p, hp⟩ := not_forall.1 h
      refine le_trans (le_of_eq (if_pos ?_).symm) (single_le_sum (f := fun p => if factor (pad fun i => a i c p)
        (pad fun i => φ p (c i)) = 0 then (1 : ℝ) else 0) (fun p _ => by split_ifs <;> norm_num) (mem_univ p))
      by_contra n
      obtain ⟨wt, hw⟩ := weights (M := M) _ _ n
      refine hp ⟨fun j => wt j, fun Y s => ?_⟩
      have := hw Y s
      rw [← Fin.sum_univ_eq_sum_range fun j => wt j • (∑ k, pad (fun i => a i c p) j k • Y k +
        pad (fun i => φ p (c i)) j • s)] at this
      simpa only [pad, Fin.is_lt, dif_pos] using this
  · simp only [mul_sum]
    rw [sum_comm]
    exact (sum_le_sum fun p _ => factor_zero_le P (φ p) (hε p) ha fun r => r p).trans (by simp)

end LowerBounds.Joint
