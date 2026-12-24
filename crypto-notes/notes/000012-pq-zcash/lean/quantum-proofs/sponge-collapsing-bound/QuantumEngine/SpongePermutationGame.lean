import QuantumEngine.PermutationSecondBound
import QuantumEngine.BitRegisters
/-! From the plain games to the form Knows; Theorem M for the sponge. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
open Matrix
variable {W : Type} [Fintype W] {b : ℕ}
def Run.comp (P Q : Run W (Bits b)) : Run W (Bits b) where
  q := P.q + Q.q
  v i := if i < P.q then P.v i else if i = P.q then Q.v 0 * P.v i else Q.v (i - P.q)
  uv i := by split_ifs; exacts [P.uv i, RegisterAdd.mul (Q.uv 0) (P.uv i), Q.uv _]
  ad i := if i < P.q then P.ad i else Q.ad (i - P.q)
  inv i := if i < P.q then P.inv i else Q.inv (i - P.q)
  ph i := if i < P.q then P.ph i else Q.ph (i - P.q)
  sg i := by split_ifs; exacts [P.sg i, Q.sg _]
  bal i := by split_ifs; exacts [P.bal i, Q.bal _]
theorem Run.comp_mat (P Q : Run W (Bits b)) (σ) (j : ℕ) : (P.comp Q).mat σ (P.q + j) = Q.mat σ j * P.mat σ P.q := by
  have a : ∀ i ≤ P.q, (P.comp Q).mat σ i = (if i < P.q then pm fun a => a else Q.v 0) * P.mat σ i := fun i hi => by
    have v : ∀ i ≤ P.q, (P.comp Q).v i = (if i < P.q then pm fun a => a else Q.v 0) * P.v i := fun i hi => by
      simp only [comp]; split_ifs; exacts [(pm_one _).symm, rfl, by omega]
    induction i with
    | zero => exact v 0 hi
    | succ i ih =>
      rw [mat, ih (by omega), v _ hi, if_pos (show i < P.q from hi), pm_one, mat, Matrix.mul_assoc]
      simp only [comp, if_pos (show i < P.q from hi)]
  induction j with
  | zero => exact (a _ le_rfl).trans (by rw [if_neg (lt_irrefl _), mat])
  | succ j ih =>
    rw [← Nat.add_assoc, mat, ih, mat, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [comp, if_neg (show ¬ P.q + j + 1 < P.q by omega), if_neg (show ¬ P.q + j + 1 = P.q by omega),
      if_neg (show ¬ P.q + j < P.q by omega), Nat.add_sub_cancel_left, show P.q + j + 1 - P.q = j + 1 by omega]
def Run.lft {T : Type} [Fintype T] (P : Run W (Bits b)) : Run (W × T) (Bits b) :=
  ⟨P.q, fun i => QueryEngine.lft (P.v i), fun i => lft_uni (P.uv i), fun i a => P.ad i a.1, fun i a => P.inv i a.1, fun i a => P.ph i a.1,
    fun i a => P.sg i a.1, fun i a => P.bal i a.1⟩
theorem Run.lft_mat {T : Type} [Fintype T] (P : Run W (Bits b)) (σ) (c : W → ℂ) (j : ℕ) {t : T} :
    P.lft.mat σ j *ᵥ QueryEngine.gr c (fun _ => t) = QueryEngine.gr (P.mat σ j *ᵥ c) fun _ => t := by
  induction j with
  | zero => exact lft_gr _ _ _
  | succ j ih =>
    rw [mat, mat, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ih, ← lft_gr (P.v (j + 1))]
    refine congrArg (QueryEngine.lft (P.v (j + 1)) *ᵥ ·) (funext fun a => ?_)
    simp only [mulVec_diagonal, QueryEngine.gr, lft, mul_ite, mul_zero]
    congr
theorem Run.lft_row {T : Type} [Fintype T] (P : Run W (Bits b)) (σ) (v : W × T → ℂ) (t : T) (j : ℕ) :
    (fun w => (P.lft.mat σ j *ᵥ v) (w, t)) = P.mat σ j *ᵥ fun w => v (w, t) := by
  have k : ∀ (m : Matrix W W ℂ) (v : W × T → ℂ), (fun w => (QueryEngine.lft m *ᵥ v) (w, t)) = m *ᵥ fun w => v (w, t) := fun m v =>
    funext fun w => by simp [QueryEngine.lft, mulVec, dotProduct, Fintype.sum_prod_type]
  induction j with
  | zero => exact k _ _
  | succ j ih =>
    rw [mat, mat, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← ih]
    refine (k _ _).trans (congrArg (P.v (j + 1) *ᵥ ·) (funext fun w => ?_))
    simp only [mulVec_diagonal]; rfl
/-- One unitary, no call. -/
def Run.fix (m : Matrix W W ℂ) (h : UniM m) : Run W (Bits b) :=
  ⟨0, fun _ => m, fun _ => h, fun _ _ => 0, fun _ _ => false, fun _ _ _ => 1, fun _ _ _ => abs_one, fun _ _ => Or.inl fun _ => rfl⟩
/-- A test ok between the stages, on whose failure the run is lost, can be kept in one more bit. -/
theorem flag (P Q : Run W (Bits b)) (i : W → ℂ) (ok : W → Prop) : ∃ (P' : Run (W × Bool) (Bits b)) (j : W × Bool → ℂ), P'.q = P.q ∧
    ∑ w, ‖j w‖ ^ 2 = ∑ w, ‖i w‖ ^ 2 ∧ (∀ σ w, (P'.mat σ P'.q *ᵥ j) w ≠ 0 → (P.mat σ P.q *ᵥ i) w.1 ≠ 0) ∧
    ∀ (acc : W → Prop) (ι : Type) [Fintype ι] (sel : W → ι),
      after (fun σ => P'.mat σ P'.q *ᵥ j) Q.lft (fun a => acc a.1 ∧ a.2 = true) (fun _ a => sel a.1)
        = after (fun σ w => if ok w then (P.mat σ P.q *ᵥ i) w else 0) Q acc fun _ => sel := by
  have u : UniM (pm fun a : W × Bool => (a.1, xor a.2 (decide (ok a.1)))) := pm_uni fun a c h => by
    obtain ⟨x, y⟩ := Prod.mk.inj h
    exact Prod.ext x (by rw [x] at y; simpa using y)
  have s : ∀ σ, (P.lft.comp (Run.fix _ u)).mat σ (P.lft.comp (Run.fix _ u)).q *ᵥ QueryEngine.gr i (fun _ => false)
      = QueryEngine.gr (P.mat σ P.q *ᵥ i) fun w => xor false (decide (ok w)) := fun σ =>
    (congrArg (· *ᵥ _) (Run.comp_mat _ _ σ 0)).trans (by rw [← mulVec_mulVec, Run.lft_mat]; exact pm_gr _ _ _)
  refine ⟨P.lft.comp (Run.fix _ u), QueryEngine.gr i fun _ => false, rfl, by simp [Fintype.sum_prod_type, QueryEngine.gr],
    fun σ w z => (@ite_ne_right_iff _ _ (_) _ _).1 (s σ ▸ z) |>.2, fun acc ι _ sel => sum_congr rfl fun d _ => ?_⟩
  simp only [prob, s, Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1
  refine sum_congr rfl fun σ _ => sum_congr rfl fun w _ => ?_
  rw [congrFun (Q.lft_row σ _ true Q.lft.q) w]
  simp only [and_true, Bool.false_eq_true, and_false, if_false, add_zero]
  refine if_congr Iff.rfl (congrArg (fun v : W → ℂ => ‖(Q.mat σ Q.q *ᵥ v) w‖ ^ 2) (funext fun w => ?_)) rfl
  by_cases a : sel w = d <;> by_cases c : ok w <;> simp [QueryEngine.gr, a, c]
def put (A : W → Bits b) : Run (W × Bits b) (Bits b) := XRun.run
  ⟨1, fun _ => pm fun a => a, fun _ => pm_uni Function.injective_id, fun _ => A, fun _ _ => false, fun _ _ => true⟩
theorem put_mat (A : W → Bits b) (σ) (c : W → ℂ) (τ) : (put A).mat σ 1 *ᵥ QueryEngine.gr c τ = QueryEngine.gr c fun w => τ w + σ (A w) := by
  rw [show (put A).mat σ 1 = _ from XRun.run_mat _ σ]
  simp only [XRun.mat, pm_mul]
  exact pm_gr _ _ _
theorem prob_gr (f : Equiv.Perm (Bits b) → W → ℂ) (τ : Equiv.Perm (Bits b) → W → Bits b) (acc : W → Prop) :
    prob (fun σ => QueryEngine.gr (f σ) (τ σ)) (fun a => acc a.1) = prob f acc := by
  simp only [prob, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun σ _ => sum_congr rfl fun w _ => ?_
  split_ifs <;> simp [QueryEngine.gr, apply_ite]
variable (𝒮 𝒯 : Run W (Bits b)) (i : W → ℂ)
/-- With n more calls in each stage, the registers between the stages hold K σ w, and no chance moves. -/
def Knows {α : Type} (n : ℕ) (K : Equiv.Perm (Bits b) → W → α) : Prop :=
  ∃ (W' : Type) (_ : Fintype W') (ρ : W' → W) (κ : W' → α) (𝒮' 𝒯' : Run W' (Bits b)) (i' : W' → ℂ), 𝒮'.q = 𝒮.q + n ∧
    𝒯'.q = 𝒯.q + n ∧ ∑ w, ‖i' w‖ ^ 2 = ∑ w, ‖i w‖ ^ 2 ∧
    (∀ σ w, (𝒮'.mat σ 𝒮'.q *ᵥ i') w ≠ 0 → (𝒮.mat σ 𝒮.q *ᵥ i) (ρ w) ≠ 0 ∧ κ w = K σ (ρ w)) ∧
    (∀ (s : Equiv.Perm (Bits b) → W → Prop), prob (fun σ w => if s σ (ρ w) then (𝒮'.mat σ 𝒮'.q *ᵥ i') w else 0) (fun _ => True)
      = prob (fun σ w => if s σ w then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0) fun _ => True) ∧
    ∀ (acc : W → Prop) (s : Equiv.Perm (Bits b) → W → Prop), prob (fun σ => 𝒯'.mat σ 𝒯'.q *ᵥ fun w => if s σ (ρ w) then (𝒮'.mat σ 𝒮'.q *ᵥ i') w else 0) (fun w => acc (ρ w))
      = prob (fun σ => 𝒯.mat σ 𝒯.q *ᵥ fun w => if s σ w then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0) acc
variable {𝒮 𝒯 i}
theorem Knows.step {α : Type} {n : ℕ} {K K' : Equiv.Perm (Bits b) → W → α} (h : Knows 𝒮 𝒯 i n K) (A : W → α → Bits b)
    (g : W → α → Bits b → α) (e : ∀ σ w, K' σ w = g w (K σ w) (σ (A w (K σ w)))) : Knows 𝒮 𝒯 i (n + 1) K' := by
  obtain ⟨W', _, ρ, κ, P, Q, j, a1, a2, a3, a4, a5, a6⟩ := h
  have s : ∀ σ, (P.lft.comp (put fun w => A (ρ w) (κ w))).mat σ (P.lft.comp (put fun w => A (ρ w) (κ w))).q *ᵥ QueryEngine.gr j (fun _ => 0)
      = QueryEngine.gr (P.mat σ P.q *ᵥ j) fun w => 0 + σ (A (ρ w) (κ w)) := fun σ =>
    (congrArg (· *ᵥ _) (Run.comp_mat _ _ σ 1)).trans (by rw [← mulVec_mulVec, Run.lft_mat, put_mat]; rfl)
  have c : ∀ (q : W' → Prop) f τ, (fun a : W' × Bits b => if q a.1 then QueryEngine.gr f τ a else 0) = QueryEngine.gr (fun w => if q w then f w else 0) τ :=
    fun q f τ => funext fun a => by simp only [QueryEngine.gr]; split_ifs <;> rfl
  refine ⟨W' × Bits b, inferInstance, fun a => ρ a.1, fun a => g (ρ a.1) (κ a.1) a.2, P.lft.comp (put fun w => A (ρ w) (κ w)),
    (put fun w => A (ρ w) (κ w)).comp Q.lft, QueryEngine.gr j fun _ => 0, congrArg (· + 1) a1, (Nat.add_comm _ _).trans (congrArg (· + 1) a2),
    by rw [Fintype.sum_prod_type, ← a3]; simp [QueryEngine.gr, apply_ite], fun σ a z => ?_, fun q => ?_, fun acc q => ?_⟩
  · rw [s] at z
    obtain ⟨x, y⟩ := (@ite_ne_right_iff _ _ (_) _ _).1 z
    exact ⟨(a4 σ _ y).1, by beta_reduce at x ⊢; rw [e, ← (a4 σ _ y).2, x, zero_add]⟩
  · rw [← a5, ← prob_gr _ (fun σ w => 0 + σ (A (ρ w) (κ w))) fun _ => True]
    refine congrArg (prob · _) (funext fun σ => ?_)
    rw [s, c fun w => q σ (ρ w)]
  · rw [← a6, ← prob_gr _ (fun _ _ => 0) fun w => acc (ρ w)]
    refine congrArg (prob · _) (funext fun σ => ?_)
    rw [s, c fun w => q σ (ρ w), ← Run.lft_mat]
    refine (congrArg (· *ᵥ _) (Run.comp_mat _ _ σ Q.q)).trans ?_
    rw [← mulVec_mulVec, show (put fun w => A (ρ w) (κ w)).q = 1 from rfl, put_mat]
    simp only [zero_add, show ∀ x : Bits b, x + x = 0 from fun x => funext fun _ => CharTwo.add_self_eq_zero _]
variable {I Dg In : Type} (S : Spg (Bits b) I Dg)
/-- The calls of the sponge on the blocks ms, last block first. -/
def Spg.chain (σ : Equiv.Perm (Bits b)) : List (Bits b) → List (Bits b × Bits b)
  | [] => []
  | m :: ms => (S.en (chain σ ms) + m, σ (S.en (chain σ ms) + m)) :: chain σ ms
def Spg.spell : List (Bits b × Bits b) → List (Bits b)
  | [] => []
  | e :: l => (e.1 - S.en l) :: spell l
/-- An injective padding to 1 to ℓ blocks that leave the inner part alone; the digest. -/
structure Spg.Pad (pad : In → List (Bits b)) : Prop where
  inj : Function.Injective pad
  ne : ∀ x, pad x ≠ []
  len : ∀ x, (pad x).length ≤ S.ℓ
  out : ∀ x, ∀ m ∈ pad x, ∀ v, S.inn (v + m) = S.inn v
def Spg.hash (pad : In → List (Bits b)) (σ : Equiv.Perm (Bits b)) (x : In) : Dg := S.cut (S.en (S.chain σ (pad x)))
/-- The collapsing game for the hash H.  Stage 𝒮 runs from i and leaves k inputs tup.  The challenger measures the test ok of the
registers and the inputs' digests, and stops the run if it fails.  It measures the digests, or the inputs.  Stage 𝒯 ends in acc. -/
def gap [Fintype Dg] [Fintype In] (H : Equiv.Perm (Bits b) → In → Dg) (𝒮 : Run W (Bits b)) (i : W → ℂ) {k : ℕ} (tup : W → Fin k → In)
    (ok : W → (Fin k → Dg) → Prop) (𝒯 : Run W (Bits b)) (acc : W → Prop) : ℝ :=
  |after (fun σ w => if ok w (fun l => H σ (tup w l)) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0) 𝒯 acc (fun σ w l => H σ (tup w l))
    - after (fun σ w => if ok w (fun l => H σ (tup w l)) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0) 𝒯 acc fun _ => tup|
/-- Measuring s tells r, if r is a function of s. -/
theorem after_fine (f : Equiv.Perm (Bits b) → W → ℂ) (𝒯 : Run W (Bits b)) (acc : W → Prop) {ι κ : Type} [Fintype ι] [Fintype κ]
    (r : Equiv.Perm (Bits b) → W → ι) (s : Equiv.Perm (Bits b) → W → κ) (h : ∀ σ w w', s σ w = s σ w' → r σ w = r σ w') :
    after f 𝒯 acc s = after f 𝒯 acc fun σ w => (r σ w, s σ w) := by
  simp only [after, prob, ← sum_div, Fintype.sum_prod_type_right]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun σ _ => ?_
  by_cases c : ∃ w, s σ w = d
  · obtain ⟨w, rfl⟩ := c
    rw [sum_eq_single (r σ w) (fun x _ n => ?_) (by simp)]
    · refine sum_congr rfl fun y _ => if_congr Iff.rfl (congrArg (fun v : W → ℂ => ‖(𝒯.mat σ 𝒯.q *ᵥ v) y‖ ^ 2) (funext fun w' => ?_)) rfl
      by_cases a : s σ w' = s σ w
      exacts [by simp [a, h _ _ _ a], by simp [a]]
    · have : ∀ w', ¬ (r σ w' = x ∧ s σ w' = s σ w) := fun w' e => n (e.1.symm.trans (h _ _ _ e.2))
      simp [this, show (fun _ : W => (0 : ℂ)) = 0 from rfl]
  · push Not at c
    simp [c, show (fun _ : W => (0 : ℂ)) = 0 from rfl]
theorem valid_gap [Fintype Dg] [Fintype In] (H : Equiv.Perm (Bits b) → In → Dg) {k : ℕ} (tup : W → Fin k → In) (dg : W → Fin k → Dg)
    (pre : ∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 → ∀ l, H σ (tup w l) = dg w l) (acc : W → Prop) :
    |after (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) 𝒯 acc (fun _ => dg) - after (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) 𝒯 acc fun _ w => (dg w, tup w)|
      = gap H 𝒮 i tup (fun w y => y = dg w) 𝒯 acc := by
  rw [gap, after_fine _ 𝒯 acc (fun σ w l => H σ (tup w l)) (fun _ => tup) fun _ _ _ h => by rw [h]]
  congr 2 <;> refine sum_congr rfl fun d _ => congrArg (prob · acc) (funext fun σ => congrArg _ (funext fun w => ?_)) <;>
    by_cases z : (𝒮.mat σ 𝒮.q *ᵥ i) w = 0
  exacts [by simp [z], by simp [funext (pre σ w z)], by simp [z], by simp [funext (pre σ w z)]]
theorem Spg.chain_spec (σ) : ∀ ms, S.spell (S.chain σ ms) = ms ∧ (S.chain σ ms).length = ms.length ∧
    (∀ e ∈ S.chain σ ms, σ e.1 = e.2) ∧ ∀ D, (∀ m ∈ ms, ∀ v, S.inn (v + m) = S.inn v) → (∀ e ∈ S.chain σ ms, e ∈ D) → S.Ch D (S.chain σ ms)
  | [] => ⟨rfl, rfl, by simp [chain], fun _ _ _ => trivial⟩
  | m :: ms => by
    obtain ⟨a, c, d, e⟩ := chain_spec σ ms
    exact ⟨by simp [chain, spell, a], congrArg (· + 1) c, List.forall_mem_cons.2 ⟨rfl, d⟩, fun D x y =>
      ⟨y _ List.mem_cons_self, x _ List.mem_cons_self _, e D (List.forall_mem_cons.1 x).2 (List.forall_mem_cons.1 y).2⟩⟩
variable {S} {pad : In → List (Bits b)} (P : S.Pad pad) {k : ℕ} (tup : W → Fin k → In)
include P
theorem knows_all : Knows 𝒮 𝒯 i (k * S.ℓ) fun σ w j => S.chain σ (pad (tup w j)) := by
  have : ∀ n, Knows 𝒮 𝒯 i n fun σ w (j : Fin k) => S.chain σ ((pad (tup w j)).drop ((j + 1) * S.ℓ - n)) := fun n => by
    induction n with
    | zero => exact ⟨W, _, fun w => w, fun _ _ => [], 𝒮, 𝒯, i, rfl, rfl, rfl, fun σ w z => ⟨z, funext fun j => (congrArg (S.chain σ)
        (List.drop_eq_nil_of_le ((P.len _).trans (Nat.le_mul_of_pos_left _ j.1.succ_pos)))).symm⟩, fun _ => rfl, fun _ _ => rfl⟩
    | succ n ih =>
      by_cases c : ∃ j : Fin k, j * S.ℓ ≤ n ∧ n < (j + 1) * S.ℓ
      swap
      · refine ih.step (fun _ _ => 0) (fun _ x _ => x) fun σ w => funext fun j => ?_
        have l := P.len (tup w j)
        have := not_and_or.1 (not_exists.1 c j)
        rw [Nat.succ_mul] at *
        rcases this with a | a
        exacts [by rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)], by congr 2; omega]
      obtain ⟨j, c1, c2⟩ := c
      refine ih.step (fun w x => S.en (x j) + (pad (tup w j)).getD ((j + 1) * S.ℓ - (n + 1)) 0) (fun w x y j' =>
        if j' = j ∧ (j + 1) * S.ℓ - (n + 1) < (pad (tup w j)).length then
          (S.en (x j) + (pad (tup w j)).getD ((j + 1) * S.ℓ - (n + 1)) 0, y) :: x j else x j') fun σ w => funext fun j' => ?_
      have l := P.len (tup w j')
      beta_reduce
      split_ifs with d
      · obtain ⟨rfl, d⟩ := d
        rw [List.drop_eq_getElem_cons d, List.getD_eq_getElem _ _ d, show (j' + 1) * S.ℓ - (n + 1) + 1 = (j' + 1) * S.ℓ - n by omega]
        rfl
      rcases lt_trichotomy j' j with a | rfl | a
      · have := Nat.mul_le_mul_right S.ℓ (show j'.1 + 1 ≤ j from a)
        congr 2; omega
      · rw [List.drop_eq_nil_of_le (by simpa using d), List.drop_eq_nil_of_le (by simp at d; omega)]
      · have := Nat.mul_le_mul_right S.ℓ (show j.1 + 1 ≤ j' from a)
        rw [Nat.succ_mul j'.1, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  convert this _ using 5 with σ w j
  rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right _ j.2), List.drop_zero]
/-- The pairs of k lists, cut to ℓ each. -/
def pairs (ℓ : ℕ) (x : Fin k → List (Bits b × Bits b)) : Rc (Bits b) := univ.biUnion fun j => ((x j).take ℓ).toFinset
omit P in
theorem pairs_card (ℓ : ℕ) (x : Fin k → List (Bits b × Bits b)) : (pairs ℓ x).card ≤ k * ℓ :=
  (card_biUnion_le_card_mul _ _ ℓ fun j _ => (List.toFinset_card_le _).trans (List.length_take_le _ _)).trans (by simp)
theorem pairs_spec (σ) (x : Fin k → In) : (∀ e ∈ pairs S.ℓ fun j => S.chain σ (pad (x j)), σ e.1 = e.2) ∧
    ∀ j, S.Path (pairs S.ℓ fun j => S.chain σ (pad (x j))) (S.chain σ (pad (x j))) := by
  refine ⟨fun e h => ?_, fun j => ?_⟩
  · obtain ⟨j, -, h⟩ := mem_biUnion.1 h
    exact (S.chain_spec σ _).2.2.1 e (List.mem_of_mem_take (List.mem_toFinset.1 h))
  have s := S.chain_spec σ (pad (x j))
  have l := s.2.1.trans_le (P.len _)
  exact ⟨s.2.2.2 _ (P.out _) fun e h => mem_biUnion.2 ⟨j, mem_univ _, List.mem_toFinset.2 (by rwa [List.take_of_length_le l])⟩,
    fun z => P.ne _ (List.length_eq_zero_iff.1 (s.2.1.symm.trans (by rw [z]; rfl))), l⟩
variable {p pc pc' : ℝ} (fl : S.Flat p pc) (c : pc' = pc ∨ pc' = 0 ∧ S.ℓ ≤ 1 ∧ pc ≤ p) (hi : ∑ w, ‖i w‖ ^ 2 = 1) {t : ℕ} (t1 : 1 ≤ t)
  (ht : 4096 * t ≤ Fintype.card (Bits b))
include fl c hi t1 ht
theorem plain_collision (out : W → Fin 2 → In) (e : t = 𝒮.q + 2 * S.ℓ) :
    prob (fun σ w => if out w 0 ≠ out w 1 ∧ S.hash pad σ (out w 0) = S.hash pad σ (out w 1) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0)
      (fun _ => True) ≤ (√(1.34 * (t + 1) ^ 3 * (p + pc')) + nu (Fintype.card (Bits b)) t) ^ 2 := by
  obtain ⟨W', _, ρ, κ, Q, -, j, a1, -, a3, a4, a5, -⟩ := knows_all (𝒮 := 𝒮) (𝒯 := 𝒮) (i := i) P out
  refine le_trans (le_of_eq (by convert (a5 _).symm)) (le_trans ?_ (perm_bad_bound fl c t1 ht Q (by omega) (a3.trans hi)
    (Λ := fun w => pairs S.ℓ (κ w)) (fun w => (pairs_card _ _).trans (by omega)) fun σ w z => (a4 σ w z).2 ▸ (pairs_spec P σ _).1))
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => sum_le_sum fun w _ => ?_) (Nat.cast_nonneg _)
  rw [if_pos trivial]
  beta_reduce
  by_cases z : (Q.mat σ Q.q *ᵥ j) w = 0
  · simp [z]
  by_cases x : out (ρ w) 0 ≠ out (ρ w) 1 ∧ S.hash pad σ (out (ρ w) 0) = S.hash pad σ (out (ρ w) 1)
  swap; · rw [if_neg x]; split_ifs <;> simp
  rw [if_pos x, if_pos (show S.Bad (pairs S.ℓ (κ w)) from (a4 σ w z).2 ▸ ⟨_, _, fun n => x.1 (P.inj ((S.chain_spec σ _).1.symm.trans ((congrArg S.spell n).trans
    (S.chain_spec σ _).1))), Or.inl ⟨(pairs_spec P σ _).2 0, (pairs_spec P σ _).2 1, x.2⟩⟩)]
theorem plain_gap [Fintype Dg] [Fintype In] (k1 : 1 ≤ k) {t₁ t₂ : ℕ} (e1 : t₁ = 𝒮.q + k * S.ℓ) (e2 : t₂ = 𝒯.q + k * S.ℓ)
    (e : t = t₁ + t₂) (ok : W → (Fin k → Dg) → Prop) (acc : W → Prop) {a u : ℝ} (ha : a = √(1.34 * (t₁ + 1) ^ 3 * (p + pc')))
    (hu : u = 1.733 * ∑ j ∈ range (t₂ + 1), √(k * p + (t₁ + j + 1 : ℕ) * pc')) :
    gap (S.hash pad) 𝒮 i tup ok 𝒯 acc ≤ a ^ 2 + 6 * a * u + 3 * u ^ 2 + 7 * nu (Fintype.card (Bits b)) t := by
  obtain ⟨W', _, ρ, κ, Q, R, j, a1, a2, a3, a4, -, a6⟩ := knows_all (𝒮 := 𝒮) (𝒯 := 𝒯) (i := i) P tup
  obtain ⟨Q', j', b1, b2, b3, b4⟩ := flag Q R j fun w => ok (ρ w) fun l => S.cut (S.en (κ w l))
  have : Nonempty In := by
    obtain ⟨w, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hi.trans_ne one_ne_zero)
    exact ⟨tup w ⟨0, k1⟩⟩
  rw [← e1, ← b1] at a1; rw [← e2] at a2
  refine le_trans (le_of_eq ?_) (perm_second_bound fl c Q' R.lft (by rw [e, ← a1, ← a2]; rfl) t1 k1 ht (b2.trans (a3.trans hi))
    (Λ := fun w => pairs S.ℓ (κ w.1)) (fun w => (pairs_card _ _).trans (by omega)) (fun w l => S.cut (S.en (κ w.1 l))) (fun w => κ w.1)
    (fun x j => Function.invFun pad (S.spell (x j)))
    (fun σ w z => (a4 σ _ (b3 σ w z)).2 ▸ ⟨(pairs_spec P σ _).1, fun l => ⟨(pairs_spec P σ _).2 l, rfl⟩⟩)
    (fun w => acc (ρ w.1) ∧ w.2 = true) (a1 ▸ ha) (by rw [hu, ← a1, ← a2]; rfl))
  rw [b4 (fun w => acc (ρ w)) _ fun w l => S.cut (S.en (κ w l)), b4 (fun w => acc (ρ w)) _
    fun w => (fun l => S.cut (S.en (κ w l)), fun l => Function.invFun pad (S.spell (κ w l))), gap,
    after_fine _ 𝒯 acc (fun σ w l => S.hash pad σ (tup w l)) (fun _ => tup) fun _ _ _ h => by rw [h]]
  have k : ∀ (ι : Type) [Fintype ι] (s : Equiv.Perm (Bits b) → W → ι) (s' : W' → ι),
      (∀ σ w, κ w = (fun l => S.chain σ (pad (tup (ρ w) l))) → s' w = s σ (ρ w)) →
      after (fun σ w => if ok w (fun l => S.hash pad σ (tup w l)) then (𝒮.mat σ 𝒮.q *ᵥ i) w else 0) 𝒯 acc s = after (fun σ w =>
        if ok (ρ w) (fun l => S.cut (S.en (κ w l))) then (Q.mat σ Q.q *ᵥ j) w else 0) R (fun w => acc (ρ w)) fun _ => s' := by
    refine fun ι _ s s' h => sum_congr rfl fun d _ => ?_
    refine Eq.trans ?_ ((a6 acc fun σ w => s σ w = d ∧ ok w fun l => S.hash pad σ (tup w l)).symm.trans ?_)
    · congr 1; funext σ; congr 1; funext w
      by_cases a : s σ w = d <;> simp [a]
    congr 1; funext σ; congr 1; funext w
    by_cases z : (Q.mat σ Q.q *ᵥ j) w = 0
    · simp [z]
    · by_cases a : s σ (ρ w) = d <;> simp [h σ w (a4 σ w z).2, (a4 σ w z).2, a, Spg.hash]
  congr 2
  · refine k _ _ _ fun σ w h => ?_
    rw [h]; rfl
  · refine k _ _ _ fun σ w h => ?_
    simp only [h, fun m => (S.chain_spec σ m).1, Function.leftInverse_invFun P.inj _]; rfl
omit P fl c hi t1 ht
/-- The sponge on bit strings: c inner bits, a cut to any s bits. -/
def bitSpg {c s : ℕ} (ec : Fin c ↪ Fin b) (es : Fin s ↪ Fin b) (v0 : Bits b) (ℓ : ℕ) : Spg (Bits b) (Bits c) (Bits s) :=
  ⟨fun y i => y (ec i), fun y i => y (es i), v0, ℓ⟩
theorem bit_ok {c s : ℕ} (ec : Fin c ↪ Fin b) (es : Fin s ↪ Fin b) (v0 : Bits b) (ℓ : ℕ) :
    (bitSpg ec es v0 ℓ).Flat (1 / 2 ^ s) (1 / 2 ^ c) ∧ ∀ pad : In → List (Bits b), Function.Injective pad →
      (∀ x, pad x ≠ [] ∧ (pad x).length ≤ ℓ ∧ ∀ m ∈ pad x, ∀ i, m (ec i) = 0) → (bitSpg ec es v0 ℓ).Pad pad :=
  ⟨⟨by positivity, by positivity, fun d => by convert bits_flat es d using 3; congr, fun d => by
    convert bits_flat ec d using 3; congr⟩, fun pad a h => ⟨a, fun x => (h x).1, fun x => (h x).2.1, fun x m hm v =>
      funext fun i => by simp [bitSpg, (h x).2.2 m hm i]⟩⟩

end QueryEngine.IdealPermModel
