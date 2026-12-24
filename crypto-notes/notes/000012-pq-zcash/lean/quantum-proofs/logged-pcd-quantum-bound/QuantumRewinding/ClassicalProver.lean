import QuantumRewinding.ClassicalQueries
import QuantumRewinding.PotentialStep
/-! A classical prover as an adversary: n queries, each address a function of the earlier answers. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical
variable {A Pt Val : Type} [Fintype A] [DecidableEq A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]

/-- The permutation a ↦ σ g a of the register, controlled by the cells g. -/
def perm (σ : (Pt → Val) → A → A) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  ctrl fun g => Matrix.of fun a a' => if a' = σ g a then 1 else 0
theorem perm_ap (σ : (Pt → Val) → A → A) (x : Sp A Pt Val) (b : Bas A Pt Val) : perm σ x b = x (σ b.2 b.1, b.2) := by
  simp [perm]
theorem perm_uni {σ : (Pt → Val) → A → A} (h : ∀ g a, σ g (σ g a) = a) : Uni (perm σ) := by
  have i : Function.Involutive fun b : Bas A Pt Val => (σ b.2 b.1, b.2) := fun b => by simp [h]
  have sy : (perm σ).IsSymmetric := fun x y => by
    simp only [PiLp.inner_apply, perm_ap]
    exact Fintype.sum_bijective _ i.bijective _ _ fun b => by rw [show (σ b.2 (σ b.2 b.1), b.2) = b from i b]
  have sq : perm σ * perm σ = 1 := by
    ext x b; rw [Module.End.mul_apply, perm_ap, perm_ap]; exact congrArg x (i b)
  exact ⟨by rw [sym_adj sy, sq], by rw [sym_adj sy, sq]⟩
theorem perm_id : perm (fun (_ : Pt → Val) (a : A) => a) = 1 := by ext x b; simp [perm_ap]

omit [DecidableEq A] in
/-- Every cell is uniform at the end of any run. -/
theorem Adv.cell_prob [Nonempty Val] (𝒜 : Adv A Pt Val) (z : Pt) (S : Finset Val) :
    (S.card : ℝ) / Fintype.card Val ≤ ‖pj (fun b : Bas A Pt Val => b.2 z ∈ S) 𝒜.φ‖ ^ 2 := by
  have c : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
  have k : ∀ T : Finset Val, ‖pj (fun b : Bas A Pt Val => b.2 z ∈ T) 𝒜.φ‖ ^ 2 ≤ T.card / Fintype.card Val := fun T => by
    have u : Uni (At 𝒜.U 𝒜.O 𝒜.q 0) := run_uni 𝒜.uniU 𝒜.uniO _ _
    have u0 : Uni (𝒜.U 0) := 𝒜.uniU 0
    have p := fun W => pj_ctrl (A := A) (fun g : Pt → Val => g z ∈ T) W
    rw [Adv.φ, ← Module.End.mul_apply, At, run_comm (U := 𝒜.U) (O := 𝒜.O) (fun _ => p _) (fun _ => p _), Module.End.mul_apply, ← At, u.norm,
      ← Module.End.mul_apply, Adv.U, p, Module.End.mul_apply, ← Adv.U, u0.norm, ← 𝒜.init_unif z]
    refine (dens_bound z univ_nonempty T (ε := T.card / Fintype.card Val) ?_ _).trans_eq (by rw [𝒜.unit]; simp)
    rw [univ_inter, card_univ, div_mul_cancel₀ _ c.ne']
  have a := pj_le_or (p := fun _ => True) (q := fun b : Bas A Pt Val => b.2 z ∈ S) (r := fun b => b.2 z ∈ Sᶜ)
    (fun b _ => by simpa using Classical.em _) 𝒜.φ
  have e := k Sᶜ
  rw [pj_true fun _ => trivial, Module.End.one_apply, 𝒜.φ_norm] at a
  rw [card_compl, Nat.cast_sub (card_le_univ _), sub_div, div_self c.ne'] at e
  linarith

/-- A strategy: the address of query t depends on the answers below t only. -/
structure Strategy (Pt Val : Type) where
  n : ℕ
  v0 : Val
  addr : ℕ → (ℕ → Val) → Pt
  loc : ∀ t a a', (∀ i < t, a i = a' i) → addr t a = addr t a'

namespace Strategy
variable (s : Strategy Pt Val)
/-- The register lists the n answers. -/
def ans (a : Fin s.n → Val) (i : ℕ) : Val := if h : i < s.n then a ⟨i, h⟩ else s.v0
/-- Exchange v₀ and v in entry t. -/
def put (t : ℕ) (v : Val) (a : Fin s.n → Val) : Fin s.n → Val := fun i => if i = t then Equiv.swap s.v0 v (a i) else a i
theorem ans_put (t : ℕ) (v : Val) (a : Fin s.n → Val) {i : ℕ} (ne : i ≠ t) : s.ans (s.put t v a) i = s.ans a i := by
  unfold ans; split_ifs <;> simp [put, ne]
theorem addr_put {i t : ℕ} (h : i ≤ t) (v : Val) (a : Fin s.n → Val) : s.addr i (s.ans (s.put t v a)) = s.addr i (s.ans a) :=
  s.loc _ _ _ fun j hj => s.ans_put t v a (by omega)
theorem put_put (t : ℕ) (v : Val) (a : Fin s.n → Val) : s.put t v (s.put t v a) = a := by
  funext i; simp only [put]; split_ifs <;> simp
def step (t : ℕ) (g : Pt → Val) (a : Fin s.n → Val) : Fin s.n → Val := s.put t (g (s.addr t (s.ans a))) a
theorem step_step (t : ℕ) (g : Pt → Val) (a : Fin s.n → Val) : s.step t g (s.step t g a) = a := by
  rw [step, step, s.addr_put le_rfl, put_put]
variable [Fintype (Fin s.n → Val)] [DecidableEq (Fin s.n → Val)]
theorem query (t : ℕ) : (ctrl fun g : Pt → Val => Matrix.of fun a a' => if s.addr t (s.ans a) = s.addr t (s.ans a') then
    (Matrix.of fun a a' => if a' = s.put t (g (s.addr t (s.ans a))) a then (1 : ℂ) else 0) a a' else 0) = perm (s.step t) := by
  unfold perm; congr; funext g; ext a a'
  by_cases e : a' = s.step t g a
  · simp [e, step, s.addr_put le_rfl]
  · simp [show a' ≠ s.put t (g (s.addr t (s.ans a))) a from e, e]
/-- The adversary that follows the strategy. -/
def adv : Adv (Fin s.n → Val) Pt Val where
  q := s.n
  u _ := Matrix.of fun a a' => if a' = a then 1 else 0
  addr t a := s.addr t (s.ans a)
  o t v := Matrix.of fun a a' => if a' = s.put t v a then 1 else 0
  uniU _ := perm_uni (σ := fun _ a => a) fun _ _ => rfl
  uniO t := s.query t ▸ perm_uni (s.step_step t)
  init := WithLp.toLp 2 fun b => if b.1 = fun _ => s.v0 then (((√(Fintype.card (Pt → Val)))⁻¹ : ℝ) : ℂ) else 0
  unit := by
    have : Nonempty Val := ⟨s.v0⟩
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, reg_norm, Fintype.sum_prod_type,
      Finset.sum_eq_single (fun _ => s.v0) (fun a _ ne => by simp [ne]) (by simp)]
    simp only [if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_sq, Finset.sum_const, card_univ,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  unif _ _ _ := rfl
theorem adv_U (t : ℕ) : s.adv.U t = 1 := perm_id
theorem adv_O (t : ℕ) : s.adv.O t = perm (s.step t) := s.query t
/-- After t queries the first t entries are the answers and the others are v₀. -/
def done (t : ℕ) (b : Bas (Fin s.n → Val) Pt Val) : Prop :=
  ∀ i, s.ans b.1 i = if i < t then b.2 (s.addr i (s.ans b.1)) else s.v0
theorem run_done : ∀ k t (x : Sp (Fin s.n → Val) Pt Val), t + k ≤ s.n → (∀ b, x b ≠ 0 → s.done t b) →
    ∀ b, run s.adv.U s.adv.O t k x b ≠ 0 → s.done (t + k) b
  | 0, _, _, _, h => h
  | k + 1, t, x, le, h => by
    rw [run, adv_U, one_mul, Module.End.mul_apply, show t + (k + 1) = t + 1 + k by omega]
    refine run_done k (t + 1) _ (by omega) fun b ne i => ?_
    rw [adv_O, perm_ap] at ne
    have e := h _ ne i
    rcases lt_trichotomy i t with c | rfl | c
    · rw [if_pos c, step, s.ans_put _ _ _ c.ne, s.addr_put c.le] at e
      rw [if_pos (by omega), e]
    · rw [if_neg (lt_irrefl _), ans, dif_pos (by omega)] at e
      simp only [step, put, if_true, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e
      rw [if_pos (by omega), ← e, ans, dif_pos (by omega)]
    · rw [if_neg (by omega), step, s.ans_put _ _ _ c.ne'] at e
      rw [if_neg (by omega), e]
/-- At the end the register holds the oracle's answers. -/
theorem answers {b : Bas (Fin s.n → Val) Pt Val} (ne : s.adv.φ b ≠ 0) {i : ℕ} (hi : i < s.n) :
    s.ans b.1 i = b.2 (s.addr i (s.ans b.1)) := by
  have := s.run_done s.n 0 (s.adv.U 0 s.adv.init) (by omega) (fun b ne i => by
    rw [adv_U] at ne
    have e : b.1 = fun _ => s.v0 := by_contra fun c => ne (if_neg c)
    simp [ans, e]) b ne i
  rwa [if_pos (by omega)] at this
/-- All its queries are classical. -/
def flags : Flags s.adv 0 s.n where
  cl t a := some (s.addr t (s.ans a))
  diag i t h _ v := ⟨by
    ext x b; simp only [Module.End.mul_apply, adv_O, pj_ap, perm_ap, step, s.addr_put h]; congr, by rw [adv_U]; exact Commute.one_right _⟩
  use _ _ _ e := Option.some.inj e
  set _ _ := (card_filter_le _ _).trans (card_range _).le
  unset _ _ := by simp
end Strategy

/-- Adversaries against a proof format, and the probability of acceptance. -/
abbrev Data.Adv (M : Data) := QuantumRewinding.Adv M.A M.Pt M.Val
section
variable (M : Data) (σ : Strategy M.Pt M.Val) (i : Fintype (Fin σ.n → M.Val))
def Data.follow : QuantumRewinding.Adv (Fin σ.n → M.Val) M.Pt M.Val := σ.adv
def Data.followFlags : QuantumRewinding.Flags (M.follow σ i) 0 σ.n := σ.flags
theorem Data.follow_answers {b} (ne : (M.follow σ i).φ b ≠ 0) {j : ℕ} (hj : j < σ.n) :
    σ.ans b.1 j = b.2 (σ.addr j (σ.ans b.1)) := σ.answers ne hj
end
def Data.accept (M : Data) (𝒜 : M.Adv) : ℝ := ‖pj M.acc 𝒜.φ‖ ^ 2
theorem Data.accept_one {M : Data} {𝒜 : M.Adv} (h : ∀ b, 𝒜.φ b ≠ 0 → M.acc b) : M.accept 𝒜 = 1 := by
  rw [accept, pj_fix_iff.2 h, 𝒜.φ_norm]
theorem Data.accept_ge {M : Data} [Nonempty M.Val] {𝒜 : M.Adv} (z : M.Pt) (S : Finset M.Val)
    (h : ∀ b, 𝒜.φ b ≠ 0 → b.2 z ∈ S → M.acc b) : (S.card : ℝ) / Fintype.card M.Val ≤ M.accept 𝒜 := by
  refine (𝒜.cell_prob z S).trans ?_
  rw [accept, pj_norm, pj_norm]
  refine sum_le_sum fun b _ => ?_
  by_cases ne : 𝒜.φ b = 0
  · simp [ne]
  split_ifs with c c'
  exacts [le_rfl, absurd (h b ne c) c', sq_nonneg _, le_rfl]

end QuantumRewinding
