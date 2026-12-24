import Indifferentiability.SharpCore
/-! Theorem 4: a uniform permutation against the compressed oracle. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff
open QueryEngine.IdealPermModel (Rc core_sharp)

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A]
/-- The query that adds g of the answer to a register: g = id is ordinary, g y = (1, y) is marked. -/
def addCall {W Z : Type} [AddGroup Z] (ad : W → Option (Bool × X)) (g : X → Z) : Call (W × Z) X :=
  ⟨fun a => ad a.1, fun a y => (a.1, a.2 + g y), fun _ _ _ _ e => by simpa [Prod.ext_iff] using e, fun _ _ => rfl⟩
/-- The lookup; it does nothing if the record has no answer. -/
def Call.find (Q : Call A X) (a : A) (D : Rc X) : A := ((Q.ad a).bind fun q => (val q.1 q.2 D).map (Q.act a)).getD a
/-- The compressed permutation oracle. -/
def Call.cpO (Q : Call A X) : Matrix (A × Rc X) (A × Rc X) ℂ :=
  Q.sw (fun _ _ => True) * pm (fun z => (Q.find z.1 z.2, z.2)) * Q.sw fun _ _ => True
/-- Queries, each followed by a matrix on A. -/
def runP (π : Equiv.Perm X) : List (Call A X × Matrix A A ℂ) → (A → ℂ) → A → ℂ
  | [], v => v
  | s :: l, v => runP π l (s.2 *ᵥ (s.1.real π *ᵥ v))
def runC : List (Call A X × Matrix A A ℂ) → (A × Rc X → ℂ) → A × Rc X → ℂ
  | [], v => v
  | s :: l, v => runC l (lft s.2 *ᵥ (s.1.cpO *ᵥ v))
theorem Call.find_ad (Q : Call A X) (a D) : Q.ad (Q.find a D) = Q.ad a := by
  unfold find
  cases h : Q.ad a with
  | none => simpa using h
  | some q => cases g : val q.1 q.2 D <;> simp [g, h, Q.fix]
theorem Call.find_reads (Q : Call A X) : Q.Reads fun a D => some (Q.find a D) := by
  refine ⟨fun a D e => by simp [find, e], fun a D q y e k => by simp [find, e, k], fun a a₁ a' D e k => ?_,
    fun a a' D e => Option.some.inj e ▸ Q.find_ad a D⟩
  have e := Option.some.inj (e.trans k.symm)
  have k := (Q.find_ad a D).symm.trans ((congrArg Q.ad e).trans (Q.find_ad a₁ D))
  unfold find at e; rw [← k] at e
  cases h : Q.ad a with
  | none => simpa [h] using e
  | some q => cases g : val q.1 q.2 D <;> simp only [h, g, Option.bind_some, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some] at e; exacts [e, Q.inj _ _ _ k e]
theorem Call.cpO_uni (Q : Call A X) : UniM Q.cpO := by
  have s : UniM (Q.sw fun _ _ => True) := gram_uni (bk_gram fun _ => swp_gram (parX_wf _ _))
  open QueryEngine.IdealPermModel.RegisterAdd in
  exact mul (mul s (QueryEngine.pm_uni fun z z' e => by
    obtain ⟨a, b⟩ := Prod.mk.inj e
    exact Prod.ext (Q.find_reads.inj _ _ _ z.2 rfl (congrArg some (by rw [a, b]))) b)) s
variable {l : List (Call A X × Matrix A A ℂ)} (u : ∀ s ∈ l, UniM s.2)
include u
theorem runP_nm (π : Equiv.Perm X) : ∀ v, nm (runP π l v) = nm v := by
  induction l with
  | nil => exact fun _ => rfl
  | cons s l ih => exact fun v => (ih (fun _ h => u _ (.tail _ h)) _).trans (((uni_gram (u s (.head _))).nm fun _ _ => trivial).trans
      ((uni_gram (s.1.real_uni π)).nm fun _ _ => trivial))
theorem runC_nm : ∀ v, nm (runC l v) = nm v := by
  induction l with
  | nil => exact fun _ => rfl
  | cons s l ih => exact fun v => (ih (fun _ h => u _ (.tail _ h)) _).trans (((lft_gram (u s (.head _))).nm fun _ _ => trivial).trans
      ((uni_gram s.1.cpO_uni).nm fun _ _ => trivial))
theorem run_rel {q : ℕ} {δ : ℝ} (δ0 : 0 ≤ δ) (h : 2 * q + 1 < Fintype.card X) (c : ∀ t ≤ q, Core X t δ) : ∀ t ε f ψ, t + l.length ≤ q →
    Rel t ε f ψ → (∀ π, nm (f π) ≤ 1) → Rel (t + l.length) (ε + l.length * (2 * δ)) (fun π => runP π l (f π)) (runC l ψ) := by
  induction l with
  | nil => exact fun t ε f ψ _ r _ => r.mono le_rfl (by simp)
  | cons s l ih =>
    intro t ε f ψ k r n
    rw [List.length_cons] at *
    have := (r.call' (ok := fun _ _ => True) (Av.one n) (by omega) (c _ (by omega)) δ0 s.1 s.1.find_reads le_rfl (by norm_num)
      fun _ _ _ _ => by simp).unit (u s (.head _))
    rw [show look (fun a D => some (s.1.find a D)) = pm _ from (pm_pk _).symm] at this
    exact (ih (fun _ h => u _ (.tail _ h)) _ _ _ _ (by omega) this fun π => ((uni_gram (u s (.head _))).con _ fun _ _ => trivial).trans
      (((uni_gram (s.1.real_uni π)).con _ fun _ _ => trivial).trans (n π))).mono (by omega) (le_of_eq (by simp; ring))
omit u in
/-- Any two states have purifications at distance at most the sum of their lengths. -/
theorem close_av {Ω Ω' B B' : Type} [Fintype Ω] [Fintype Ω'] [Fintype B] [Fintype B'] [Nonempty Ω] [Nonempty Ω'] {α β : ℝ}
    {φ : Ω → A × B → ℂ} {φ' : Ω' → A × B' → ℂ} (n : Av α φ) (n' : Av β φ') : Close (dens φ) (dens φ') (α + β) := by
  have i : ∀ (m : ℕ) (x y : ℂ), ((√m)⁻¹ : ℝ) * x * star (((√m)⁻¹ : ℝ) * y) = x * star y / m := fun m x y => by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, ← sq,
      QuantumRewinding.inv_sqrt_sq' (Nat.cast_nonneg _), div_eq_inv_mul]; simp
  have k : ∀ {Ω B : Type} [Fintype Ω] [Fintype B] [Nonempty Ω] {φ : Ω → A × B → ℂ} {α : ℝ}, Av α φ →
      ∑ a, ∑ ω, ∑ b, ‖(((√(Fintype.card Ω))⁻¹ : ℝ) : ℂ) * φ ω (a, b)‖ ^ 2 ≤ α ^ 2 := fun {Ω B _ _ _ φ α} n => by
    rw [sum_comm]
    simp only [norm_mul, mul_pow, ← mul_sum, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, QuantumRewinding.inv_sqrt_sq' (Nat.cast_nonneg _)]
    rw [inv_mul_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), mul_comm]
    simpa only [nm_sq, Fintype.sum_prod_type] using n.2
  refine ⟨(Ω × B) ⊕ (Ω' × B'), inferInstance, fun z => z.2.elim (fun p => ((√(Fintype.card Ω))⁻¹ : ℝ) * φ p.1 (z.1, p.2)) 0,
    fun z => z.2.elim 0 fun p => ((√(Fintype.card Ω'))⁻¹ : ℝ) * φ' p.1 (z.1, p.2), fun a a' => ?_, fun a a' => ?_,
    (nm_tri _ 0 _).trans ?_⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, i, Fintype.sum_prod_type, dens, of_apply, sum_div]; simp
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, i, Fintype.sum_prod_type, dens, of_apply, sum_div]; simp
  rw [nm_rev 0, sub_zero, sub_zero]
  refine add_le_add (nm_le n.1 (le_trans (le_of_eq ?_) (k n))) (nm_le n'.1 (le_trans (le_of_eq ?_) (k n'))) <;>
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type]
omit u in
theorem close_far {Ω Ω' B B' : Type} [Fintype Ω] [Fintype Ω'] [Fintype B] [Fintype B'] [Nonempty Ω] [Nonempty Ω']
    {φ : Ω → A × B → ℂ} {φ' : Ω' → A × B' → ℂ} (n : ∀ ω, nm (φ ω) ≤ 1) (n' : ∀ ω, nm (φ' ω) ≤ 1) : Close (dens φ) (dens φ') 2 :=
  one_add_one_eq_two (R := ℝ) ▸ close_av (Av.one n) (Av.one n')
/-- Theorem 4. -/
theorem records_sharp (N : 64 ≤ Fintype.card X) {i : A → ℂ} (hi : nm i = 1) :
    Close (dens fun π (z : A × Unit) => runP π l i z.1) (dens fun _ : Unit => runC l fun z => if z.2 = ∅ then i z.1 else 0)
      (4 * l.length / √(Fintype.card X)) := by
  have n : (64 : ℝ) ≤ Fintype.card X := by exact_mod_cast N
  have s8 : 8 ≤ √(Fintype.card X : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have s2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ Fintype.card X by linarith)
  by_cases c : √(Fintype.card X : ℝ) ≤ 2 * l.length
  · obtain ⟨P, _, Ψ, Ψ', a, b, d⟩ := close_far (φ := fun π (z : A × Unit) => runP π l i z.1)
      (φ' := fun _ : Unit => runC l fun z => if z.2 = ∅ then i z.1 else 0)
      (fun π => nm_le one_pos.le (by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_unique]; rw [← nm_sq, runP_nm u, hi])) fun _ => by
        rw [runC_nm u]; exact nm_le one_pos.le (by simp [Fintype.sum_prod_type, apply_ite (‖·‖ : ℂ → ℝ), ← nm_sq, hi])
    exact ⟨P, _, Ψ, Ψ', a, b, d.trans ((le_div_iff₀ (by linarith)).2 (by linarith))⟩
  have q0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have q1 : (16 * l.length : ℝ) ≤ Fintype.card X := by nlinarith
  have q2 : 16 * l.length ≤ Fintype.card X := by exact_mod_cast q1
  have r := run_rel u (q := l.length) (δ := 1.11 / √(Fintype.card X) + 0.6 / √(Fintype.card X)) (by positivity) (by omega)
    (fun t ht => by
      have : (t : ℝ) ≤ l.length := by exact_mod_cast ht
      have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      refine core_sharp (by omega) (by positivity) ?_ (by positivity) ?_
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [div_pow, Real.sq_sqrt (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith [mul_le_mul (show (15 / 16 * Fintype.card X : ℝ) ≤ Fintype.card X - t by linarith)
          (show (7 / 8 * Fintype.card X : ℝ) ≤ Fintype.card X - 2 * t by linarith) (by linarith) (by linarith)])
    0 0 _ _ (by omega) (rel_init i) fun _ => hi.le
  obtain ⟨g, a, b⟩ := r.pure (Av.one fun π => by rw [runP_nm u, hi]) (by omega)
  refine ⟨Rc X, inferInstance, g, _, fun x y => (a x y).trans (by simp [dens]), fun x y => by simp [dens], b.trans ?_⟩
  have : (l.length : ℝ) / (Fintype.card X - 2 * l.length) ≤ l.length / √(Fintype.card X) :=
    div_le_div_of_nonneg_left q0 (by linarith) (by nlinarith)
  have p : 0 ≤ (l.length : ℝ) / √(Fintype.card X) := by positivity
  simp only [zero_add, div_eq_mul_inv] at *
  linarith

end SpongeIndiff
