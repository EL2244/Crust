import HashSignerSecurity.RomLens
/-! Quantum adversaries with a classical history: programs, runs, basic laws. -/
open Finset BigOperators Classical
namespace HashSigs.QuantumForgery
/-- Registers: a query register X whose basis states name points, and the rest Z. A query acts on
the rest by a permutation that depends on the point and its value (xor into a register is one case). -/
structure Reg (Q A : Type) where
  X : Type
  Z : Type
  [fX : Fintype X]
  [fZ : Fintype Z]
  pt : X → Q
  act : X → A → Equiv.Perm Z
attribute [instance] Reg.fX Reg.fZ
variable {Q A O : Type}
abbrev Reg.St (R : Reg Q A) := EuclideanSpace ℂ (R.X × R.Z)
/-- A program: output; a measurement with operators K (a unitary is the case n = 1); a quantum
query; a classical query, which enters the history. -/
inductive Prog (R : Reg Q A) (O : Type) where
  | done (o : O)
  | meas (n : ℕ) (K : Fin n → R.St →ₗ[ℂ] R.St) (hK : ∀ ψ, ∑ i, ‖K i ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2) (next : Fin n → Prog R O)
  | qry (next : Prog R O)
  | ask (q : Q) (next : A → Prog R O)
variable {R : Reg Q A}
/-- The query operator for the function F. -/
noncomputable def orc (F : Q → A) (ψ : R.St) : R.St :=
  WithLp.toLp 2 fun i => ψ (i.1, R.act i.1 (F (R.pt i.1)) i.2)
/-- Mean of f at the measured query register. -/
noncomputable def mass (f : Q → ℝ) (ψ : R.St) : ℝ := ∑ i, f (R.pt i.1) * ‖ψ i‖ ^ 2
abbrev Hs (Q A : Type) := List (Q × A)
/-- Mean total charge of a run: fd at the end, fq at each quantum query if it were measured,
fc at each classical query. -/
noncomputable def tot (ans : Hs Q A → Q → A) (fd : O → Hs Q A → ℝ) (fq fc : Hs Q A → Q → ℝ) :
    Prog R O → Hs Q A → R.St → ℝ
  | .done o, θ, ψ => fd o θ * ‖ψ‖ ^ 2
  | .meas _ K _ nx, θ, ψ => ∑ i, tot ans fd fq fc (nx i) θ (K i ψ)
  | .qry p, θ, ψ => mass (fq θ) ψ + tot ans fd fq fc p θ (orc (ans θ) ψ)
  | .ask q nx, θ, ψ => fc θ q * ‖ψ‖ ^ 2 + tot ans fd fq fc (nx (ans θ q)) ((q, ans θ q) :: θ) ψ
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0
/-- Chance that the run ends in the event E of output and history. -/
noncomputable def prob (ans : Hs Q A → Q → A) (E : O → Hs Q A → Prop) (p : Prog R O) (θ : Hs Q A)
    (ψ : R.St) : ℝ := tot ans (fun o θ => ind (E o θ)) 0 0 p θ ψ
/-- At most q quantum queries on every path. -/
def nq : Prog R O → ℕ → Prop
  | .done _, _ => True
  | .meas _ _ _ nx, q => ∀ i, nq (nx i) q
  | .qry p, q => ∃ q', q = q' + 1 ∧ nq p q'
  | .ask _ nx, q => ∀ a, nq (nx a) q
/-- At most c charged classical queries on every path. -/
def nc (ev : Q → Prop) : Prog R O → ℕ → Prop
  | .done _, _ => True
  | .meas _ _ _ nx, c => ∀ i, nc ev (nx i) c
  | .qry p, c => nc ev p c
  | .ask q nx, c => ∃ c', c = c' + (if ev q then 1 else 0) ∧ ∀ a, nc ev (nx a) c'

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {P P' : Prop} (h : P → P') : ind P ≤ ind P' := by
  by_cases p : P
  · simp [ind, p, h p]
  · simpa [ind, p] using ind_nonneg P'
theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

theorem mass_orc (f : Q → ℝ) (F : Q → A) (ψ : R.St) : mass f (orc F ψ) = mass f ψ := by
  simp only [mass, orc, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  exact Equiv.sum_comp (R.act x (F (R.pt x))) (fun z => f (R.pt x) * ‖ψ (x, z)‖ ^ 2)
theorem mass_const (r : ℝ) (ψ : R.St) : mass (fun _ => r) ψ = r * ‖ψ‖ ^ 2 := by
  rw [mass, EuclideanSpace.norm_sq_eq, mul_sum]
theorem mass_mono {f g : Q → ℝ} (h : ∀ x, f (R.pt x) ≤ g (R.pt x)) (ψ : R.St) : mass f ψ ≤ mass g ψ :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h _) (by positivity)
theorem norm_orc (F : Q → A) (ψ : R.St) : ‖orc F ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have := mass_orc (fun _ => 1) F ψ
  simpa only [mass_const, one_mul] using this
theorem orc_add (F : Q → A) (ψ δ : R.St) : orc F (ψ + δ) = orc F ψ + orc F δ := by
  ext i; simp [orc]
theorem orc_congr {F G : Q → A} (h : ∀ x, F (R.pt x) = G (R.pt x)) (ψ : R.St) : orc F ψ = orc G ψ := by
  simp only [orc, h]
theorem orc_diff {F G : Q → A} (S : Q → Prop) (h : ∀ q, ¬ S q → F q = G q) (ψ : R.St) :
    ‖orc F ψ - orc G ψ‖ ^ 2 ≤ 4 * mass (fun q => ind (S q)) ψ := by
  have e : 4 * mass (fun q => ind (S q)) ψ =
      2 * mass (fun q => ind (S q)) (orc F ψ) + 2 * mass (fun q => ind (S q)) (orc G ψ) := by
    rw [mass_orc, mass_orc]; ring
  rw [e, EuclideanSpace.norm_sq_eq, mass, mass, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases s : S (R.pt i.1)
  · rw [ind_pos s, PiLp.sub_apply]
    have := norm_sub_le (orc F ψ i) (orc G ψ i)
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith [sq_nonneg (‖orc F ψ i‖ - ‖orc G ψ i‖)]
  · simp [ind_neg s, orc, h _ s]

variable {ans ans' : Hs Q A → Q → A} {fd fd' : O → Hs Q A → ℝ} {fq fc fq' fc' : Hs Q A → Q → ℝ}
theorem tot_mono (hd : ∀ o θ, fd o θ ≤ fd' o θ) (hq : ∀ θ q, fq θ q ≤ fq' θ q)
    (hc : ∀ θ q, fc θ q ≤ fc' θ q) (p : Prog R O) (θ ψ) :
    tot ans fd fq fc p θ ψ ≤ tot ans fd' fq' fc' p θ ψ := by
  induction p generalizing θ ψ with
  | done o => exact mul_le_mul_of_nonneg_right (hd _ _) (by positivity)
  | meas n K hK nx ih => exact sum_le_sum fun i _ => ih _ _ _
  | qry p ih => exact add_le_add (mass_mono (fun _ => hq _ _) _) (ih _ _)
  | ask q nx ih => exact add_le_add (mul_le_mul_of_nonneg_right (hc _ _) (by positivity)) (ih _ _ _)

theorem tot_sum {ι : Type} (s : Finset ι) (w : ℝ) (fd : ι → O → Hs Q A → ℝ) (fq fc : ι → Hs Q A → Q → ℝ)
    (p : Prog R O) (θ ψ) :
    tot ans (fun o θ => (∑ i ∈ s, fd i o θ) * w) (fun θ q => (∑ i ∈ s, fq i θ q) * w)
      (fun θ q => (∑ i ∈ s, fc i θ q) * w) p θ ψ = (∑ i ∈ s, tot ans (fd i) (fq i) (fc i) p θ ψ) * w := by
  induction p generalizing θ ψ with
  | done o => simp only [tot, ← sum_mul]; ring
  | meas n K hK nx ih => simp only [tot, ih, ← sum_mul]; rw [sum_comm]
  | qry p ih =>
    simp only [tot, ih, sum_add_distrib, add_mul, mass]
    rw [sum_comm, sum_mul (s := univ)]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]; ring
  | ask q nx ih => simp only [tot, ih, sum_add_distrib, ← sum_mul]; ring

theorem tot_add (p : Prog R O) (θ ψ) :
    tot ans (fun o θ => fd o θ + fd' o θ) (fun θ q => fq θ q + fq' θ q) (fun θ q => fc θ q + fc' θ q) p θ ψ
      = tot ans fd fq fc p θ ψ + tot ans fd' fq' fc' p θ ψ := by
  simpa using tot_sum (ans := ans) (univ : Finset Bool) 1 (fun b => if b then fd else fd')
    (fun b => if b then fq else fq') (fun b => if b then fc else fc') p θ ψ

/-- Charges that vanish outside an antitone set of histories. -/
theorem tot_zero (h : Hs Q A → Prop) (ha : ∀ e θ, h (e :: θ) → h θ) (hd : ∀ o θ, ¬ h θ → fd o θ = 0)
    (hq : ∀ θ q, ¬ h θ → fq θ q = 0) (hc : ∀ θ q, ¬ h θ → fc θ q = 0) (p : Prog R O) (θ ψ) (hθ : ¬ h θ) :
    tot ans fd fq fc p θ ψ = 0 := by
  induction p generalizing θ ψ with
  | done o => simp [tot, hd _ _ hθ]
  | meas n K hK nx ih => simp [tot, ih _ _ _ hθ]
  | qry p ih => simp [tot, ih _ _ hθ, mass, hq _ _ hθ]
  | ask q nx ih => simp [tot, hc _ _ hθ, ih _ _ _ fun h' => hθ (ha _ _ h')]

theorem tot_nonneg (hd : ∀ o θ, 0 ≤ fd o θ) (hq : ∀ θ q, 0 ≤ fq θ q) (hc : ∀ θ q, 0 ≤ fc θ q)
    (p : Prog R O) (θ ψ) : 0 ≤ tot ans fd fq fc p θ ψ :=
  (tot_zero (ans := ans) (fd := 0) (fq := 0) (fc := 0) (fun _ => False) (by simp) (by simp) (by simp)
    (by simp) p θ ψ id).ge.trans (tot_mono hd hq hc p θ ψ)

theorem tot_congr (h : Hs Q A → Prop) (ha : ∀ e θ, h (e :: θ) → h θ) (hd : ∀ o θ, ¬ h θ → fd o θ = 0)
    (hq : ∀ θ q, ¬ h θ → fq θ q = 0) (hc : ∀ θ q, ¬ h θ → fc θ q = 0)
    (e1 : ∀ θ x, h θ → ans' θ (R.pt x) = ans θ (R.pt x))
    (e2 : ∀ θ q a, h ((q, a) :: θ) → ans' θ q = ans θ q) (p : Prog R O) (θ ψ) :
    tot ans' fd fq fc p θ ψ = tot ans fd fq fc p θ ψ := by
  induction p generalizing θ ψ with
  | done o => rfl
  | meas n K hK nx ih => simp only [tot, ih]
  | qry p ih =>
    by_cases hθ : h θ
    · simp only [tot, ih, orc_congr (fun x => e1 θ x hθ)]
    · rw [tot_zero h ha hd hq hc _ _ _ hθ, tot_zero h ha hd hq hc _ _ _ hθ]
  | ask q nx ih =>
    by_cases e : ans' θ q = ans θ q
    · simp only [tot, ih, e]
    · simp only [tot]
      rw [tot_zero h ha hd hq hc _ _ _ fun h' => e (e2 _ _ _ h'),
        tot_zero h ha hd hq hc _ _ _ fun h' => e (e2 _ _ _ h')]

/-- Budget: a at the end, l a quantum query, m a charged classical query. -/
theorem tot_le (ev : Q → Prop) {a l m : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hm : 0 ≤ m) (hd : ∀ o θ, fd o θ ≤ a)
    (hq : ∀ θ q, fq θ q ≤ l) (hc : ∀ θ q, fc θ q ≤ if ev q then m else 0) (p : Prog R O) (q c : ℕ)
    (h1 : l = 0 ∨ nq p q) (h2 : m = 0 ∨ nc ev p c) (θ ψ) :
    tot ans fd fq fc p θ ψ ≤ (a + q * l + c * m) * ‖ψ‖ ^ 2 := by
  induction p generalizing θ ψ q c with
  | done o =>
    refine mul_le_mul_of_nonneg_right ((hd _ _).trans ?_) (by positivity)
    have : 0 ≤ q * l + c * m := by positivity
    linarith
  | meas n K hK nx ih =>
    refine (sum_le_sum fun i _ => ih i q c (h1.imp id (· i)) (h2.imp id (· i)) _ _).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hK ψ) (by positivity)
  | qry p ih =>
    have hm' := (mass_mono (g := fun _ => l) (fun x => hq θ (R.pt x)) ψ).trans_eq (mass_const _ _)
    rcases h1 with rfl | ⟨q', rfl, h1⟩
    · have := ih q c (Or.inl rfl) h2 θ (orc (ans θ) ψ)
      rw [norm_orc] at this; rw [tot]; linarith
    · have := ih q' c (Or.inr h1) h2 θ (orc (ans θ) ψ)
      rw [norm_orc] at this; rw [tot]; push_cast; linarith
  | ask y nx ih =>
    have hm' := mul_le_mul_of_nonneg_right (hc θ y) (sq_nonneg ‖ψ‖)
    rcases h2 with rfl | ⟨c', rfl, h2⟩
    · have := ih (ans θ y) q c (h1.imp id (· _)) (Or.inl rfl) ((y, ans θ y) :: θ) ψ
      rw [tot]; simp only [ite_self] at hm'; linarith
    · have := ih (ans θ y) q c' (h1.imp id (· _)) (Or.inr (h2 _)) ((y, ans θ y) :: θ) ψ
      rw [tot]; push_cast; split_ifs at * <;> linarith

theorem prob_nonneg (E : O → Hs Q A → Prop) (p : Prog R O) (θ ψ) : 0 ≤ prob ans E p θ ψ :=
  tot_nonneg (fun _ _ => ind_nonneg _) (by simp) (by simp) _ _ _
theorem prob_le (E : O → Hs Q A → Prop) (p : Prog R O) (θ ψ) : prob ans E p θ ψ ≤ ‖ψ‖ ^ 2 := by
  simpa [prob] using tot_le (ans := ans) (fd := fun o θ => ind (E o θ)) (fq := 0) (fc := 0) (fun _ => False)
    zero_le_one le_rfl le_rfl (fun _ _ => ind_le_one _) (by simp) (by simp) p 0 0 (Or.inl rfl) (Or.inl rfl) θ ψ
theorem prob_mono {E E' : O → Hs Q A → Prop} (h : ∀ o θ, E o θ → E' o θ) (p : Prog R O) (θ ψ) :
    prob ans E p θ ψ ≤ prob ans E' p θ ψ :=
  tot_mono (fun _ _ => ind_mono (h _ _)) (by simp) (by simp) _ _ _
theorem prob_false {E : O → Hs Q A → Prop} (h : ∀ o θ, ¬ E o θ) (p : Prog R O) (θ ψ) :
    prob ans E p θ ψ = 0 :=
  tot_zero (fun _ => False) (by simp) (fun _ _ _ => ind_neg (h _ _)) (by simp) (by simp) p θ ψ id
end HashSigs.QuantumForgery
