import HashSignerSecurity.HiddenSetLemma
/-! The frame of the proof of the forgery bound: world 0, a hop, a change of law, a hop. Maps of programs. -/
open Finset BigOperators Classical
namespace HashSigs.QuantumForgery
variable {Q A O : Type} {R : Reg Q A} {Ω : Type} [Fintype Ω]
/-- Hits on S are charged at most ε for each evaluation or query. -/
def Small (ev : Q → Prop) (ans : Ω → Hs Q A → Q → A) (S : Ω → Hs Q A → Q → Prop) (ε : Ω → ℝ)
    (p : Prog R O) (ψ : R.St) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 𝔼 ω, chg a b (ans ω) (fun θ q => ind (S ω θ q)) p ψ ≤
    𝔼 ω, chg a b (ans ω) (fun _ q => if ev q then ε ω else 0) p ψ

theorem ind_or (P P' : Prop) : ind (P ∨ P') ≤ ind P + ind P' := by
  by_cases h : P <;> by_cases h' : P' <;> simp [ind, h, h']

theorem chg_or {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ans : Ω → Hs Q A → Q → A) (S S' : Ω → Hs Q A → Q → Prop)
    (w w' : Ω → Q → ℝ) (p : Prog R O) (ψ : R.St)
    (h : 𝔼 ω, chg a b (ans ω) (fun θ q => ind (S ω θ q)) p ψ ≤ 𝔼 ω, chg a b (ans ω) (fun _ q => w ω q) p ψ)
    (h' : 𝔼 ω, chg a b (ans ω) (fun θ q => ind (S' ω θ q)) p ψ ≤ 𝔼 ω, chg a b (ans ω) (fun _ q => w' ω q) p ψ) :
    𝔼 ω, chg a b (ans ω) (fun θ q => ind (S ω θ q ∨ S' ω θ q)) p ψ ≤
      𝔼 ω, chg a b (ans ω) (fun _ q => w ω q + w' ω q) p ψ := by
  simp only [chg_add, expect_add_distrib]
  refine le_trans ?_ (add_le_add h h')
  rw [← expect_add_distrib]
  refine expect_le_expect fun ω _ => ?_
  rw [← chg_add]
  exact chg_mono ha hb _ _ fun _ _ => ind_or _ _

theorem hop_small (ev : Q → Prop) (a0 a1 : Ω → Hs Q A → Q → A) (S : Ω → Hs Q A → Q → Prop) (G : Ω → Prop)
    (hS : ∀ ω, G ω → ∀ θ q, ¬ S ω θ q → a0 ω θ q = a1 ω θ q) (E : Ω → O → Hs Q A → Prop)
    (hG : ∀ ω o θ, E ω o θ → G ω) (p : Prog R O) (ψ : R.St) (hψ : ‖ψ‖ = 1) (q c : ℕ) (hq : nq p q)
    (hc : nc ev p c) (ε : Ω → ℝ) (h0 : ∀ ω, 0 ≤ ε ω) (h : Small ev a1 S ε p ψ) :
    √(𝔼 ω, prob (a0 ω) (E ω) p [] ψ) ≤ 2 * q * √(𝔼 ω, ε ω) +
      √((𝔼 ω, prob (a1 ω) (fun o θ => E ω o θ ∧ clean (S ω) θ) p [] ψ) + c * 𝔼 ω, ε ω) := by
  refine hiddenSet a0 a1 S G hS E hG p ψ q c hq _ ?_ ?_
  · refine le_trans (le_of_eq ?_) ((h 1 0 zero_le_one le_rfl).trans ?_)
    · simp only [chg, massQ, one_mul, zero_mul]; rfl
    · rw [mul_expect]
      refine expect_le_expect fun ω _ => ?_
      refine (tot_le ev le_rfl (h0 ω) le_rfl (by simp) (fun θ y => ?_) (by simp) p q 0 (Or.inr hq)
        (Or.inl rfl) _ _).trans (by simp [hψ])
      have := h0 ω
      simp only [one_mul]; split_ifs <;> linarith
  · refine le_trans (le_of_eq ?_) ((h 0 1 le_rfl zero_le_one).trans ?_)
    · simp only [chg, massC, one_mul, zero_mul]; rfl
    · rw [mul_expect]
      refine expect_le_expect fun ω _ => ?_
      exact (tot_le ev le_rfl le_rfl (h0 ω) (by simp) (by simp) (by simp) p 0 c (Or.inl rfl)
        (Or.inr hc) _ _).trans (by simp [hψ])

theorem sqrt_shift {a x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : √a ≤ x + √y) :
    √(a + z) ≤ x + √(y + z) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := (Real.sqrt_le_iff.1 h).2
  have h2 : √y ≤ √(y + z) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sq_sqrt hy, Real.sq_sqrt (add_nonneg hy hz), mul_le_mul_of_nonneg_left h2 hx]

/-- adv: the real chance; a0, a1: worlds 0 and 1; aM: world 1 with lists and marks; a2: world 2. -/
theorem two_hops (ev : Q → Prop) (a0 a1 aM a2 : Ω → Hs Q A → Q → A) (S1 S2 : Ω → Hs Q A → Q → Prop)
    (G G' : Ω → Prop) (E0 EM : Ω → O → Hs Q A → Prop) (p : Prog R O) (ψ : R.St) (hψ : ‖ψ‖ = 1) (q c : ℕ)
    (hq : nq p q) (hc : nc ev p c) (ε1 ε2 : Ω → ℝ) (n1 : ∀ ω, 0 ≤ ε1 ω) (n2 : ∀ ω, 0 ≤ ε2 ω)
    (adv φ : ℝ) (hφ : 0 ≤ φ) (w0 : adv ≤ (𝔼 ω, prob (a0 ω) (E0 ω) p [] ψ) + φ)
    (g0 : ∀ ω o θ, E0 ω o θ → G ω) (h1 : ∀ ω, G ω → ∀ θ q, ¬ S1 ω θ q → a0 ω θ q = a1 ω θ q)
    (s1 : Small ev a1 S1 ε1 p ψ)
    (law : 𝔼 ω, prob (a1 ω) (fun o θ => E0 ω o θ ∧ clean (S1 ω) θ) p [] ψ ≤ 𝔼 ω, prob (aM ω) (EM ω) p [] ψ)
    (gM : ∀ ω o θ, EM ω o θ → G' ω) (h2 : ∀ ω, G' ω → ∀ θ q, ¬ S2 ω θ q → aM ω θ q = a2 ω θ q)
    (s2 : Small ev a2 S2 ε2 p ψ) (fin : ∀ ω o θ, EM ω o θ → ¬ clean (S2 ω) θ) :
    √adv ≤ 2 * q * (√(𝔼 ω, ε1 ω) + √(𝔼 ω, ε2 ω)) + √(c * ((𝔼 ω, ε1 ω) + 𝔼 ω, ε2 ω) + φ) := by
  have a := hop_small ev a0 a1 S1 G h1 E0 g0 p ψ hψ q c hq hc ε1 n1 s1
  have b := hop_small ev aM a2 S2 G' h2 EM gM p ψ hψ q c hq hc ε2 n2 s2
  have z : 𝔼 ω, prob (a2 ω) (fun o θ => EM ω o θ ∧ clean (S2 ω) θ) p [] ψ = 0 :=
    expect_eq_zero fun ω _ => prob_false (fun o θ h => fin _ _ _ h.1 h.2) _ _ _
  rw [z, zero_add] at b
  have e1 : 0 ≤ 𝔼 ω, ε1 ω := expect_nonneg fun ω _ => n1 ω
  have e2 : 0 ≤ 𝔼 ω, ε2 ω := expect_nonneg fun ω _ => n2 ω
  generalize 𝔼 ω, ε1 ω = x at *
  generalize 𝔼 ω, ε2 ω = y at *
  have b' := sqrt_shift (z := c * x) (by positivity) (by positivity) (by positivity)
    ((Real.sqrt_le_sqrt law).trans b)
  have := sqrt_shift (x := 2 * q * (√x + √y)) (y := c * (x + y)) (by positivity) (by positivity) hφ
    (a.trans (by rw [show c * (x + y) = c * y + c * x by ring]; linarith))
  exact (Real.sqrt_le_sqrt w0).trans this

/-- A fixed renaming of the draws. -/
theorem ex_bij (Θ : Ω → Ω) (h : Function.Injective Θ) (f : Ω → ℝ) : 𝔼 ω, f ω = 𝔼 ω, f (Θ ω) :=
  (Fintype.expect_bijective Θ (Finite.injective_iff_bijective.1 h) _ _ (fun _ => rfl)).symm

/-! A program that reads less of each answer, and names queries through a map. -/
section
variable {Q' A' : Type} (R' : Reg Q' A') (g : Q' → Q) (φ : Q' → A → A')
def Reg.map : Reg Q A where
  X := R'.X
  Z := R'.Z
  pt x := g (R'.pt x)
  act x a := R'.act x (φ (R'.pt x) a)
variable {R'}
/-- The output keeps the history of the inner program. -/
def Prog.map : Prog R' O → Hs Q' A' → Prog (R'.map g φ) (O × Hs Q' A')
  | .done o, η => .done (o, η)
  | .meas n K hK nx, η => .meas n K hK fun i => (nx i).map η
  | .qry p, η => .qry (p.map η)
  | .ask q nx, η => .ask (g q) fun a => (nx (φ q a)).map ((q, φ q a) :: η)
theorem nq_map (p : Prog R' O) (η) (q) (h : nq p q) : nq (p.map g φ η) q := by
  induction p generalizing η q with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ (h i)
  | qry p ih => obtain ⟨q', e, h⟩ := h; exact ⟨q', e, ih _ _ h⟩
  | ask y nx ih => exact fun a => ih _ _ _ (h _)
theorem nc_map (ev : Q → Prop) (p : Prog R' O) (η) (c) (h : nc (fun q => ev (g q)) p c) :
    nc ev (p.map g φ η) c := by
  induction p generalizing η c with
  | done o => trivial
  | meas n K hK nx ih => exact fun i => ih i _ _ (h i)
  | qry p ih => exact ih _ _ h
  | ask y nx ih => obtain ⟨q', e, h⟩ := h; exact ⟨q', e, fun a => ih _ _ _ (h _)⟩
theorem prob_map (F : Q → A) (E' : O → Hs Q' A' → Prop) (p : Prog R' O) (η : Hs Q' A') (θ : Hs Q A) (ψ : R'.St)
    (h : θ.map Prod.fst = η.map fun e => g e.1) :
    prob (fun _ q => φ q (F (g q))) E' p η ψ =
      prob (R := R'.map g φ) (fun _ => F)
        (fun o θ => E' o.1 o.2 ∧ θ.map Prod.fst = o.2.map fun e => g e.1) (p.map g φ η) θ ψ := by
  induction p generalizing η θ ψ with
  | done o => simp only [prob, Prog.map, tot, h, and_true]; rfl
  | meas n K hK nx ih => exact sum_congr (s₁ := univ) rfl fun i _ => ih i _ _ (K i ψ) h
  | qry p ih =>
    have := ih η θ (orc (fun q => φ q (F (g q))) ψ) h
    simp only [prob, Prog.map, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at this ⊢
    exact this
  | ask y nx ih =>
    have := ih (φ y (F (g y))) ((y, φ y (F (g y))) :: η) ((g y, F (g y)) :: θ) ψ (by simp [h])
    simp only [prob, Prog.map, tot, Pi.zero_apply, zero_mul, zero_add] at this ⊢
    exact this
end

/-- A classical strategy as a program: the model contains the classical runs. -/
def ofRun (adv : Hs Q A → Q) : ℕ → Hs Q A → Prog R Unit
  | 0, _ => .done ()
  | n + 1, θ => .ask (adv θ) fun a => ofRun adv n ((adv θ, a) :: θ)
theorem prob_ofRun (adv : Hs Q A → Q) (ans : Hs Q A → Q → A) (E : Hs Q A → Prop) (n j : ℕ) (ψ : R.St) :
    prob ans (fun _ => E) (ofRun adv n (run adv ans j)) (run adv ans j) ψ = ind (E (run adv ans (j + n))) * ‖ψ‖ ^ 2 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have := ih (j + 1)
    rw [run, add_assoc, add_comm 1] at this
    simpa only [prob, ofRun, tot, Pi.zero_apply, zero_mul, zero_add] using this
end HashSigs.QuantumForgery
