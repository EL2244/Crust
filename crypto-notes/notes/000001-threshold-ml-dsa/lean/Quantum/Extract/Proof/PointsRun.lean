import Quantum.Extract.Statement.Points
import Quantum.Extract.Proof.InductionBinding
import Quantum.Extract.Proof.CellsEnter
import Quantum.Extract.Proof.Exact
/-! # One induction for all events on the lists

Each claim names a set of databases for each list of extractions. An extraction adds no weight to the set, a query adds
little, and the event lies inside the set. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Induct
open Classical Common Matrix Function Textbook Reset
open scoped ENNReal
variable {C T Q Y α σ : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]

/-- a k is the gain of a layer of k slots, Φ sums such gains, and b is the gain of a classical query. a' for a slot and b' are
added once an extraction is listed. -/
structure Route (S : Regs) (R : Q → Type) (mark : C → Y → T) (B : List (T × Option C) → DB C Y → Prop)
    (V : List (T × Option C) → List (C × Y) → Prop) (n l : ℕ) (a : ℕ → ℝ) (Φ : ℕ → ℕ → ℝ) (b a' b' : ℝ) : Prop where
  signs : (∀ q d, 0 ≤ Φ q d) ∧ 0 ≤ b ∧ 0 ≤ a' ∧ 0 ≤ b'
  sums : ∀ q d k, a k + Φ q d ≤ Φ (q + k) (d + 1)
  start : ¬ B [] fun _ => none
  leaf : ∀ E H D, V E H → (∀ v ∈ H, D v.1 = some v.2) → B E D
  found : ∀ τ E D, B ((τ, first mark τ D) :: E) D → B E D
  slot : ∀ E L l₀ (f : S.X → Code C T Y R S.V) (φ : (regs S C Y).Basis → ℂ) m, E.length ≤ l → Within m φ → m + l₀.card ≤ n →
    √(mass (pj (B E) (query L l₀ f *ᵥ φ))) ≤ √(mass (pj (B E) φ)) + (a l₀.card + l₀.card * if E = [] then 0 else a') * √(mass φ)
  look : ∀ E L c (φ : (regs S C Y).Basis → ℂ) m, E.length ≤ l → Within m φ → m + 1 ≤ n →
    √(∑ v, mass (pj (B E) (look L c v *ᵥ φ))) ≤ √(mass (pj (B E) φ)) + (b + if E = [] then 0 else b') * √(mass φ)
/-- The counts after the first extraction, before it and after it. -/
def Phase (E : List (T × Option C)) (t : Player S C T Y R α) (q h : ℕ) : Prop :=
  (E = [] ∧ After (· matches .extract _) (· matches .hash _) t q h) ∨ ∃ d, t.Caps (· matches .hash _) (fun _ => True) q d h
variable {mark : C → Y → T} {B V n l a Φ b a' b'}
theorem route_run (w : Route S R mark B V n l a Φ b a' b') {ok} (host : (x : Q) → σ → PMF (R x × σ)) (val) (t : Player S C T Y R α) :
    ∀ {q d h q' d' l' m q₁ h₁ : ℕ} L E H (φ : (regs S C Y).Basis → ℂ) s, t.Caps (· matches .hash _) ok q d h →
    t.Caps (· matches .extract _) ok q' d' l' → Phase E t q₁ h₁ → Within m φ → m + q + h ≤ n → E.length + l' ≤ l → Holds L H φ →
    (compress mark (logged t E H) L).form host val (ind fun r => V r.1.2.1 r.1.2.2) φ s ≤
      .ofReal ((√(mass (pj (B E) φ)) + (Φ q d + h * b + q₁ * a' + h₁ * b') * √(mass φ)) ^ 2) := by
  obtain ⟨ha, hb, ha', hb'⟩ := w.signs
  have join {ι : Type} [Fintype ι] (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {r X Y' Z : ℝ} (hr : 0 ≤ r)
      (a : √(∑ i, x i) ≤ X) (b : ∑ i, y i = Y') (c : X + r * √Y' ≤ Z) :
      ∑ i, ENNReal.ofReal ((√(x i) + r * √(y i)) ^ 2) ≤ .ofReal (Z ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal ((sum_sq_le x y hx hy hr a b).trans (pow_le_pow_left₀
      (add_nonneg ((Real.sqrt_nonneg _).trans a) (by positivity)) c 2))
  induction t with
  | ret x =>
    intro q d h q' d' l' m q₁ h₁ L E H φ s _ _ _ _ _ _ holds
    have := ha q d
    simp only [logged, compress, Tree.form, ind]
    split_ifs with miss
    · have : pj (B E) φ = φ := funext fun z => by
        rw [pj_apply]
        by_cases hz : φ z = 0
        · rw [hz, ite_self]
        · exact if_pos (w.leaf E H _ miss fun v hv => (holds v hv).2 z hz)
      rw [this, one_mul]
      refine ENNReal.ofReal_le_ofReal ((Real.sq_sqrt (mass_nonneg φ)).symm.le.trans ?_)
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
    · simp
  | draw p k ih =>
    intro q d h q' d' l' m q₁ h₁ L E H φ s c1 c2 ph u e1 e2 holds
    simp only [logged, compress, Tree.form]
    exact (wsum_le fun x hx => ih x L E H φ s (c1 x hx) (c2 x hx)
      (ph.imp (fun y => ⟨y.1, y.2 x hx⟩) fun ⟨d, y⟩ => ⟨d, y x hx⟩) u e1 e2 holds).trans (psum_const p _).le
  | ask x k ih =>
    intro q d h q' d' l' m q₁ h₁ L E H φ s c1 c2 ph u e1 e2 holds
    cases x with
    | other x =>
      simp only [logged, compress, Tree.form]
      exact (wsum_le fun r _ => ih r.1 L E H φ r.2 (c1.2 r.1) (c2.2 r.1)
        (ph.imp (fun y => ⟨y.1, y.2 r.1⟩) fun ⟨d, y⟩ => ⟨d, y.2 r.1⟩) u e1 e2 holds).trans (psum_const (host x s) _).le
    | hash c =>
      obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from c1.1)
      obtain ⟨h₂, p2, le⟩ : ∃ h₂ : ℕ, (∀ y, Phase E (k y) q₁ h₂) ∧ h₂ * b' + (if E = [] then 0 else b') ≤ h₁ * b' := by
        rcases ph with ⟨e, y⟩ | ⟨d, y⟩
        · exact ⟨h₁, fun v => .inl ⟨e, y v⟩, by simp [e]⟩
        · obtain ⟨h₂, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h₁ from y.1)
          exact ⟨h₂, fun v => .inr ⟨d, y.2 v⟩, by push_cast; split_ifs <;> linarith⟩
      simp only [logged, compress, form_measuring]
      refine (Finset.sum_le_sum fun v _ => ih _ _ E _ _ s (c1.2 _) (c2.2 _) (p2 _) (u.look L c v) (by simp; omega) e2
        (holds.look c v)).trans ?_
      refine join _ _ (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (by have := ha q d; positivity)
        (w.look E L c φ m (by omega) u (by omega)) (sum_mass_look L c φ) ?_
      have := mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg (mass φ))
      simp only [Bool.toNat_true, Nat.add_sub_cancel]; push_cast; linarith
    | extract τ =>
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l' from c2.1)
      simp only [logged, compress, form_measuring]
      refine (Finset.sum_le_sum fun v _ => ih _ _ _ H _ s (c1.2 _) (c2.2 _)
        (.inr (ph.elim (fun y => y.2 v) fun ⟨d, y⟩ => ⟨d, y.2 v⟩)) (u.part _) e1 (by simp; omega) (holds.pj _)).trans ?_
      refine join _ _ (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (by have := ha q d; positivity) (Real.sqrt_le_sqrt ?_)
        (sum_mass_pj (first mark τ) φ) le_rfl
      rw [← sum_mass_pj (first mark τ) (pj (B E) φ)]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
      change ‖pj _ (pj _ φ) z‖ ^ 2 ≤ _
      simp only [pj_apply]
      by_cases e : first mark τ (db z) = v
      · subst e
        by_cases bad : B ((τ, first mark τ (db z)) :: E) (db z)
        · simp [bad, w.found _ _ _ bad]
        · simp [bad]
      · simp [e]
  | act m' op k ih =>
    intro q d h q' d' l' m q₁ h₁ L E H φ s c1 c2 ph u e1 e2 holds
    simp only [logged, compress, Tree.form]
    refine (Finset.sum_le_sum fun i _ => ih i L E H _ s (c1.2 i) (c2.2 i) (ph.imp (fun y => ⟨y.1, y.2 i⟩) fun ⟨d, y⟩ => ⟨d, y.2 i⟩)
      (((sparse C T Q Y R S φ m L).2 u).2.2.2.1 _) e1 e2 (holds.onOwn _)).trans ?_
    refine join _ _ (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) (by have := ha q d; positivity) (le_of_eq ?_) (sum_mass_onOwn c1.1 φ) le_rfl
    simp only [pj_onOwn, sum_mass_onOwn c1.1]
  | layer l₀ f k ih =>
    intro q d h q' d' l' m q₁ h₁ L E H φ s c1 c2 ph u e1 e2 holds
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1.2.1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' c1.2.2.1
    obtain ⟨q₂, p2, le⟩ : ∃ q₂ : ℕ, Phase E k q₂ h₁ ∧ q₂ * a' + l₀.card * (if E = [] then 0 else a') ≤ q₁ * a' := by
      rcases ph with ⟨e, y⟩ | ⟨d, y⟩
      · exact ⟨q₁, .inl ⟨e, y⟩, by simp [e]⟩
      · obtain ⟨q₂, rfl⟩ := Nat.exists_eq_add_of_le' y.2.1
        refine ⟨q₂, .inr ⟨d - 1, by simpa using y.2.2.2⟩, ?_⟩
        have : (0 : ℝ) ≤ l₀.card * a' := by positivity
        push_cast; split_ifs <;> linarith
    rw [logged, form_layer]
    have w1 := u.query L l₀ f
    refine (ih L E H _ s c1.2.2.2 c2.2.2.2 p2 (((sparse C T Q Y R S _ _ L).2 w1).2.2.2.2 _ _) (by simp; omega) e2
      ((holds.query l₀ f).shift _ _)).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by have := ha (q + l₀.card - l₀.card) (d + 1 - 1); positivity) ?_ 2))
    have := mul_le_mul_of_nonneg_right (w.sums q d l₀.card) (Real.sqrt_nonneg (mass φ))
    have e := w.slot E L l₀ f φ m (by omega) u (by omega)
    rw [pj_shift, mass_shift, mass_shift, mass_query]
    have := mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg (mass φ))
    simp only [Nat.add_sub_cancel]; linarith
theorem route_le {t : Player S C T Y R α} {ψ o} {j q d h l q₁ h₁ : ℕ} (w : Route S R mark B V (q + h) l a Φ b a' b')
    {host : (x : Q) → σ → PMF (R x × σ)} (s) (one : mass ψ = 1) (fits : Fits o j q d h l t)
    (aft : After (· matches .extract _) (· matches .hash _) t q₁ h₁) (still : Still o host) :
    chance host s (fun r => V r.1.2.1 r.1.2.2) (simulated mark (logged t [] []) ψ) ≤ (Φ q d + h * b + q₁ * a' + h₁ * b') ^ 2 := by
  rw [simulated_form stays mark still (caps_logged fits.1 [] []) one]
  have := route_run w host (value host) t ∅ [] [] (empty ψ) s fits.1 fits.2 (.inl ⟨rfl, aft⟩)
    ((sparse C T Q Y R S 0 0 ∅).1 ψ) (by omega) (by simp) fun _ hv => nomatch hv
  have zero : pj (B []) (empty ψ : (regs S C Y).Basis → ℂ) = 0 := funext fun z => by
    rw [pj_apply, empty]
    split_ifs with a b
    · rw [b] at a; exact (w.start a).elim
    all_goals rfl
  rw [zero, mass_eq_zero.2 rfl, mass_empty, one] at this
  simpa using ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) this
end Quantum.Extract.Induct
