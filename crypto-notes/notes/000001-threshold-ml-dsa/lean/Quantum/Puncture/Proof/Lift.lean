import Quantum.Puncture.Proof.Apart
import Quantum.Proof.Side
/-! # From fixed tables to drawn oracles and an environment, and the moves of a watched run -/
noncomputable section
namespace Quantum.Puncture
open Classical Common Matrix Reset MeasureTheory
open Textbook (M pr ind ind_le avg_le_one)
open scoped ENNReal
variable {Q G Z α β γ σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {S : Regs} (E : Env G RG)

/-- The environment beside the fixed tables g. -/
def tab (g : (z : Z) → V z) : (y : G ⊕ Z) → E.σ → PMF (Two RG V y × E.σ)
  | .inl y, e => E.answer y e
  | .inr z, e => .pure (g z, e)
theorem law_fixSide (g : (z : Z) → V z) (p : Prog (G ⊕ Z) (Two RG V) α) (e) :
    lawWith E.answer (fixSide g p) e = lawWith (tab E g) p e := by
  induction p generalizing e with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b e)
  | ask y k ih =>
    cases y with
    | inl y => exact congrArg (E.answer y e).bind (funext fun r => ih r.1 r.2)
    | inr z => rw [lawWith, tab, PMF.pure_bind]; exact ih _ e
theorem still_tab {a : G → Bool} (hs : Still a E.answer) (g : (z : Z) → V z) : Still (Sum.elim a fun _ => true) (tab E g)
  | .inl y, e, hy => hs y e hy
  | .inr z, _, _ => ⟨g z, rfl⟩
/-- The sure value of a routine. -/
def sure (g : (z : Z) → V z) (e : E.σ) (f : Prog (G ⊕ Z) (Two RG V) S.V) : S.V :=
  if h : ∃ v, lawWith (tab E g) f e = .pure (v, e) then h.choose else 0
theorem law_sure {a : G → Bool} (hs : Still a E.answer) (g : (z : Z) → V z) {f : Prog (G ⊕ Z) (Two RG V) S.V} {k}
    (u : Law.Plain (Sum.elim a fun _ => true) f k) (e) : lawWith (tab E g) f e = .pure (sure E g e f, e) := by
  have h := lawWith_plain (still_tab E hs g) u e
  rw [sure, dif_pos h]; exact h.choose_spec
/-- A program with a weight on its output. -/
structure Term (RG : G → Type) (V : Z → Type) where
  {β : Type} (p : Prog (G ⊕ Z) (Two RG V) β) (φ : β → ℝ≥0∞)
def Term.at (t : Term RG V) (g : (z : Z) → V z) (e : E.σ) : ℝ≥0∞ := mean (tab E g) t.p e fun r => t.φ r.1
def Term.val (ν : (z : Z) → PMF (V z)) (t : Term RG V) : ℝ≥0∞ := avg (E.law (aside ν t.p)) t.φ
theorem lift (ν : (z : Z) → PMF (V z)) {ι : Type} (s : Finset ι) (t₀ : Term RG V) (t : ι → Term RG V) (c : ι → ℝ≥0∞) (c₀ c₁ : ℝ≥0∞)
    (h : ∀ g e, t₀.at E g e + c₀ ≤ ∑ j ∈ s, c j * (t j).at E g e + c₁) :
    t₀.val E ν + c₀ ≤ ∑ j ∈ s, c j * (t j).val E ν + c₁ := by
  obtain ⟨Ω, _, μ, _, tb, -, key⟩ := sideMean Z V ν
  have meas (u : Term RG V) (e) : Measurable fun g => u.at E (tb g) e := by
    simpa only [Term.at, mean, law_fixSide] using (key G u.β E.σ RG u.p E.answer e fun r => u.φ r.1).1
  have eq (u : Term RG V) : u.val E ν = ∑' e, E.start e * ∫⁻ g, u.at E (tb g) e ∂μ := by
    rw [Term.val, Env.law, avg_bind]
    refine tsum_congr fun e => congrArg _ ?_
    rw [Textbook.avg_map]
    simpa only [Term.at, mean, avg, law_fixSide] using (key G u.β E.σ RG u.p E.answer e fun r => u.φ r.1).2
  simp only [eq]
  rw [← psum_const E.start c₀, ← psum_const E.start c₁]
  simp only [← wsum_mul, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.mul_sum, ← wsum_add]
  refine wsum_le fun e _ => ?_
  have a (x : ℝ≥0∞) : x = ∫⁻ _, x ∂μ := by simp
  rw [a c₀, a c₁, ← lintegral_add_right _ measurable_const]
  simp only [← lintegral_const_mul _ (meas _ e)]
  rw [← lintegral_finsetSum _ fun j _ => (meas _ e).const_mul _, ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun g => h _ e
theorem at_shadow {a : G → Bool} (hs : Still a E.answer) {T : Tree S (G ⊕ Z) (Two RG V) β} {o k q d n}
    (c : T.Caps o (Law.Plain (Sum.elim a fun _ => true) · k) q d n) {ψ} (hψ : mass ψ = 1) (φ g e) :
    Term.at E ⟨T.shadow ψ, φ⟩ g e = fm (tab E g) (sure E g) T φ ψ e := by
  have := formed _ _ _ _ _ T _ _ q d n (tab E g) (sure E g) (fun r => φ r.1) ψ e c fun f e u => law_sure E hs g u e
  rwa [hψ, ENNReal.ofReal_one, mul_one] at this
theorem val_pr (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) β) (P : β → Prop) :
    Term.val E ν ⟨p, ind P⟩ = .ofReal (pr (E.law (aside ν p)) P) := by
  rw [Textbook.pr_eq, ENNReal.ofReal_toReal (Textbook.avg_ne_top _ _)]; rfl

/-! ## Moves and classical calls -/
variable {G' τ : Type} {RG' : G' → Type}
theorem after_map (f : α → γ) (p : Prog G RG α) (k : γ → Tree S G RG β) : after (f <$> p) k = after p fun a => k (f a) :=
  after_bind p _ k
theorem serve_after (g : (y : G) → τ → Prog G' RG' (RG y × τ)) (fin : β → τ → Prog G' RG' γ) (p : Prog G RG α)
    (k : α → Tree S G RG β) (u : τ) : (after p k).serve g fin u = after (p.serve g u) fun r => (k r.1).serve g fin r.2 := by
  induction p generalizing u with
  | ret a => rfl
  | draw p f ih => exact congrArg (Tree.draw p) (funext fun b => ih b u)
  | ask y f ih => rw [Prog.serve, after_bind]; exact congrArg (after (g y u)) (funext fun r => ih r.1 r.2)
theorem serve_state {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)} {e : τ → σ}
    (he : ∀ x u, h x (e u) = Prod.map id e <$> h' x u) (p : Prog Q R α) (u : τ) : p.serve h (e u) = Prod.map id e <$> p.serve h' u := by
  induction p generalizing u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b u)
  | ask x k ih =>
    rw [Prog.serve, Prog.serve, he, Law.map_bind]
    exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (Law.bind_assoc (h' x u) _ _).symm
theorem moves_watch (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) (mine rest) (t : Tree S Q R α) (s) :
    (∀ (τ : Type) (e : τ → σ) h' u, (∀ x u, h x (e u) = Prod.map id e <$> h' x u) → e u = s →
      watch h' (fun a u => fin a (e u)) (fun u => mine (e u)) (fun u => rest (e u)) t u = watch h fin mine rest t s) ∧
    ∀ (G' τ : Type) (RG' : G' → Type) (g : (y : G) → τ → Prog G' RG' (RG y × τ)) u,
      (watch h fin mine rest t s).serve g (fun v _ => .ret v) u =
        watch (Law.nest h g) (fun a z => Prod.fst <$> (fin a z.1).serve g z.2) (fun z => mine z.1) (fun z => rest z.1) t (s, u) := by
  refine ⟨fun τ e h' u he hu => ?_, fun G' τ RG' g u => ?_⟩
  · subst hu
    induction t generalizing u with
    | ret a => rfl
    | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b u)
    | ask x k ih => simp only [watch, he, after_map, ih]; rfl
    | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o u)
    | layer l f k ih => simp only [watch, serve_state he, Functor.map_map, ih]; rfl
  · induction t generalizing s u with
    | ret a => simp only [watch, serve_after, after_map]; rfl
    | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s u)
    | ask x k ih =>
      simp only [watch]; split_ifs
      · rfl
      · rfl
      · simp only [serve_after, Law.nest, after_map, ih]
    | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o s u)
    | layer l f k ih =>
      refine congrArg (Tree.act 2 _) (funext fun o => ?_)
      match o with
      | 0 => simp only [Tree.serve, ih, Law.serve_serve, serve_map, Functor.map_map]
      | 1 => rfl
      | 2 => rfl
variable (h : (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β) {mark : G → Bool}
theorem calls_watch (mine rest : σ → Q → Prop) (t : Tree S Q R α) (s) {N}
    (c : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (watch h fin mine rest t s).skel N := by
  induction t generalizing s N with
  | ret a => rw [watch, skel_after]; exact Law.calls_bind.2 ((Law.calls_iff.1 c).imp fun _ _ _ => trivial)
  | draw p k ih => exact fun b hb => ih b s (c b hb)
  | ask x k ih =>
    rw [watch]; split_ifs
    · trivial
    · trivial
    · rw [skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ c)).imp fun r _ u => ih r.1 r.2 u)
  | act m op k ih => exact fun o ho => ih o s (c o ho)
  | layer l f k ih =>
    intro o _
    match o with
    | 0 => exact ih s c
    | 1 => trivial
    | 2 => trivial
theorem calls_extract (rest : σ → Q → Prop) (c' b) (t : Tree S Q R α) (s i) {N}
    (c : Law.Calls mark ((t.skel.serve h s).bind fun r => fin r.1 r.2) N) : Law.Calls mark (extract h rest c' b t s i).skel N := by
  induction t generalizing s N i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b s i (c b hb)
  | ask x k ih =>
    rw [extract]; split
    · trivial
    split
    · trivial
    · rw [skel_after]
      exact Law.calls_bind.2 ((Law.calls_bind.1 ((Law.bind_assoc (h x s) _ _) ▸ c)).imp fun r _ u => ih r.1 r.2 _ u)
  | act m op k ih => exact fun o ho => ih o s i (c o ho)
  | layer l f k ih =>
    rw [extract]; split
    · exact fun _ _ => trivial
    · intro o _
      match o with
      | 0 => exact ih s _ c
      | 1 => trivial
      | 2 => trivial
end Quantum.Puncture
