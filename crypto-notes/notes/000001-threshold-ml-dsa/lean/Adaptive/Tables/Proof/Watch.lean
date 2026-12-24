import Quantum.Puncture.Proof.Top
import Common.Tools.Prog
import Quantum.Proof.BuiltSame
import Quantum.Proof.BuiltTableOwn
/-! # Watched runs under related hosts, under earlier stops and under a map of calls -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset MeasureTheory
open Textbook (M ind pr)
open scoped ENNReal
variable {Q G G' Z α β γ σ τ ε : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type} {S : Regs}

theorem of_leaves {P : γ → Prop} {p : Prog G RG γ} (hp : Leaves P p) (E : (y : G) → ε → PMF (RG y × ε)) (e r)
    (hr : lawWith E p e r ≠ 0) : P r.1 := by
  induction p generalizing e with
  | ret a => rw [lawWith, PMF.pure_apply] at hr; split_ifs at hr with u; exacts [u ▸ hp, (hr rfl).elim]
  | draw p k ih =>
    obtain ⟨b, -, u⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hr)
    exact ih b (hp b) e u
  | ask x k ih =>
    obtain ⟨b, -, u⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hr)
    exact ih b.1 (hp b.1) b.2 u
theorem plain_one {o : Q → Bool} {f : Prog Q R β} (u : Law.Plain o f 1) :
    (∃ b, f = .ret b) ∨ ∃ x, ∃ e : R x → β, o x ∧ f = .ask x fun r => .ret (e r) := by
  cases f with
  | ret b => exact .inl ⟨b, rfl⟩
  | draw p k => exact u.elim
  | ask x k =>
    have w : ∀ r, ∃ b, k r = .ret b := fun r => by
      have := u.2.2 r
      cases hk : k r with
      | ret b => exact ⟨b, rfl⟩
      | draw p k => rw [hk] at this; exact this.elim
      | ask y k' => rw [hk] at this; exact absurd this.2.1 (by simp)
    choose e he using w
    exact .inr ⟨x, e, u.1, congrArg _ (funext he)⟩
theorem meets_plain {o : Q → Bool} {P P' : Q → Prop} (h : ∀ x, o x → (P x ↔ P' x)) {l} {f : S.X → Prog Q R S.V}
    (hf : ∀ x, Law.Plain o (f x) 1) (z) : Meets P l f z ↔ Meets P' l f z := by
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun x => exists_congr fun k => and_congr_right fun e => h x ?_
  have := hf (z.1 u); rw [e] at this; exact this.1

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable {h : (x : Q) → σ → Prog G RG (R x × σ)} {fin : α → σ → Prog G RG β} {o c : Q → Bool} {t : Tree S Q R α} {q d n : ℕ}
theorem watch_rel {h' : (x : Q) → τ → Prog G RG (R x × τ)} {fin' : α → τ → Prog G RG β} {m' r' m r} (Rel : τ → σ → Prop)
    (hm : ∀ u s, Rel u s → ∀ x, (m' u x ↔ m s x) ∧ (r' u x ↔ r s x)) (hf : ∀ u s, Rel u s → ∀ a, fin' a u = fin a s)
    (hh : ∀ u s x, Rel u s → (o x ∨ ¬ m s x ∧ ¬ r s x) → ∃ p : Prog G RG (R x × τ × σ), Leaves (fun y => Rel y.2.1 y.2.2) p ∧
      h' x u = (fun y => (y.1, y.2.1)) <$> p ∧ h x s = (fun y => (y.1, y.2.2)) <$> p)
    (hc : t.Caps c (Law.Plain o · 1) q d n) (φ ψ u s e) (rel : Rel u s) :
    fm E val (watch h' fin' m' r' t u) φ ψ e = fm E val (watch h fin m r t s) φ ψ e := by
  induction t generalizing q d n ψ u s e with
  | ret a => simp only [watch, hf u s rel]
  | draw p k ih =>
    exact le_antisymm (wsum_le fun y hy => (ih y (hc y hy) ψ u s e rel).le) (wsum_le fun y hy => (ih y (hc y hy) ψ u s e rel).ge)
  | ask x k ih =>
    simp only [watch, (hm u s rel x).1, (hm u s rel x).2]
    split_ifs with a b
    · rfl
    · rfl
    obtain ⟨p, lv, e₁, e₂⟩ := hh u s x rel (.inr ⟨a, b⟩)
    rw [e₁, e₂, after_map, after_map, fm_after, fm_after]
    have (y) (hy : lawWith E p e y ≠ 0) := ih y.1.1 (hc.2 _) ψ _ _ y.2 (of_leaves lv E e y hy)
    exact le_antisymm (wsum_le fun y hy => (this y hy).le) (wsum_le fun y hy => (this y hy).ge)
  | act k op f ih => simp only [watch, fm_act]; exact Finset.sum_congr rfl fun i _ => ih i (hc.2 i) _ u s e rel
  | layer l f k ih =>
    have a : adds val h' f u e = adds val h f s e := funext fun x => congrArg (val e) (by
      rcases plain_one (hc.1 x) with ⟨b, e'⟩ | ⟨y, g, oy, e'⟩
      · rw [e']; rfl
      · obtain ⟨p, -, e₁, e₂⟩ := hh u s y rel (.inl oy)
        simp only [e', Prog.serve, e₁, e₂, Law.map_eq, Law.bind_assoc, Prog.bind])
    have m₁ : Meets (m' u) l f = Meets (m s) l f := funext fun z => propext (meets_iff (fun x => (hm u s rel x).1) l f z)
    have m₂ : Meets (r' u) l f = Meets (r s) l f := funext fun z => propext (meets_iff (fun x => (hm u s rel x).2) l f z)
    rw [fm_watch_layer, fm_watch_layer, a, m₁, m₂, ih hc.2.2.2 _ u s e rel]
variable {φ : Verdict β → ℝ≥0∞} (h₀ : φ .stopped = 0) (h₁ : ∀ b, φ (.done b) = 0) {m r r' : σ → Q → Prop} {Dead : σ → Prop}
  (hd : ∀ s x, Dead s → ¬ m s x) (keep : ∀ s x, Dead s → Leaves (Dead ·.2) (h x s))
include h₀ h₁ hd keep
theorem dead (t : Tree S Q R α) (ψ s e) (u : Dead s) : fm E val (watch h fin m r t s) φ ψ e = 0 := by
  induction t generalizing ψ s e with
  | ret a => simp [watch, fm_after, fm_ret, h₁]
  | draw p k ih => simp [watch, fm_draw, ih _ ψ s e u]
  | ask x k ih =>
    simp only [watch, hd s x u, if_false]
    split_ifs
    · simp [fm_ret, h₀]
    · rw [fm_after]
      refine le_antisymm ((wsum_le (B := fun _ => 0) fun y hy => (ih _ ψ _ _ (of_leaves (keep s x u) E e y hy)).le).trans (by simp)) zero_le
  | act k op f ih => simp [watch, fm_act, ih _ _ s e u]
  | layer l f k ih =>
    have : cut (Meets (m s) l f) ψ = 0 := funext fun z => if_neg fun ⟨_, _, x, _, _, a⟩ => hd s x u a
    rw [fm_watch_layer, ih _ s e u, this, h₀]; simp [M, mass_zero]
theorem early (hr : ∀ s x, r s x → r' s x) (hs : ∀ s x, r' s x → r s x ∨ ¬ o x ∧ Leaves (Dead ·.2) (h x s))
    (hc : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    fm E val (watch h fin m r t s) φ ψ e ≤ fm E val (watch h fin m r' t s) φ ψ e := by
  induction t generalizing q d n ψ s e with
  | ret a => exact le_rfl
  | draw p k ih => exact wsum_le fun y hy => ih y (hc y hy) ψ s e
  | ask x k ih =>
    simp only [watch]
    by_cases a : m s x
    · simp [a]
    by_cases b : r s x
    · simp [a, b, hr s x b]
    simp only [a, b, if_false]
    split_ifs with b'
    · rw [fm_after]
      exact (wsum_le (B := fun _ => 0) fun y hy => (dead E val h₀ h₁ hd keep _ ψ _ _
        (of_leaves ((hs s x b').resolve_left b).2 E e y hy)).le).trans (by simp)
    · rw [fm_after, fm_after]; exact wsum_le fun y _ => ih _ (hc.2 _) ψ _ _
  | act k op f ih => simp only [watch, fm_act]; exact Finset.sum_le_sum fun i _ => ih i (hc.2 i) _ s e
  | layer l f k ih =>
    have m₂ : Meets (r s) l f = Meets (r' s) l f := funext fun z => propext
      (meets_plain (fun x ox => ⟨hr s x, fun a => (hs s x a).resolve_right fun u => u.1 ox⟩) hc.1 z)
    rw [fm_watch_layer, fm_watch_layer, m₂]
    exact add_le_add (add_le_add (ih hc.2.2.2 _ s e) le_rfl) le_rfl
omit h₀ h₁ hd keep

theorem watch_via (g : (y : G) → Prog G' RG' (RG y)) (m r) (t : Tree S Q R α) (s ψ) :
    ((watch h fin m r t s).shadow ψ).via g =
      (watch (fun x s => (h x s).via g) (fun a s => (fin a s).via g) m r t s).shadow ψ := by
  induction t generalizing s ψ with
  | ret a => simp only [watch, shadow_after, Textbook.via_bind]; rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s ψ)
  | ask x k ih =>
    simp only [watch]; split_ifs
    · rfl
    · rfl
    · simp only [shadow_after, Textbook.via_bind, ih]
  | act k op f ih => exact congrArg (Prog.draw _) (funext fun b => ih b s _)
  | layer l f k ih =>
    refine congrArg (Prog.draw _) (funext fun i => ?_)
    match i with
    | 0 => simp only [Tree.shadow, every, via_bind, via_map, via_each, via_serve, ih]
    | 1 => rfl
    | 2 => rfl
/-- A map of the calls below, beside private oracles. -/
def beside' (g : (y : G) → Prog G' RG' (RG y)) : (y : G ⊕ Z) → Prog (G' ⊕ Z) (Two RG' V) (Two RG V y)
  | .inl y => Quantum.up (g y)
  | .inr z => call (R := Two RG' V) (.inr z)
theorem aside_via (ν : (z : Z) → PMF (V z)) (g : (y : G) → Prog G' RG' (RG y)) (p : Prog (G ⊕ Z) (Two RG V) α) :
    (aside ν p).via g = aside ν (p.via (beside' g)) := by
  have key (T) : (p.serve (keeps ν) T).via g = (p.via (beside' g)).serve (keeps ν) T := by
    induction p generalizing T with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b T)
    | ask c k ih =>
      cases c with
      | inl x =>
        change (g x).bind _ = ((Quantum.up (g x)).bind _).serve _ T
        rw [Law.serve_bind, serve_up, Law.map_bind]; exact congrArg _ (funext fun r => ih r T)
      | inr z =>
        change ((keeps (V := RG) ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2).via g =
          (keeps (V := RG') ν (.inr z) T).bind fun r => ((k r.1).via (beside' g)).serve (keeps ν) r.2
        cases e : T z with
        | some v => simp only [keeps, e]; exact ih v T
        | none => simp only [keeps, e]; exact congrArg (Prog.draw (ν z)) (funext fun v => ih v _)
  rw [aside, aside, via_map, key]

variable (E : Env G RG) (ν : (z : Z) → PMF (V z))
theorem val_draw (p : PMF γ) (k : γ → Prog (G ⊕ Z) (Two RG V) α) (φ) :
    Term.val E ν ⟨.draw p k, φ⟩ = ∑' b, p b * Term.val E ν ⟨k b, φ⟩ := by
  have : aside ν (.draw p k) = .draw p fun b => aside ν (k b) := rfl
  simp only [Term.val, this, law_draw, avg_bind]
theorem lift₂ {ι : Type} [Fintype ι] (t₀ t : ι → Term RG V) (c c₁ : ℝ≥0∞)
    (h : ∀ g e, ∑ j, (t₀ j).at E g e ≤ c * ∑ j, (t j).at E g e + c₁) : ∑ j, (t₀ j).val E ν ≤ c * ∑ j, (t j).val E ν + c₁ := by
  obtain ⟨Ω, _, μ, _, tb, -, key⟩ := sideMean Z V ν
  have meas (u : Term RG V) (e) : Measurable fun g => u.at E (tb g) e := by
    simpa only [Term.at, mean, law_fixSide] using (key G u.β E.σ RG u.p E.answer e fun r => u.φ r.1).1
  have eq (u : Term RG V) : u.val E ν = ∑' e, E.start e * ∫⁻ g, u.at E (tb g) e ∂μ := by
    rw [Term.val, Env.law, avg_bind]
    refine tsum_congr fun e => congrArg _ ?_
    rw [Textbook.avg_map]
    simpa only [Term.at, mean, avg, law_fixSide] using (key G u.β E.σ RG u.p E.answer e fun r => u.φ r.1).2
  simp only [eq]
  rw [← psum_const E.start c₁, ← wsum_fin, ← wsum_fin, ← wsum_mul, ← wsum_add]
  refine wsum_le fun e _ => ?_
  have a (x : ℝ≥0∞) : x = ∫⁻ _, x ∂μ := by simp
  rw [a c₁, ← lintegral_finsetSum _ fun j _ => meas _ e, ← lintegral_finsetSum _ fun j _ => meas _ e,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => meas _ e), ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun g => h _ e
theorem mix₂ {E : Env G RG} {a : G → Bool} (hE : Tabled E a) {ι : Type} [Fintype ι] (t₀ t : ι → Term RG V) (c c₁ : ℝ≥0∞)
    (h : ∀ E' : Env G RG, Still a E'.answer → ∀ g e, ∑ j, (t₀ j).at E' g e ≤ c * ∑ j, (t j).at E' g e + c₁) :
    ∑ j, (t₀ j).val E ν ≤ c * ∑ j, (t j).val E ν + c₁ := by
  obtain ⟨N⟩ := hE
  have one (u : Term RG V) : IsMean fun E => u.val E ν := ⟨_, _, u.φ, fun _ => rfl⟩
  have x (x : ℝ≥0∞) : x = ∫⁻ _, x ∂N.μ := by simp
  rw [(IsMean.sum _ fun j => one (t₀ j)).mix N, ((IsMean.sum _ fun j => one (t j)).mul c).mix N, x c₁,
    ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun ω => lift₂ _ ν t₀ t c c₁ (h _ (N.still ω))
end Adaptive.Tables
