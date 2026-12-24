import Adaptive.Tables.Proof.WeakReal
/-! # Reporting runs with weak tests: related hosts, dead states and earlier stops -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Matrix Reset
open Textbook (M ind pr)
open scoped ENNReal
variable {Q G α β σ τ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs} {cl : Bool}
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)

/-- The points that a measured layer outputs. -/
abbrev pts (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (o : Fin (Fintype.card S.Basis + 1)) : Set Q :=
  {x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}

theorem fm_wreport_layer (h : (x : Q) → σ → Prog G RG (R x × σ)) (hit stop : σ → Q → Prop) (w : ℝ) (l f) (k : Tree S Q R α)
    (s : σ) (φ : Option (Set Q × σ) → ℝ≥0∞) (ψ e) :
    fm E val (Weak.wreport h cl hit stop w (.layer l f k) s) φ ψ e =
      fm E val (Weak.wreport h cl hit stop w k s) φ (shift l (adds val h f s e) (Weak.trial w (Meets (hit s) l f) 0 *ᵥ ψ)) e +
      ∑ o, φ (some (pts l f o, s)) * M (Textbook.measure S o *ᵥ (Weak.trial w (Meets (hit s) l f) 1 *ᵥ ψ)) := by
  rw [Weak.wreport, fm_act, Fin.sum_univ_two]
  simp only [fm_layer, fm_act, fm_ret]

theorem wreport_rel {h : (x : Q) → σ → Prog G RG (R x × σ)} {h' : (x : Q) → τ → Prog G RG (R x × τ)}
    {hit stop : σ → Q → Prop} {hit' stop' : τ → Q → Prop} {w : ℝ} {o c : Q → Bool} {t : Tree S Q R α} {q d n : ℕ}
    (Rel : τ → σ → Prop) (hm : ∀ u s, Rel u s → ∀ x, (hit' u x ↔ hit s x) ∧ (stop' u x ↔ stop s x))
    (hh : ∀ u s x, Rel u s → (o x ∨ ¬ hit s x ∧ ¬ stop s x) → ∃ p : Prog G RG (R x × τ × σ), Leaves (fun y => Rel y.2.1 y.2.2) p ∧
      h' x u = (fun y => (y.1, y.2.1)) <$> p ∧ h x s = (fun y => (y.1, y.2.2)) <$> p)
    {φ : Option (Set Q × σ) → ℝ≥0∞} {φ' : Option (Set Q × τ) → ℝ≥0∞} (hn : φ' none = φ none)
    (hs : ∀ X u s, Rel u s → φ' (some (X, u)) = φ (some (X, s)))
    (hc : t.Caps c (Law.Plain o · 1) q d n) (ψ u s e) (rel : Rel u s) :
    fm E val (Weak.wreport h' cl hit' stop' w t u) φ' ψ e = fm E val (Weak.wreport h cl hit stop w t s) φ ψ e := by
  induction t generalizing q d n ψ u s e with
  | ret a => simp only [Weak.wreport, fm_ret, hn]
  | draw p k ih =>
    exact le_antisymm (wsum_le fun y hy => (ih y (hc y hy) ψ u s e rel).le) (wsum_le fun y hy => (ih y (hc y hy) ψ u s e rel).ge)
  | ask x k ih =>
    simp only [Weak.wreport, (hm u s rel x).1, (hm u s rel x).2]
    split_ifs with a a' b
    · simp only [fm_ret, hs _ u s rel]
    · simp only [fm_ret, hn]
    · simp only [fm_ret, hn]
    obtain ⟨p, lv, e₁, e₂⟩ := hh u s x rel (.inr ⟨a, b⟩)
    rw [e₁, e₂, after_map, after_map, fm_after, fm_after]
    have (y) (hy : lawWith E p e y ≠ 0) := ih y.1.1 (hc.2 _) ψ _ _ y.2 (of_leaves lv E e y hy)
    exact le_antisymm (wsum_le fun y hy => (this y hy).le) (wsum_le fun y hy => (this y hy).ge)
  | act k op f ih => simp only [Weak.wreport, fm_act]; exact Finset.sum_congr rfl fun i _ => ih i (hc.2 i) _ u s e rel
  | layer l f k ih =>
    have a : adds val h' f u e = adds val h f s e := funext fun x => congrArg (val e) (by
      rcases plain_one (hc.1 x) with ⟨b, e'⟩ | ⟨y, g, oy, e'⟩
      · rw [e']; rfl
      · obtain ⟨p, -, e₁, e₂⟩ := hh u s y rel (.inl oy)
        simp only [e', Prog.serve, e₁, e₂, Law.map_eq, Law.bind_assoc, Prog.bind])
    have m₁ : Meets (hit' u) l f = Meets (hit s) l f := funext fun z => propext (meets_iff (fun x => (hm u s rel x).1) l f z)
    rw [fm_wreport_layer, fm_wreport_layer, a, m₁, ih hc.2.2.2 _ u s e rel]
    simp only [hs _ u s rel]

section
variable {h : (x : Q) → σ → Prog G RG (R x × σ)} {hit stop : σ → Q → Prop} {w : ℝ} {φ : Option (Set Q × σ) → ℝ≥0∞}
  {Dead : σ → Prop} (h₀ : φ none = 0) (h₁ : ∀ X s, Dead s → φ (some (X, s)) = 0) (keep : ∀ s x, Dead s → Leaves (Dead ·.2) (h x s))
include h₀ h₁ keep
theorem wreport_dead (t : Tree S Q R α) (ψ s e) (u : Dead s) : fm E val (Weak.wreport h cl hit stop w t s) φ ψ e = 0 := by
  induction t generalizing ψ s e with
  | ret a => simp [Weak.wreport, fm_ret, h₀]
  | draw p k ih => simp [Weak.wreport, fm_draw, ih _ ψ s e u]
  | ask x k ih =>
    simp only [Weak.wreport]
    split_ifs
    · simp [fm_ret, h₁ _ s u]
    · simp [fm_ret, h₀]
    · simp [fm_ret, h₀]
    · rw [fm_after]
      refine le_antisymm ((wsum_le (B := fun _ => 0) fun y hy => (ih _ ψ _ _ (of_leaves (keep s x u) E e y hy)).le).trans (by simp)) zero_le
  | act k op f ih => simp [Weak.wreport, fm_act, ih _ _ s e u]
  | layer l f k ih => rw [fm_wreport_layer, ih _ s e u]; simp [h₁ _ s u]
variable {o c : Q → Bool} {q d n : ℕ}
theorem wreport_early {stop' : σ → Q → Prop} (hr : ∀ s x, stop s x → stop' s x)
    (hs : ∀ s x, stop' s x → stop s x ∨ ¬ o x ∧ Leaves (Dead ·.2) (h x s)) {t : Tree S Q R α}
    (hc : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    fm E val (Weak.wreport h cl hit stop w t s) φ ψ e ≤ fm E val (Weak.wreport h cl hit stop' w t s) φ ψ e := by
  induction t generalizing q d n ψ s e with
  | ret a => exact le_rfl
  | draw p k ih => exact wsum_le fun y hy => ih y (hc y hy) ψ s e
  | ask x k ih =>
    simp only [Weak.wreport]
    by_cases a : hit s x
    · simp [a]
    by_cases b : stop s x
    · simp [a, b, hr s x b]
    simp only [a, b, if_false]
    split_ifs with b'
    · rw [fm_after, fm_ret, h₀, zero_mul]
      exact (wsum_le (B := fun _ => 0) fun y hy => (wreport_dead E val h₀ h₁ keep _ ψ _ _
        (of_leaves ((hs s x b').resolve_left b).2 E e y hy)).le).trans (by simp)
    · rw [fm_after, fm_after]; exact wsum_le fun y _ => ih _ (hc.2 _) ψ _ _
  | act k op f ih => simp only [Weak.wreport, fm_act]; exact Finset.sum_le_sum fun i _ => ih i (hc.2 i) _ s e
  | layer l f k ih =>
    rw [fm_wreport_layer, fm_wreport_layer]
    exact add_le_add (ih hc.2.2.2 _ s e) le_rfl
end
end Adaptive.Tables
