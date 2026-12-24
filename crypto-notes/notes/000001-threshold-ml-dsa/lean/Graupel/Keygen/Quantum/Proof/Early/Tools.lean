import Graupel.Keygen.Quantum.Proof.Acts
import MoulinUnaided.Proof.EngineWire.Real
/-! # General tools for the early rounds -/
noncomputable section
namespace Graupel.Keygen.Quantum.Early
open Classical Function Common Common.Channels
open _root_.Quantum (fixSide)
open scoped ENNReal
variable {I Q Q' Z α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- Draws outside the supports can be cut off, for two marks at once. -/
theorem prune {o o' : Q → Bool} {p : Prog Q R α} {n n' : ℕ} (hp : Law.Calls o p n) (hp' : Law.Calls o' p n') :
    ∃ p' : Prog Q R α, (p'.Calls o n ∧ p'.Calls o' n') ∧ p.Same p' := by
  induction p generalizing n n' with
  | ret a => exact ⟨.ret a, ⟨trivial, trivial⟩, .refl _⟩
  | draw l k ih =>
    choose f hf using fun b (hb : b ∈ l.support) => ih b (hp b hb) (hp' b hb)
    obtain ⟨b₀, h₀⟩ := l.support_nonempty
    refine ⟨.draw l fun b => if hb : b ∈ l.support then f b hb else f b₀ h₀, ⟨fun b => ?_, fun b => ?_⟩,
      .sample_right l (f' := fun b => if hb : b ∈ l.support then f b hb else f b₀ h₀) fun b hb => ?_⟩
    · dsimp only; split; exacts [(hf ..).1.1, (hf ..).1.1]
    · dsimp only; split; exacts [(hf ..).1.2, (hf ..).1.2]
    · rw [dif_pos hb]; exact (hf b hb).2
  | ask x k ih =>
    choose f hf using fun r => ih r (hp.2 r) (hp'.2 r)
    exact ⟨.ask x f, ⟨⟨hp.1, fun r => (hf r).1.1⟩, hp'.1, fun r => (hf r).1.2⟩, .call_right x fun r => (hf r).2⟩
theorem calls_or {o o' c : Q → Bool} (e : ∀ x, c x → o x ∨ o' x) {p : Prog Q R α} {n n' : ℕ} (h : Law.Calls o p n) (h' : Law.Calls o' p n') :
    Law.Calls c p (n + n') := by
  induction p generalizing n n' with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    have a := h.1; have b := h'.1
    have d : (c x).toNat ≤ (o x).toNat + (o' x).toNat := by
      have := e x; revert this; cases c x <;> cases o x <;> cases o' x <;> simp
    exact ⟨by omega, fun r => Law.calls_mono (ih r (h.2 r) (h'.2 r)) (by omega)⟩
/-- A routine on private oracles alone leans. -/
theorem leans_side {o' : Q' → Bool} {f : Prog Z V β} {k : ℕ} (u : Law.Plain (fun _ => true) f k) :
    Leans (R' := R') o' (f.via fun z => .ask (.inr z) .ret) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw => exact u.elim
  | ask z g ih => exact ⟨u.2.1, fun v => ih v (u.2.2 v)⟩
theorem leans_map {o' : Q' → Bool} {f : Prog (Q' ⊕ Z) (Two R' V) β} {k : ℕ} (u : Leans o' f k) (e : β → α) : Leans o' (e <$> f) k := by
  induction f generalizing k with
  | ret b => trivial
  | draw => exact u.elim
  | ask z g ih =>
    rcases z with x | z
    · exact ⟨u.1, fun r => let ⟨b, hb⟩ := u.2 r; ⟨e b, (congrArg (e <$> ·) hb :)⟩⟩
    · exact ⟨u.1, fun v => ih v (u.2 v)⟩

/-! ## Private oracles beside a host -/
section
variable (ν : (z : Z) → PMF (V z)) (g : (x : Q) → τ → PMF (R x × τ))
theorem keeps_below (p : Prog Q R α) (T : Tab V) (t : τ) : lawWith (under g (keeps ν)) (p.via fun y => .ask (.inl y) .ret) (T, t) =
    (lawWith g p t).map fun r => (r.1, T, r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := g) (fun e => (T, e)) fun x e => ?_]
  refine .symm ((lawWith_call _ (Sum.inl x) _).trans ?_)
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem keeps_cell (z : Z) (T : Tab V) (t : τ) : under g (keeps ν) (.inr z) (T, t) = (ro ν z T).map fun r => (r.1, r.2, t) := by
  cases h : T z with
  | some v => rw [ro_some _ h, PMF.pure_map]; simp only [under, keeps, h]; exact PMF.pure_map _ _
  | none => rw [ro_none _ h, PMF.map_comp]; simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem keeps_side (p : Prog Z V α) (T : Tab V) (t : τ) : lawWith (under g (keeps ν)) (p.via fun y => .ask (.inr y) .ret) (T, t) =
    (lawWith (ro ν) p T).map fun r => (r.1, r.2, t) := by
  rw [lawWith_via, ← lawWith_abs (h := ro ν) (fun T => (T, t)) fun x T => ?_]
  exact ((lawWith_call _ (Sum.inr x) _).trans (keeps_cell ν g x T t)).symm
/-- The program with its calls below answered by g, as a program on its private oracles. -/
def shut : (x : Q ⊕ Z) → τ → Prog Z V (Two R V x × τ)
  | .inl x, t => sample (g x t)
  | .inr z, t => (·, t) <$> call z
theorem shut_lazy (p : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lawWith (ro ν) (p.serve (shut g) t) T) (fun r => φ r.1) = mean (lawWith g (Prod.fst <$> p.serve (keeps ν) T) t) φ := by
  rw [mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  have := lawWith_abs (h := under (ro ν) (shut g)) (h' := under g (keeps ν)) Prod.swap (fun x u => ?_) p (t, T)
  · rw [show (T, t) = Prod.swap (t, T) from rfl, ← this, mean_map]; rfl
  rcases x with x | z
  · simp only [under, shut, keeps, lawWith_map, lawWith_sample, lawWith_call, PMF.map_comp]; rfl
  · rw [show Prod.swap u = (u.2, u.1) from rfl, keeps_cell]
    simp only [under, shut, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem shut_fixed (f : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) (t : τ) :
    fixed f (p.serve (shut g) t) = lawWith g (fixSide f p) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b t)
  | ask x k ih =>
    rcases x with x | z
    · exact congrArg (g x t).bind (funext fun r => ih r.1 r.2)
    · exact ih _ t
end
/-- A bound at each fixed table of the private oracles holds for drawn tables. -/
theorem le_chance [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (Γ : Game I R α) (D : I → Prog (Q ⊕ Z) (Two R V) α) (p : Prog Z V Prop)
    (h : ∀ f, mean (fixed f p) ind ≤ .ofReal (Γ.chance fun i => fixSide f (D i))) :
    (Env.random ν).Pr p ≤ Γ.chance fun i => aside ν (D i) := by
  let μ := lazyT Γ.ν (Hop.raise (Γ.first ())) fun _ => none
  let p' : Prog Z V (α × Γ.σ × Tab Γ.V) := .draw μ fun y => (D y.1.1).serve (shut Γ.law) (y.1.2, y.2)
  have a := averaged Z _ _ V ν p p' ind (fun r => Γ.fin r.1 r.2) fun f => (h f).trans_eq (by
    rw [Hop.valued]
    refine .symm ((mean_bind ..).trans (mean_congr _ fun y _ => ?_))
    rw [shut_fixed]; rfl)
  refine ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg ?_
  rw [Hop.valued, Env.law_random, ← mean_ind_true]
  refine a.trans_eq ?_
  rw [lazy_eq_lawWith]
  refine (mean_map ..).trans ((mean_lawWith_draw ..).trans (mean_congr _ fun y _ => ?_))
  exact shut_lazy ν Γ.law (D y.1.1) _ _ fun r => Γ.fin r.1 r.2

/-! ## A host inside a program -/
section
open MoulinUnaided.EngineWire (inside)
variable {A B σ₁ σ₂ : Type} {RA : A → Type} {RB : B → Type} (h₁ : (x : A) → σ₁ → PMF (RA x × σ₁)) (fin : α → σ₁ → PMF Prop)
theorem law_inside (h₂ : (y : B) → σ₂ → PMF (RB y × σ₂)) (H : (x : A ⊕ B) → σ → PMF (Two RA RB x × σ)) (put : σ₁ → σ₂ → σ)
    (e₁ : ∀ x a b, H (.inl x) (put a b) = (h₁ x a).map fun r => (r.1, put r.2 b))
    (e₂ : ∀ y a b, H (.inr y) (put a b) = (h₂ y b).map fun r => (r.1, put a r.2))
    (φ : α × σ → ℝ≥0∞) (ψ : Prop × σ₂ → ℝ≥0∞) (hφ : ∀ x a b, φ (x, put a b) = mean (fin x a) fun y => ψ (y, b))
    (p : Prog (A ⊕ B) (Two RA RB) α) (a b) : mean (lawWith H p (put a b)) φ = mean (lawWith h₂ (inside h₁ fin p a) b) ψ := by
  induction p generalizing a b with
  | ret x => rw [mean_lawWith_ret, hφ, inside, mean_lawWith_sample]
  | draw l k ih => rw [mean_lawWith_draw, inside, mean_lawWith_draw]; exact mean_congr _ fun _ _ => ih ..
  | ask x k ih =>
    rw [mean_lawWith_ask]
    rcases x with x | y
    · rw [e₁, mean_map, inside, mean_lawWith_draw]; exact mean_congr _ fun _ _ => ih ..
    · rw [e₂, mean_map, inside, mean_lawWith_ask]; exact mean_congr _ fun _ _ => ih ..
end
end Graupel.Keygen.Quantum.Early
