import Quantum.Lift.Proof.Layers
import Common.OracleGames.Proof.RelayComp
/-! # Oracles whose values are computed from disjoint blocks of cells -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Function
variable {Z Z' Z₀ α β σ : Type} {V : Z → Type} {V' : Z' → Type} {V₀ : Z₀ → Type}

theorem noDraw_of_plain {o : Z → Bool} {f : Prog Z V β} {j : ℕ} (h : Law.Plain o f j) : NoDraw f := by
  induction f generalizing j with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h.2.2 r)
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
theorem lazy_congr {o : Z → Bool} {f : Prog Z V β} {j : ℕ} (h : Law.Plain o f j) {T T' : Tab V} (e : ∀ z, o z → T z = T' z) :
    lazy ν f T = lazy ν f T' := by
  induction f generalizing j T T' with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih =>
    cases hx : T x with
    | some v => rw [lazy_ask_some k hx, lazy_ask_some k ((e x h.1).symm.trans hx)]; exact ih v (h.2.2 v) e
    | none =>
      rw [lazy_ask_none k hx, lazy_ask_none k ((e x h.1).symm.trans hx)]
      refine congrArg _ (funext fun v => ih v (h.2.2 v) fun z hz => ?_)
      by_cases c : z = x
      · subst c; simp
      · simp [update_of_ne c, e z hz]
theorem lazyT_off {o : Z → Bool} {f : Prog Z V β} {j : ℕ} (h : Law.Plain o f j) {T : Tab V} {r}
    (hr : r ∈ (lazyT ν f T).support) {z : Z} (hz : ¬ o z) : r.2 z = T z := by
  induction f generalizing j T with
  | ret a => rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; rw [hr]
  | draw p k ih => exact h.elim
  | ask x k ih =>
    cases hx : T x with
    | some v => rw [lazyT_ask_some k hx] at hr; exact ih v (h.2.2 v) hr
    | none =>
      rw [lazyT_ask_none k hx, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hr⟩ := hr
      rw [ih v (h.2.2 v) hr, update_of_ne fun c : z = x => hz (c ▸ h.1)]
/-- If the value at x is computed from the cells of its own block and has the distribution ν x, then the computed oracle
is a random oracle. -/
theorem blocks (blk : Z' → Z → Bool) (apart : ∀ c x x', blk c x → blk c x' → x = x') (r : (x : Z) → Prog Z' V' (V x)) (j : ℕ)
    (plain : ∀ x, Law.Plain (blk · x) (r x) j) (law : ∀ x, lazy ν' (r x) (fun _ => none) = ν x) (p : Prog Z V α) :
    lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none := by
  suffices all : ∀ (T : Tab V) (T' : Tab V'), (∀ x, T x = none → ∀ c, blk c x → T' c = none) →
      (∀ x v, T x = some v → lazyT ν' (r x) T' = .pure (v, T')) → lazy ν' (p.via r) T' = lazy ν p T from
    all _ _ (fun _ _ _ _ => rfl) fun _ _ e => by cases e
  induction p with
  | ret a => exact fun _ _ _ _ => rfl
  | draw q k ih => exact fun T T' a b => congrArg q.bind (funext fun y => ih y T T' a b)
  | ask x k ih =>
    intro T T' free set
    refine (lazy_bind (r x) (fun v => (k v).via r) T').trans ?_
    cases hx : T x with
    | some v => rw [set x v hx, PMF.pure_bind, lazy_ask_some k hx]; exact ih v T T' free set
    | none =>
      rw [lazy_ask_none k hx, ← law x, ← lazy_congr (plain x) (T := T') fun c hc => free x hx c hc, lazy_eq_map, PMF.bind_map]
      refine bind_congr_on fun y hy => ih y.1 _ y.2 (fun x' e c hc => ?_) fun x' v e => ?_
      · have ne : x' ≠ x := fun c => by subst c; simp at e
        rw [update_of_ne ne] at e
        rw [lazyT_off (plain x) hy fun u => ne (apart c x' x hc u)]
        exact free x' e c hc
      · by_cases c : x' = x
        · subst c
          obtain rfl : y.1 = v := by simpa using e
          exact again (noDraw_of_plain (plain x')) hy (Ext.refl _)
        · rw [update_of_ne c] at e
          exact again (r := (v, T')) (noDraw_of_plain (plain x')) (by rw [set x' v e]; simp) (grows _ _ y hy)
variable {ν₀ : (z : Z₀) → PMF (V₀ z)}
/-- A program on the first family, read as a program on both. -/
abbrev left (p : Prog Z₀ V₀ α) : Prog (Z₀ ⊕ Z) (Two V₀ V) α := p.via fun z => call (R := Two V₀ V) (.inl z)
theorem lazy_left (p : Prog Z₀ V₀ α) (T₀ : Tab V₀) (T : Tab V) :
    lazy (laws ν₀ ν) (left p) (Common.beside T₀ T) = lazy ν₀ p T₀ := by
  induction p generalizing T₀ with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T₀)
  | ask z k ih =>
    cases hz : T₀ z with
    | some v => rw [lazy_ask_some k hz, ← ih]; exact lazy_ask_some (ν := laws ν₀ ν) (z := Sum.inl z) _ hz
    | none =>
      rw [lazy_ask_none k hz]
      refine (lazy_ask_none (ν := laws ν₀ ν) (z := Sum.inl z) _ hz).trans (congrArg _ (funext fun v => ?_))
      rw [← ih, ← @beside_left _ _ _ _ (_)]; rfl
/-- Private oracles beside random oracles are one family of random oracles. -/
theorem lazy_aside (p : Prog (Z₀ ⊕ Z) (Two V₀ V) α) (K : α → Prog Z₀ V₀ β) (T₀ : Tab V₀) (T : Tab V) :
    lazy ν₀ (low ν p T >>= K) T₀ = lazy (laws ν₀ ν) (p >>= fun a => left (K a)) (Common.beside T₀ T) := by
  induction p generalizing T₀ T with
  | ret a => exact (lazy_left (K a) T₀ T).symm
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T₀ T)
  | ask z k ih =>
    rcases z with z | z
    · rw [low_left]
      cases hz : T₀ z with
      | some v =>
        exact ((lazy_ask_some _ hz).trans (ih v T₀ T)).trans (lazy_ask_some (ν := laws ν₀ ν) (z := Sum.inl z) _ hz).symm
      | none =>
        refine ((lazy_ask_none _ hz).trans (congrArg _ (funext fun v => ?_))).trans
          (lazy_ask_none (ν := laws ν₀ ν) (z := Sum.inl z) _ hz).symm
        rw [@beside_left _ _ _ _ (_)]; exact ih v _ T
    · cases hz : T z with
      | some v => rw [low_some ν k hz]; exact (ih v T₀ T).trans (lazy_ask_some (ν := laws ν₀ ν) (z := Sum.inr z) (T := Common.beside T₀ T) (fun r => k r >>= fun a => left (K a)) hz).symm
      | none =>
        rw [low_none ν k hz]
        refine Eq.trans (congrArg (ν z).bind (funext fun v => ?_)) (lazy_ask_none (ν := laws ν₀ ν) (z := Sum.inr z) _ hz).symm
        rw [@beside_right _ _ _ _ (_)]; exact ih v T₀ _
theorem serve_via (r : σ → (x : Z) → Prog Z' V' (V x)) (p : Prog Z V α) (s : σ) :
    p.serve (fun x s => (·, s) <$> r s x) s = (·, s) <$> p.via (r s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    refine (Law.map_bind _ _ _).trans (Eq.trans (congrArg (r s x).bind (funext ih)) ?_)
    exact (Law.bind_assoc (r s x) _ _).symm
end Quantum.Lifting
