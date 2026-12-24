import Shared.Games.Base.Mean
import Moulin.Proof.Lines.Chain.OneBase
import Moulin.Proof.Lines.Chain.Spec
open Common.Hop
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.OneKey
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable {α β γ σ τ Z Z₀ Q' : Type} {V : Z → Type} {V₀ : Z₀ → Type} {R' : Q' → Type}

theorem fixed_sample' (g : (z : Z) → V z) (p : PMF β) : fixed g (sample p : Prog Z V β) = p := PMF.bind_pure p
theorem avg_le_maps {p : PMF γ} (ψ : γ → β × σ) (ψ' : γ → β × τ) {Rel : σ → τ → Prop} {F : β × σ → ℝ≥0∞}
    {F' : β × τ → ℝ≥0∞} (hF : ∀ r s t, Rel s t → F (r, s) ≤ F' (r, t))
    (h : ∀ a ∈ p.support, (ψ a).1 = (ψ' a).1 ∧ Rel (ψ a).2 (ψ' a).2) : avg (p.map ψ) F ≤ avg (p.map ψ') F' := by
  rw [avg_map, avg_map]
  refine avg_le_avg fun a ha => ?_
  exact (hF (ψ a).1 _ _ (h a ha).2).trans (le_of_eq (congrArg (fun b => F' (b, (ψ' a).2)) (h a ha).1))
theorem fixed_below_ask (G : (z : Z₀ ⊕ Z) → Two V₀ V z) (hb : (x : Q') → τ → Prog Z V (R' x × τ)) (c : Q') (f : R' c → β)
    (m : τ) : fixed G ((Prog.ask (.inl c) fun v => .ret (f v) : Prog (Q' ⊕ Z₀) (Two R' V₀) β).serve (under V₀ hb) m) =
      (fixed (fun z => G (.inr z)) (hb c m)).map fun r => (f r.1, r.2) :=
  (fixed_map G (fun r : R' c × τ => (f r.1, r.2)) (second (hb c m))).trans (congrArg _ (fixed_second' ..))
theorem fixed_or (g : (z : Z) → V z) (M : Prog Z V Bool) (c : Prop) [Decidable c] :
    fixed g (M >>= fun b => pure (b || decide c)) true = if c then 1 else fixed g M true := by
  rw [fixed_bind, bind_true]
  split_ifs with hc
  · simp only [hc, decide_true, Bool.or_true, fixed_pure, PMF.pure_apply, if_true, avg_const]
  · rw [← avg_true]
    exact congrArg _ (funext fun b => by cases b <;> simp [hc, fixed_pure, indB])

def forged (o : Output) (l : List KeyState) : X Bool := match o.forgery with
  | some (κ, m, σ) => match l[κ]? with
    | some { live := some (pk, _), tries := t, .. } => forges (fun y => call (Ora.h y)) pk t.mus m σ
    | _ => pure false
  | none => pure false
def Guessed (o : Output) (l : List KeyState) : Prop := ∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2
theorem verdict_eq (o : Output) (l : List KeyState) : verdict o l = forged o l >>= fun b => pure (b || decide (Guessed o l)) := by
  obtain ⟨_ | ⟨κ, m, σ⟩, gs⟩ := o
  · simp only [verdict, forged, Guessed]; congr!; exact decide_eq_decide.2 Iff.rfl
  rcases hk : l[κ]? with _ | ⟨cls, s, runs, shown, _ | ⟨pk, T⟩, t⟩ <;> simp only [verdict, forged, Guessed, hk] <;> congr! <;> exact decide_eq_decide.2 Iff.rfl
theorem fixed_verdict (g : (z : Ora) → z.Ans) (o : Output) (l : List KeyState) :
    fixed g (verdict o l) true = if Guessed o l then 1 else fixed g (forged o l) true := by rw [verdict_eq, fixed_or]
theorem verdict_dead (g : (z : Ora) → z.Ans) (o : Output) {k : KeyState} (h : k.live = none) :
    fixed g (verdict o [k]) true = 0 := by
  obtain ⟨cls, s, runs, shown, _, t⟩ := k
  subst h
  rw [fixed_verdict, if_neg]
  · obtain ⟨_ | ⟨_ | κ, m, σ⟩, gs⟩ := o <;> simp [forged, fixed_pure]
  · rintro ⟨⟨_ | j, _⟩, -, k, hk, x, hx, -⟩
    · obtain rfl : _ = k := by simpa using hk
      exact Option.not_mem_none _ hx
    · simp at hk
theorem verdict_nil (g : (z : Ora) → z.Ans) (o : Output) : fixed g (verdict o []) true = 0 := by
  rw [fixed_verdict, if_neg (by simp [Guessed])]
  obtain ⟨_ | ⟨κ, m, σ⟩, gs⟩ := o <;> simp [forged, fixed_pure]
theorem verdict_shown (o : Output) (k : KeyState) (sh : Option (Quotient × Vec 6 Fp)) :
    verdict o [{ k with shown := sh }] = verdict o [k] := by
  have e : Guessed o [{ k with shown := sh }] ↔ Guessed o [k] :=
    exists_congr fun ⟨j, _⟩ => and_congr_right fun _ => by cases j <;> simp
  obtain ⟨cls, s, runs, shown, live, t⟩ := k
  rw [verdict_eq, verdict_eq, decide_eq_decide.2 e]
  obtain ⟨_ | ⟨_ | κ, m, σ⟩, gs⟩ := o <;> rcases live with _ | ⟨pk, T⟩ <;> rfl

variable (C : Caps)
theorem step_like {x : Step} (hx : x ≠ .publish) (k : KeyState) (sh : Option (Quotient × Vec 6 Fp)) :
    step C x { k with shown := sh } =
      Option.map (fun r => (r.1, { k with shown := sh, runs := r.2.runs, tries := r.2.tries })) <$> step C x k := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  cases x with
  | publish => exact (hx rfl).elim
  | mask j rid => simp only [step]; split_ifs <;> rfl
  | seed j =>
    simp only [step]
    rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
  | sums j =>
    simp only [step]
    rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
  | use u =>
    rcases live with _ | ⟨pk, T⟩
    · rfl
    · simp only [step, Functor.map_map]
      congr 1; funext r; cases r <;> rfl
theorem moves_like {Q : Type} {R : Q → Type} (ω₀ : Option Omega) (x : Step) (k k' : KeyState) (e : k'.runs = k.runs)
    (e' : k'.live = k.live) : (moves C ω₀ x k' : Prog Q R _) =
      Option.map (fun r => (r.1, { k' with runs := r.2.runs })) <$> moves C ω₀ x k := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  obtain ⟨cls', s', _, shown', _, tries'⟩ := k'
  dsimp only at e e'
  subst e e'
  cases x with
  | publish => rfl
  | use u => rfl
  | mask j rid => simp only [moves]; split_ifs <;> rfl
  | seed j =>
    simp only [moves]
    rcases List.lookup j _ with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · simp only [Functor.map_map]; rfl
    · rfl
  | sums j =>
    simp only [moves]
    rcases List.lookup j _ with _ | ⟨rid, D, _ | ω, _ | Xi⟩ <;> rfl
end Moulin.Proof.Lines.OneKey
