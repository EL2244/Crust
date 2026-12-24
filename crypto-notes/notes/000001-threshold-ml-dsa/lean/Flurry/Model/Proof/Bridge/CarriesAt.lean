import Flurry.Model.Proof.Bridge.Lives
import Common.Tools.Coupled
/-! # The wrapper's calls as calls of the game, and runs that are coupled until a bad state -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function
variable {W : Scene}

/-- The calls of the wrapper, as calls of the game: a vouch asks the game's Vouch. -/
def upCall : (x : Call W.G ⊕ ℕ) → Prog (Call W.G) Call.Reply (Up W x)
  | .inl x => call x
  | .inr κ => (fun r : Option Unit => r.map fun _ => some []) <$> call (Call.vouch κ)
/-- The lifted attacker's run before it hands in its output. -/
def liftRun (lh : Dig) {w : ℕ} (ℬ : Attacker W w) (rho : Rho) (A : Mat) : Prog (Call W.G) Call.Reply (Claimed w × Notes) :=
  ((ℬ rho A).serve (fun x => (sim lh x).run) ⟨0, fun _ => none⟩).via upCall
theorem lift_eq (lh : Dig) {w : ℕ} (ℬ : Attacker W w) (rho : Rho) (A : Mat) :
    lift lh ℬ rho A = (fun c => (⟨toVouch W c.1.head, c.1.pk, c.1.msg, c.1.m, c.1.few, c.1.sig⟩ : Strong.Many W.G w)) <$>
      liftRun lh ℬ rho A := by
  unfold lift liftRun
  rw [← bind_pure_comp]
  congr 1

/-- The wrapper's calls, answered by the game's steps, are the game below the wrapper. -/
theorem under_eq (lh : Dig) (a : Rho × Mat) (o : GameTables W) (q : Call W.G ⊕ ℕ) (t : Mem W.G × Secrets W.G) :
    fixed o ((upCall q).serve (fun x => (step (real a.2) a.1 a.2 x).run) t) = fixed o (under lh a noted q t) := by
  rcases q with x | κ
  · simp only [upCall, Common.serve_call]; rfl
  · simp only [upCall, Common.serve_map, Common.serve_call, under, step]
    obtain ⟨m, s⟩ := t
    simp only [Flurry.act_run_bind, Flurry.mem_run, Flurry.need_run, Flurry.test_run, Flurry.put_run, Flurry.up_run]
    cases hk : m.keys κ with
    | none => simp [hk]
    | some k =>
      cases hd : k.done with
      | none => simp [hk, hd]
      | some d =>
        by_cases hc : k.made = true ∧ k.checked = true
        · simp [hk, hd, hc, noted]
        · simp [hk, hd, hc]

section RunBad
variable {Q σ τ α β : Type} {R : Q → Type} {h1 : (x : Q) → σ → PMF (R x × σ)} {h2 : (x : Q) → τ → PMF (R x × τ)}
  {Bad : σ → Prop}

/-- From a bad state that stays bad, the first run is related to any second one. -/
theorem coupled_bad_any (stays : ∀ x s, Bad s → ∀ r ∈ (h1 x s).support, Bad r.2) {Rel : α × σ → β × τ → Prop}
    (hR : ∀ r r', Bad r.2 → Rel r r') (p : Prog Q R α) (p' : Prog Q R β) (s : σ) (t : τ) (hs : Bad s) :
    Coupled Rel 1 0 (lawWith h1 p s) (lawWith h2 p' t) := fun F F' _ hF => by
  rw [one_mul, add_zero]
  have bad : ∀ a ∈ (lawWith h1 p s).support, Bad a.2 := fun a ha => lawWith_inv (Inv := Bad) stays p hs a ha
  calc mean (lawWith h1 p s) F = mean (lawWith h2 p' t) (fun _ => mean (lawWith h1 p s) F) := (mean_const _ _).symm
    _ ≤ mean (lawWith h2 p' t) F' :=
      mean_mono _ fun b _ => mean_le _ fun a ha => hF a b (hR a b (bad a ha))

/-- Two hosts whose steps are coupled until the first host's state turns bad, which it then stays: the runs are coupled
in the same way. -/
theorem coupled_run_bad {Inv : σ → τ → Prop} (stays : ∀ x s, Bad s → ∀ r ∈ (h1 x s).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) 1 0 (h1 x s) (h2 x t))
    (p : Prog Q R α) (s : σ) (t : τ) (hs : Inv s t) :
    Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) 1 0 (lawWith h1 p s) (lawWith h2 p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw q k ih =>
    have := (Coupled.refl q).bind (Rel₂ := fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2))
      (f := fun b => lawWith h1 (k b) s) (f' := fun b => lawWith h2 (k b) t) fun b b' e => by subst e; exact ih b s t hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (hh x s t hs).bind (Rel₂ := fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2))
      (f := fun r => lawWith h1 (k r.1) r.2) (f' := fun r => lawWith h2 (k r.1) r.2) fun r r' e => by
        rcases e with b | ⟨e1, e2⟩
        · exact coupled_bad_any stays (fun _ _ hb => .inl hb) _ _ _ _ b
        · rw [e1]; exact ih r'.1 r.2 r'.2 e2
    simpa [lawWith] using this
end RunBad

end Flurry.Model.Bridge
