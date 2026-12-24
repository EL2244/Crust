import MoulinTables.Proof.Engine.Opened.LateSteps
import Common.KeyOnly.Proof.Whole
import Common.KeyOnly.Proof.Fixed

/-! # The late world is the program over the second host -/
noncomputable section
namespace MoulinTables.Opened
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Common.Prog
open scoped ENNReal
namespace Steps
set_option linter.unusedSectionVars false
section Fixed
variable {Q Z W σ α β : Type} {R : Q → Type} {V : Z → Type} {U : W → Type} (ν : (w : W) → PMF (U w)) (γ : (z : Z) → V z)
theorem lazy_pinned (x : Prog Z V α) (f : α → Prog W U β) (T) :
    lazy ν ((x.via fun z => pure (γ z)) >>= f) T = (fixed γ x).bind fun a => lazy ν (f a) T := by
  induction x with
  | ret a => exact (PMF.pure_bind a fun a => lazy ν (f a) T).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih (γ z)
/-- A host under fixed functions, beside the private oracles. -/
def pinned (b : (c : Q) → σ → Prog Z V (R c × σ)) : (c : Q ⊕ W) → σ → Prog W U (Two R U c × σ)
  | .inl c, s => (b c s).via fun z => pure (γ z)
  | .inr w, s => (·, s) <$> call w
theorem fixed_aside (b : (c : Q) → σ → Prog Z V (R c × σ)) (x : Prog (Q ⊕ W) (Two R U) α) (s : σ) :
    fixed γ (Prod.fst <$> (aside ν x).serve b s) = lazy ν (Prod.fst <$> x.serve (pinned γ b) s) fun _ => none := by
  rw [aside, serve_map, Functor.map_map]
  generalize (fun _ => none : (w : W) → Option (U w)) = T
  induction x using Prog.induction_do generalizing s T with
  | hp a => rfl
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]
    exact congrArg l.bind (funext fun c => ih c s T)
  | hc c f ih =>
    rcases c with c | w
    · simp only [serve_seq, serve_call, keeps, pinned, bind_map_left, map_bind, fixed_bind, lazy_pinned, ih]
    · simp only [serve_seq, serve_call, keeps, pinned, bind_map_left, map_bind]
      show _ = lazy ν (.ask w _) T
      rw [lazy]
      cases T w with
      | some v => exact ih v s T
      | none =>
        simp only [serve_map, serve_sample, bind_map_left, Functor.map_map]
        exact congrArg (ν w).bind (funext fun v => ih v s _)
end Fixed

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {α : Type}
variable (X : G.Profile) (M : G.Program → G.Matching) {B : Type} {RB : B → Type} (T : Setup.Setting.Serves G S.short P) (I : Intake G)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (F : P.Dg → S.short.Fn) (g : S.long.Streams)
  (k : G.Dg → G.Sets → G.Stream) (γ : (z : G.Hash) → Hash.Ans G z) (A : Caller S P B RB α)
theorem upper_eq (u f n) : Prod.fst <$> (Prod.fst <$> A.serve (both X M T I opens Z F g) (u, f)).serve (pinned γ (lateCode X k)) n =
    (·.1.1) <$> (A.serve (counter T X I M opens Z F g) u).serve (upper X M k γ) (f, n) := by
  let h : (c : Ask S P ⊕ Own Y P) → G.Func → Prog (Core S P ⊕ Own Y P) (Two Core.Ans Own.Ans) (Two Ask.Ans Own.Ans c × G.Func) := fun
    | .inl a, f => (office X M a f).via fun l => call (R := Two Core.Ans Own.Ans) (.inl l)
    | .inr z, f => (·, f) <$> call (R := Two Core.Ans Own.Ans) (.inr z)
  have a : Prod.fst <$> A.serve (both X M T I opens Z F g) (u, f) = (·.1.1) <$> (A.serve (counter T X I M opens Z F g) u).serve h f := by
    rw [serve_serve_pair, Functor.map_map]; rfl
  have b : (fun x (w : G.Func × Notes S P) => (fun r => (r.1.1, r.1.2, r.2)) <$> (h x w.1).serve (pinned γ (lateCode X k)) w.2) = upper X M k γ := by
    funext x w
    rcases x with x | x
    · simp only [h, upper, serve_via, serve_call, pinned, via_serve]; rfl
    · simp only [h, upper, serve_map, serve_call, pinned, Functor.map_map]
  rw [a, serve_map, serve_serve_pair _ _ (A.serve _ u), b, Functor.map_map, Functor.map_map]
theorem lower_eq (u f n) : Prod.fst <$> (Prod.fst <$> A.serve (host T X I M opens Z F g) (u, n)).serve
      (pinned γ fun c f => (showing k c).serve (act X M) f) f =
    (·.1.1) <$> (A.serve (counter T X I M opens Z F g) u).serve (lower X M k γ) (f, n) := by
  let h : (c : Ask S P ⊕ Own Y P) → Notes S P → Prog (Late G ⊕ Own Y P) (Two Late.Ans Own.Ans) (Two Ask.Ans Own.Ans c × Notes S P) := fun
    | .inl a, n => (binder X a n).via fun l => call (R := Two Late.Ans Own.Ans) (.inl l)
    | .inr z, n => (·, n) <$> call (R := Two Late.Ans Own.Ans) (.inr z)
  have a : Prod.fst <$> A.serve (host T X I M opens Z F g) (u, n) = (·.1.1) <$> (A.serve (counter T X I M opens Z F g) u).serve h n := by
    rw [serve_serve_pair, Functor.map_map]; rfl
  have b := serve_abs Prod.swap (h := fun x (w : Notes S P × G.Func) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (h x w.1).serve (pinned γ fun c f => (showing k c).serve (act X M) f) w.2) (h' := lower X M k γ) (fun x w => by
    rcases x with x | x
    · simp only [h, lower, serve_via, serve_call, pinned, via_serve, Functor.map_map]; rfl
    · simp only [h, lower, serve_map, serve_call, pinned, Functor.map_map, Prod.swap]) (A.serve (counter T X I M opens Z F g) u) (n, f)
  rw [a, serve_map, serve_serve_pair _ _ (A.serve _ u), show (f, n) = Prod.swap (n, f) from rfl, ← b]
  simp only [Functor.map_map]
theorem first_inv (t : G.Dg → G.Stream) : Inv k ((opening t, {}) : Pair S P) :=
  ⟨⟨rfl, fun _ _ _ => rfl⟩, fun _ _ _ u => u.elim (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, _, h⟩ => nomatch h), fun _ h => absurd rfl h⟩
theorem fixed_same (u t) : fixed γ (Prod.fst <$> (aside Own.law (Prod.fst <$> A.serve (both X M T I opens Z F g) (u, opening t))).serve (lateCode X k) {}) =
    fixed γ (Prod.fst <$> ((aside Own.law (Prod.fst <$> A.serve (host T X I M opens Z F g) (u, {}))).via (showing k)).serve (act X M) (opening t)) := by
  have := (Alike.serve (fun c u t j => counter_alike X M k γ I T opens Z F g c u j) A u (first_inv k t)).1
  rw [serve_via, fixed_aside, fixed_aside, upper_eq, lower_eq, show ((opening t, {}) : Pair S P) = abs k (opening t, {}) from rfl, ← this, Functor.map_map]
  rfl
theorem func_law (x : Prog G.Both (Both.Ans G) α) :
    (func X M).law x = (unif (G.Dg → G.Stream)).bind fun t => G.oracle.law (Prod.fst <$> x.serve (act X M) (opening t)) := by
  simp only [Env.law_serve]
  rw [Env.law, MoulinCores.Run.Enters.answer_eq]
  exact PMF.bind_bind ..
instance (z : G.Hash) : Countable (Hash.Ans G z) := by cases z <;> exact Finite.to_countable
theorem law_le {x y : Prog G.Hash (Hash.Ans G) Prop} (h : ∀ γ, fixed γ x = fixed γ y) : G.oracle.law x True ≤ G.oracle.law y True := by
  have z (γ : (z : G.Hash) → Hash.Ans G z) : fixed γ (pure False : Prog G.Hash (Hash.Ans G) Prop) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy (Hash.law G) (pure False : Prog G.Hash (Hash.Ans G) Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have := Common.KeyOnly.Whole.lift (Hash.law G) x y (pure False) (pure False) 1 0 fun γ => by simp [z, h]
  simpa [z', oracle, Env.law_random] using this
end Steps
open Steps

theorem lateForm : LateForm := by
  intro G _ Y S P T X M I B RB opens Z A
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, mean_bind]
  refine mean_mono _ fun k _ => ?_
  simp only [whole, opened, serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, Env.law_sample_seq]
  rw [← mean_ind_true, mean_bind, mean_bind]
  refine mean_mono _ fun u hu => ?_
  have e : u.2.2 = (u.2.2.1, {}) := by
    obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    rw [(PMF.mem_support_pure_iff ..).1 hu]
  rw [func_law, mean_bind, mean_bind]
  refine mean_mono _ fun t _ => ?_
  rw [mean_ind_true, mean_ind_true, e]
  exact law_le fun γ => fixed_same X M T I opens Z u.1 u.2.1 k γ A _ t

end MoulinTables.Opened
