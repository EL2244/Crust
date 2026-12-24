import Rime.Mldsa87.Model.StampedSigning
import Rime.Proof.Recorded.Base
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Stamped
open Classical Finset Function Shared.Games Common Rime.Recorded
section
variable {G : Setting} {T : Signer G} {Z : Type} {V : Z → Type} {hash : Bytes → Prog Z V Out}
theorem countable_ora (_ : ∀ x, Countable (T.A x)) (z : Ora T) : Countable z.Ans := by
  rcases z with x | _ | _ | _
  · cases x <;> first | infer_instance | (rename_i y; cases y <;> infer_instance)
  all_goals infer_instance
theorem noDraw_pointOf (h : ∀ y, NoDraw (hash y)) (k msg y) : NoDraw (pointOf hash k msg y) := by
  have r (s) : NoDraw (recompute hash k msg s) :=
    noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _
  unfold pointOf
  cases Strong.sigDecode y with
  | none => exact noDraw_pure _
  | some s => exact noDraw_bind (noDraw_bind (r s) fun _ => noDraw_bind (h _) fun _ => noDraw_pure _) fun _ =>
      noDraw_bind (r s) fun _ => noDraw_pure _
def fips' (y : Bytes) : X T Out := call (Ora.f y)
def opening (T : Signer G) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let seed ← sample (unif (Party G → Key))
  let xi ← each G.n fun i => if Honest i then (Mldsa87.H (T := T) (.identity (seed i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, []⟩)
abbrev Verdict (T : Signer G) := Group G → List (Party G × Note G) → Forgery G → X T Bool
def ending (v : Verdict T) (f : Forgery G) (s : State T) : X T Bool :=
  s.description.elim (pure false) fun p => do (← (check p f.recoveryData).run).elim (pure false) fun g => v g (under s.log g.gid) f
def judged (v : Verdict T) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  .on Ora.law (opening T) answer (ending v)
theorem noDraw_H (x : Mldsa87.Point G) : NoDraw (Mldsa87.H (T := T) x).run := noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem noDraw_test (p : Prop) : NoDraw (test (T := T) p).run := by unfold test; split_ifs <;> trivial
theorem noDraw_check (p : Description G) (r : RecoveryData G) : NoDraw (check (T := T) p r).run :=
  noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind (noDraw_H _) fun _ =>
    noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind
      (noDraw_optionForM fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_test _) fun _ =>
      noDraw_optionBind (noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ => noDraw_pure _
variable {v v' : Verdict T}
theorem noDraw_ending (h : ∀ g l f, NoDraw (v g l f)) (f s) : NoDraw (ending v f s) := by
  unfold ending
  cases s.description with
  | none => exact noDraw_pure _
  | some p => exact noDraw_bind (noDraw_check ..) fun | none => noDraw_pure _ | some _ => h ..
theorem eval_ending (τ : (z : Ora T) → z.Ans) {f s} : Hop.eval τ (ending v f s) = true ↔
    ∃ p ∈ s.description, ∃ g ∈ Hop.eval τ (check p f.recoveryData).run, Hop.eval τ (v g (under s.log g.gid) f) = true := by
  unfold ending
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim, eval_bind, Option.mem_def, Option.some.injEq, exists_eq_left']
    cases Hop.eval τ (check p f.recoveryData).run <;> simp
theorem judged_le (c : ∀ x, Countable (T.A x)) (n : ∀ g l f, NoDraw (v g l f)) (n' : ∀ g l f, NoDraw (v' g l f))
    (h : ∀ τ g l f, Hop.eval τ (v g l f) = true → Hop.eval τ (v' g l f) = true) (A : Attacker T) :
    (judged v).chance A ≤ (judged v').chance A :=
  have := countable_ora c
  last_le₂ _ (fun _ _ => True) (fun _ => ends_any _) (fun _ _ _ _ => ends_any _) (noDraw_ending n) (noDraw_ending n')
    (fun τ _ _ _ e => let ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e; (eval_ending τ).2 ⟨p, hp, g, hg, h τ _ _ _ e⟩) A
theorem stamp_split {ctx : Bytes} (h : 66 ≤ ctx.length) : ∃ stamp : B 66, stamp.bytes ++ ctx.drop 66 = ctx := by
  refine ⟨fun i => ctx[i.val]'(by omega), ?_⟩
  conv_rhs => rw [← List.take_append_drop 66 ctx]
  congr 1
  exact List.ext_getElem (by simp [B.bytes]; omega) fun i _ _ => by
    simp only [B.bytes, List.getElem_ofFn, List.getElem_take]
end
instance {ρ : Row} {W : World ρ.n} (x : (signer ρ W).P) : Countable ((signer ρ W).A x) := by cases x <;> infer_instance
theorem order : Order := fun ρ W A => by
  have n (y : Bytes) : NoDraw (fips' (T := signer ρ W) y) := noDraw_call _
  refine judged_le (T := signer ρ W) (fun _ => inferInstance)
    (v := fun g l f => do
      let x ← pointOf fips' g.pk (format f.ctx f.msg) f.first
      pure (decide (66 ≤ f.ctx.length ∧ f.ctx.length < 256 ∧ x.isSome ∧ ¬ Answered l (f.ctx.drop 66) f.msg)))
    (v' := fun g l f => verdict (signer ρ W) .released fips' g.pk l f.ctx f.msg f.first f.second)
    (fun _ _ _ => noDraw_bind (noDraw_pointOf n ..) fun _ => noDraw_pure _)
    (fun _ _ _ => noDraw_bind (noDraw_pointOf n ..) fun _ => noDraw_bind (noDraw_pointOf n ..) fun _ => noDraw_pure _)
    (fun τ g l f e => ?_) A
  simp only [verdict, eval_bind, eval_pure, decide_eq_true_eq] at e ⊢
  obtain ⟨a, b, c, d⟩ := e
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨stamp, s⟩ := stamp_split a
  exact ⟨b, x, hx, fun ⟨S, ct, _, ⟨j, m⟩, _⟩ => d ⟨j, S, ct, stamp, s.symm ▸ m⟩⟩
end Rime.Mldsa87.Stamped
