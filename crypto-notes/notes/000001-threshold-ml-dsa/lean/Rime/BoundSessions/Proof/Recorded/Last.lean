import Rime.BoundSessions.Proof.Recorded.Spec
import Rime.Proof.Recorded.Last
open Common.Hop
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (Log Notion noDraw_new noDraw_old verdict)
end Rime.BoundSessions.Recorded
noncomputable section
namespace Rime.BoundSessions.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out}
theorem countable_ora (_ : ∀ x, Countable (T.A x)) (z : Ora T) : Countable z.Ans := by
  rcases z with x | _ | _ | _
  · cases x <;> first | infer_instance | (rename_i y; cases y <;> infer_instance)
  all_goals infer_instance
instance [h : ∀ x, Countable (T.A x)] (z : Ora T) : Countable z.Ans := countable_ora h z

def fips (y : Bytes) : X T Out := call (Ora.f y)
def opening (T : Signer G) : X T ((Party G → Option G.W.identity.VK) × State T) := do
  let seed ← sample (unif (Party G → Key))
  let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
  let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
  pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, []⟩)
def ending (v : Group G → Log G → Forgery G → X T Bool) (f : Forgery G) (s : State T) : X T Bool :=
  s.description.elim (pure false) fun p => do (← (check p f.recoveryData).run).elim (pure false) fun g => v g (under s.log g.gid) f
def by' (v : Group G → Log G → Forgery G → X T Bool) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  .on Ora.law (opening T) answer (ending v)
def old (T : Signer G) (c : Win) (g : Group G) (l : Log G) (f : Forgery G) : X T Bool :=
  Rime.verdict T c fips g.pk l f.ctx f.msg f.first f.second
def new (T : Signer G) (N : Notion G) (g : Group G) (l : Log G) (f : Forgery G) : X T Bool := verdict N fips g.pk l f.ctx f.msg f.first
theorem old_eq (c : Win) : BoundSessions.game T c = by' (old T c) := rfl
theorem new_eq (N : Notion G) : game T N = by' (new T N) := rfl
theorem noDraw_H (x : Point G) : NoDraw (H (T := T) x).run := noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem noDraw_test (p : Prop) : NoDraw (test (T := T) p).run := by unfold test; split_ifs <;> trivial
theorem noDraw_check (p : Description G) (r : RecoveryData G) : NoDraw (check (T := T) p r).run :=
  noDraw_optionBind (noDraw_test _) fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind (noDraw_H _) fun _ =>
    noDraw_optionBind (noDraw_H _) fun _ => noDraw_optionBind
      (noDraw_optionForM fun _ => noDraw_optionBind (noDraw_H _) fun _ => noDraw_test _) fun _ =>
      noDraw_optionBind (noDraw_bind (noDraw_call _) fun _ => noDraw_pure _) fun _ => noDraw_pure _
variable {v v' v'' : Group G → Log G → Forgery G → X T Bool}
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
theorem fips_noDraw (y : Bytes) : NoDraw (fips (T := T) y) := noDraw_call _
theorem n_old (c : Win) (g l f) : NoDraw (old T c g l f) := noDraw_old fips_noDraw ..
theorem n_new (N : Notion G) (g l f) : NoDraw (new T N g l f) := noDraw_new fips_noDraw ..

end Rime.BoundSessions.Recorded
