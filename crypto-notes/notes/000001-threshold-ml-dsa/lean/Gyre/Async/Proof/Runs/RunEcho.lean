import Gyre.Async.Proof.Runs.RunDecide

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

def echoFacts (s : Sid ℕ A) (j : ℕ) (e : Entry ℕ A) : List (Fact ℕ A) := .echoed e :: toAll s j fun _ => .echo e

theorem echo_one {σ : State ℕ A} {pid : ℕ} {x : Proc ℕ A} {s : Sid ℕ A} {j : ℕ} {kd : Dec} {e : Entry ℕ A}
    (hx : σ.running pid = some x) (hlive : ∃ sh, c.live x s = some (j, sh)) (hlog : (x.lg s).decision s kd = some e)
    (hmsg : ∀ s' j' m, e ≠ .msg s' j' m) (hnone : ∀ e', Fact.echoed e' ∈ x.mem → e'.dec ≠ some (s, kd))
    (hluck : ∀ s' b sts, e = .deal s' b sts → ∀ d ∈ Ctx.counted Faults.none s' b sts, ¬ c.Lucky s' d.1 d.2) :
    ∃ σ', c.step Faults.none (.loc pid (.echo s kd)) σ = some σ' ∧
      σ'.running pid = some (addMem (echoFacts s j e) x) ∧ (∀ pid', pid' ≠ pid → σ'.running pid' = σ.running pid') ∧
      σ'.sigs = σ.sigs ∧ σ'.procs.length = σ.procs.length ∧ σ.net <+: σ'.net ∧ (c.NoLuck σ → c.NoLuck σ') := by
  obtain ⟨sh, hl⟩ := hlive
  have hact := act_echo (c := c) (au := c.auth σ) hl hlog hmsg hnone
  refine ⟨_, step_loc hx hact, by rw [running_add_self hx]; rfl, fun pid' h => running_add_other h,
    by simp [State.add], by simp [State.add], by simp [State.add], fun hL => noLuck_add_deal hx hL fun y hy => ?_⟩
  simp only [List.mem_cons, toAll, List.mem_map] at hy
  rcases hy with rfl | ⟨l', _, rfl⟩
  · exact .inr ⟨e, rfl, hluck⟩
  · left; split <;> rfl

end JoinRun
end Gyre.Async
