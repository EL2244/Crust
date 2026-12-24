import Rime.BoundSessions.Proof.KeyGeneration.ShellOffCorr
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (CalmO calmO_bind calmO_mapM calmO_pure mapM_some)
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.Off
export Rime.Keygen.Shell.Off (Grew)
end Rime.BoundSessions.Keygen.Shell.Off
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.BoundSessions.Keygen.Shell.Off
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G}
  {i : Party G} {m : ℕ} {σ rs : Dig} {b : Box' T} {M B : Party G × Dig → Prop}
theorem mild_spill (a : BoundSessions.Run G) (e) : CalmO Mild ((zero a).spill (T := T) i e) := by
  cases a <;> cases e <;> simp only [zero, Run.spill]
  all_goals repeat' first
    | (with_reducible
      first
      | exact mild_view .. | exact calmO_pure _ | intro _ | apply calmO_bind | apply calmO_mapM)
    | ((with_reducible apply ok_H); trivial) | dsimp only
def Holds (σ rs : Dig) (b : Box' T) (m : ℕ) : BoundSessions.Run G → Prop
  | .one s x _ | .two s x .. | .four s x .. => s = σ ∧ x = rs | .three s x V .. => s = σ ∧ x = rs ∧ b.kem m = some V
theorem spill_run {a : BoundSessions.Run G} (e : Reply G) (r : Ready g m σ rs b) (h : Holds σ rs b m a) :
    ∃ b', run g C' ld (Keygen.spill i m (zero a) e).run b = (Hop.eval (reads g i) (a.spill (T := T) i e).run, b') ∧ Grew m M B b b' := by
  have c := mild_spill (T := T) (i := i) a e
  by_cases n : ∃ σ rs V V' e₁ rho sid k x y z, a = .three σ rs V V' e₁ rho sid k x ∧ e = .three y z
  swap
  · obtain ⟨b', x, y⟩ := text_grew (C' := C') (ld := ld) (i := i) (M := M) (B := B) c.noDraw r fun z hz => .inl (calm_asked _ c z hz)
    refine ⟨b', ?_, y⟩
    cases a <;> cases e <;> obtain ⟨rfl, h⟩ := h <;> first | obtain ⟨rfl, -⟩ := h | obtain rfl := h
    all_goals first | exact (n ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩).elim | exact x | refine (show _ = _ from x).trans (congrArg (·, b') ?_)
    all_goals simp only [zero, Run.spill, eval_optionBind, eval_H, eval_optionMapM, eval_view, eval_optionPure, mapM_some, Option.bind_some]
    all_goals rfl
  · obtain ⟨_, _, V, _, _, _, _, _, _, y, z, rfl, rfl⟩ := n
    obtain ⟨rfl, rfl, k⟩ := h
    obtain ⟨b', x, w⟩ := gives_mapM (C' := C') (ld := ld) (M := M) (B := B) (l := below i) (fun j => gives_dec (z j).1) b r k
    refine ⟨b', (run_wmap g C' ld _ b).trans ?_, w⟩
    rw [x, mapM_some]; rfl
end Rime.BoundSessions.Keygen.Shell.Off
