import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunTrue
noncomputable section
namespace Gyre.Async
namespace JoinRun.Kg
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
def Nice : Act ℕ A → Prop
  | .approve _ (.committee r) => (r.n, r.f, r.t) = (4, 1, 3)
  | .loc _ (.deal (.deal s _ ks _)) => ks = constKeys s 0
  | .loc _ (.arith (.mulSend ..)) | .loc _ (.arith (.proofEcho ..)) => False
  | .inject _ _ (.frame ⟨_, _, _, _, _, .proofEcho ..⟩) => False
  | _ => True
def Steps (c : Ctx K A ℕ) (F : Faults) : State ℕ A → State ℕ A → Prop :=
  Relation.ReflTransGen fun a b => ∃ act, Nice act ∧ c.step F act a = some b
variable {c : Ctx K A ℕ} {F : Faults} {σ σ' σ'' : State ℕ A}
theorem Steps.act {a : Act ℕ A} (h : c.step F a σ = some σ') (hn : Nice a := by first | trivial | assumption) :
    Steps c F σ σ' := Relation.ReflTransGen.single ⟨a, hn, h⟩
theorem Steps.trans (h : Steps c F σ σ') (h' : Steps c F σ' σ'') : Steps c F σ σ'' := Relation.ReflTransGen.trans h h'
theorem Steps.old (h : Steps c F σ σ') : JoinRun.Steps c F σ σ' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact h.elim fun a h => ih.trans (JoinRun.Steps.act h.2)
def Has0 (σ : State ℕ A) (y : Fact ℕ A) : Prop := ∃ x ∈ σ.procs, x.party = 0 ∧ y ∈ x.mem
theorem Has0.after {y : Fact ℕ A} (h : Steps c .none σ σ') (hy : Has0 σ y) : Has0 σ' y := by
  induction h with
  | refl => exact hy
  | tail _ h ih =>
    obtain ⟨a, -, h⟩ := h
    obtain ⟨x, hx, hp, hy⟩ := ih
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨x', hx', hl⟩ := Basic.step_later h hn
    exact ⟨x', List.mem_of_getElem? hx', hl.party.trans hp, hl.mem y hy⟩
end JoinRun.Kg
end Gyre.Async
