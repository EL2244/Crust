import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunCalm

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ}

def DealOnly : Fact ℕ A → Prop
  | .echoed e | .held e | .made _ _ (.echo e) | .sent _ _ (.echo e) | .got _ _ (.echo e) => ∃ s b D, e = .deal s b D
  | .obj .. => False
  | _ => True

theorem dealOnly_of_step {y : Fact ℕ A} {z : Sid ℕ A × Step} (h : stepOfFact y = some z) : DealOnly y := by
  cases y <;> first | trivial | (simp [stepOfFact] at h; done) | skip
  all_goals
    rename_i s l pay
    cases pay <;> first | trivial | skip
    rename_i e
    cases e <;> simp [stepOfFact, Pay.name] at h

theorem step_keeps {a : Act ℕ A} {σ τ : State ℕ A} (h : c.step Faults.none a σ = some τ) :
    (∀ y ∈ σ.sigs, y ∈ τ.sigs) ∧ σ.net <+: τ.net ∧ σ.procs.length ≤ τ.procs.length := by
  have hadd : ∀ pid x r, (∀ y ∈ σ.sigs, y ∈ (σ.add pid x r).sigs) ∧ σ.net <+: (σ.add pid x r).net ∧
      σ.procs.length ≤ (σ.add pid x r).procs.length := fun pid x r =>
    ⟨fun y hy => List.mem_append_right _ hy, List.prefix_append _ _, by simp [State.add]⟩
  cases a with
  | start p life =>
    simp only [Ctx.step] at h
    split_ifs at h
    all_goals (cases h; exact ⟨fun _ hy => hy, List.prefix_refl _, by simp⟩)
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h
    exact ⟨fun _ hy => hy, List.prefix_refl _, by simp⟩
  | approve pid y =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, -, -, rfl⟩ := h
    exact hadd ..
  | loc pid b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, -, r, -, rfl⟩ := h
    exact hadd ..
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, -, y, -, -, rfl⟩ := h
    exact hadd ..
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, -, -, rfl⟩ := h
    exact hadd ..
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, -, -, rfl⟩ := h
    exact ⟨fun _ hy => hy, List.prefix_refl _, by simp⟩

def InNet (σ : State ℕ A) (p q : ℕ) (m : Msg ℕ A) : Prop := ∃ (idx pid : ℕ), σ.net[idx]? = some ⟨pid, p, (q, m)⟩

def Soft (y : Fact ℕ A) : Prop := loud y = false ∨ ∃ s acks, y = .echoed (.fix s acks)

def shape1 (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) : Shape := .first (c.shapes Faults.none s [D])

theorem gate_calm {s : Sid ℕ A} {D : Stmts ℕ A} {j : ℕ} {x : Proc ℕ A} (h : CalmAt c s D j x) {st : Step}
    {vals : List (Step × List A)} {acks : Option (Acks A)} (ht : st.attemptNo = none)
    (hv : x.openedAll s (c.circ.reads s (shape1 c s D) st) = some vals)
    (ha : (st.needs = none ∧ acks = none) ∨
      (st.needs = some .fix ∧ ∃ a, acks = some a ∧ x.heldDec s .fix = some (.fix s a)))
    (hs : st ∈ c.steps s (shape1 c s D) ∨ (st = .give ∧ s.hd.kind ≠ .sign))
    (hr : c.circ.runs s (shape1 c s D) vals st = true) :
    c.gate Faults.none x s st 1 = some ⟨[D], [], acks, vals⟩ := by
  have hd : Ctx.heldDeals Faults.none x s 1 = some [D] := by
    simp [Ctx.heldDeals, Ctx.gateDeal, Ctx.gateDec, Faults.none, h.held]
  have hall : ((c.circ.reads s (shape1 c s D) st).all fun u => (x.openedAt s u).isSome) = true := by
    rw [List.all_eq_true]
    intro u hu
    clear hr hs
    revert hv
    unfold Proc.openedAll
    generalize c.circ.reads s (shape1 c s D) st = l at hu
    induction l generalizing vals with
    | nil => cases hu
    | cons a l ih =>
      intro hv
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨_, ⟨xs, hx, -⟩, rest, hrest, -⟩ := hv
      rcases List.mem_cons.1 hu with rfl | hu
      · simp [hx]
      · exact ih hu hrest
  have hp : c.pubFor Faults.none x s st 1 = some ⟨[D], [], acks, vals⟩ := by
    have hn : c.needs Faults.none s (shape1 c s D) (Ctx.gateMsg Faults.none x s) (x.openedAt s) st =
        some (0, c.circ.reads s (shape1 c s D) st) := by
      simp only [Ctx.needs, Ctx.needList, Ctx.servedBy, ht, hall, if_true, Option.map_some]
    unfold shape1 at hn hv
    simp only [Ctx.pubFor, Ctx.dealsFor, if_true, hd, Option.bind_some, show Faults.none .gateWithoutValues = false from rfl,
      show Faults.none .readShown = false from rfl, Bool.false_eq_true, if_false, hn, hv]
    rcases ha with ⟨e, rfl⟩ | ⟨e, a, rfl, hf⟩
    · rw [e]
    · rw [e]
      simp [Ctx.gateFix, Ctx.gateDec, Faults.none, hf]
  unfold Ctx.gate
  rw [hp, Option.filter_eq_some_iff]
  refine ⟨rfl, ?_⟩
  simp only [Bool.and_eq_true, Ctx.hasStep_none, decide_eq_true_eq, Ctx.runsOn, Bool.or_eq_true]
  refine ⟨⟨⟨hs, .inr hr⟩, .inr (.inl trivial)⟩, .inr ?_⟩
  simp only [Ctx.countedAll, List.zipIdx_singleton, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true, List.all_eq_true]
  intro d hd
  rw [h.pts d hd]; rfl

end JoinRun
end Gyre.Async
