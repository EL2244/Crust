import Nunatak.Engine.Statement.Bound
import Common.Tools.Law
/-! # What one step of the engine does to its state

Each ask of the engine changes its state by a few operations: slips of given kinds, names, keys, runs replaced or added. This
file collects what the operations keep, and shows, for every ask and on every path of the step (any answers of the hook),
that the slips only grow at their end and that the runs grow only at a start or a join. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine

section Leaves
variable {Q α β : Type} {R : Q → Type}
theorem leaves_bind_with {P : β → Prop} {P' : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P' p)
    (hf : ∀ a, P' a → Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_bind_of {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind_with (P' := fun _ => True) (leaves_true p) fun a _ => hf a
theorem leaves_pure_of {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_map_of {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := by
  rw [map_eq_bind_pure_comp]; exact leaves_bind_of fun a => h a
end Leaves

section Ops
variable {F : Field₂} {M : EtaMac} (z : RState F M)
@[simp] theorem slip_slips (k : SlipKind) (b : Prop) : (z.slip k b).slips = if b then z.slips ++ [k] else z.slips := by
  unfold RState.slip; split_ifs <;> rfl
theorem mem_slip_slips {k' : SlipKind} (k : SlipKind) (b : Prop) : k' ∈ (z.slip k b).slips ↔ k' ∈ z.slips ∨ (b ∧ k' = k) := by
  unfold RState.slip; split_ifs with hb <;> simp [hb]
@[simp] theorem slip_runs (k : SlipKind) (b : Prop) : (z.slip k b).runs = z.runs := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem slip_names (k : SlipKind) (b : Prop) : (z.slip k b).names = z.names := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem slip_read (k : SlipKind) (b : Prop) : (z.slip k b).read = z.read := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem slip_dealt (k : SlipKind) (b : Prop) : (z.slip k b).dealt = z.dealt := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem slip_forgerKeys (k : SlipKind) (b : Prop) : (z.slip k b).forgerKeys = z.forgerKeys := by
  unfold RState.slip; split_ifs <;> rfl
end Ops

/-! ## Fresh bytes: the slips of that kind and the count of runs -/
section Fresh
variable {F : Field₂} {M : EtaMac}
/-- A step keeps the slips of kind fresh and does not add runs. -/
def FreshKeeps (z z' : RState F M) : Prop :=
  (SlipKind.fresh ∈ z'.slips → SlipKind.fresh ∈ z.slips) ∧ z'.runs.length ≤ z.runs.length
theorem FreshKeeps.refl (z : RState F M) : FreshKeeps z z := ⟨id, le_rfl⟩
theorem FreshKeeps.trans {z z' z'' : RState F M} (h : FreshKeeps z z') (h' : FreshKeeps z' z'') : FreshKeeps z z'' :=
  ⟨fun e => h.1 (h'.1 e), h'.2.trans h.2⟩
theorem freshKeeps_slip (z : RState F M) {k : SlipKind} (hk : k ≠ .fresh) (b : Prop) : FreshKeeps z (z.slip k b) := by
  refine ⟨fun e => ?_, by simp⟩
  simp only [slip_slips] at e; split_ifs at e
  · rcases List.mem_append.1 e with e | e
    · exact e
    · exact absurd (List.mem_singleton.1 e).symm hk
  · exact e
theorem freshKeeps_named (z : RState F M) (rq : Request) (sd : Sid) : FreshKeeps z (z.named rq sd) := by
  unfold RState.named
  have h₀ : FreshKeeps z (if rq.plan.Ok then z.reads rq.plan else z) := by
    split_ifs
    · exact ⟨id, le_rfl⟩
    · exact FreshKeeps.refl z
  refine h₀.trans ((freshKeeps_slip _ (by decide) _).trans ⟨id, le_rfl⟩)
theorem freshKeeps_keyCheck (z : RState F M) (hid : List B32) : FreshKeeps z (z.keyCheck hid) :=
  freshKeeps_slip z (by decide) _
theorem freshKeeps_known (z : RState F M) (c : Corruption) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) :
    FreshKeeps z (z.known c rq sd seed) := ⟨id, le_rfl⟩
theorem freshKeeps_setRun (z : RState F M) (i : ℕ) (r : Run F M) : FreshKeeps z (z.setRun i r) :=
  ⟨id, by simp [RState.setRun]⟩
theorem freshKeeps_drop (z : RState F M) (p : Party) (plan : Plan) : FreshKeeps z (z.drop p plan) := ⟨id, le_rfl⟩
theorem freshKeeps_failRun (z : RState F M) (i : ℕ) (r : Run F M) : FreshKeeps z (z.failRun i r) := by
  unfold RState.failRun; split_ifs
  · exact freshKeeps_setRun z i _
  · exact (freshKeeps_setRun z i _).trans (freshKeeps_drop _ _ _)
theorem freshKeeps_keep (z : RState F M) (r : Run F M) (I : Inputs F M) : FreshKeeps z (z.keep r I) := ⟨id, le_rfl⟩
theorem freshKeeps_join (z : RState F M) (rq : Request) (sd : Sid) (idx : List ℕ) : FreshKeeps z (z.join rq sd idx) :=
  ⟨id, le_rfl⟩

variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ)
theorem seedsZ_freshKeeps (c : Corruption) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    Leaves (fun r => FreshKeeps z r.2.1) (h.seedsZ c rq sd z s) := by
  unfold Hook.seedsZ
  exact leaves_bind_of fun a => leaves_pure_of ((freshKeeps_known _ _ _ _ _).trans (freshKeeps_keyCheck _ _))
end Fresh
end Nunatak.Engine.Bound
