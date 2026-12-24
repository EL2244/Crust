import Refine.Flat.Proof.Soft
import Rust.Std.Spec
/-! # How a result of the code agrees with the outcome of a step -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result

variable {α ε τ σ A B : Type} {Rep Rep' : τ → σ → Prop → Prop} {m : Prop} {R R' : α → A → Prop}

/-- The result r, with the reader tr after it, is the outcome o. Both refuse, or the values are related by R and the
reader stands for the state. The flag m says whether a nonce had failed before the step. -/
def Agrees (Rep : τ → σ → Prop → Prop) (m : Prop) (R : α → A → Prop) (r : core.result.Result α ε) (tr : τ)
    (o : Option (A × σ × Prop)) : Prop :=
  match r, o with
  | .Ok x, some y => R x y.1 ∧ Rep tr y.2.1 (m ∨ y.2.2)
  | .Err _, none => True
  | _, _ => False
/-- The same for a call that cannot refuse. -/
def Returns (Rep : τ → σ → Prop → Prop) (m : Prop) (R : α → A → Prop) (x : α) (tr : τ) (o : Option (A × σ × Prop)) : Prop :=
  ∃ y s m', o = some (y, s, m') ∧ R x y ∧ Rep tr s (m ∨ m')

variable {tr : τ} {o : Option (A × σ × Prop)}

theorem Agrees.ok {x : α} : Agrees Rep m R (.Ok x : core.result.Result α ε) tr o ↔ Returns Rep m R x tr o := by
  cases o with
  | none => exact iff_of_false id fun ⟨_, _, _, e, _⟩ => nomatch e
  | some y => exact ⟨fun h => ⟨_, _, _, rfl, h⟩, fun ⟨_, _, _, e, h⟩ => by cases e; exact h⟩
theorem Agrees.err {e : ε} : Agrees Rep m R (.Err e : core.result.Result α ε) tr o ↔ o = none := by
  cases o <;> simp [Agrees]
theorem Returns.mono {x : α} (h : Returns Rep m R x tr o) (hR : ∀ y, R x y → R' x y) (hS : ∀ s m, Rep tr s m → Rep' tr s m) :
    Returns Rep' m R' x tr o :=
  let ⟨y, s, m', e, h1, h2⟩ := h; ⟨y, s, m', e, hR _ h1, hS _ _ h2⟩
theorem Agrees.mono {r : core.result.Result α ε} (h : Agrees Rep m R r tr o) (hR : ∀ x y, R x y → R' x y)
    (hS : ∀ s m, Rep tr s m → Rep' tr s m) : Agrees Rep' m R' r tr o := by
  cases r with
  | Ok x => exact Agrees.ok.2 ((Agrees.ok.1 h).mono (hR x) hS)
  | Err e => exact Agrees.err.2 (Agrees.err.1 h)
/-- After a first step that gave y, the rest is met under the flag so far. -/
theorem Returns.after {a : Soft σ B} {k : B → Soft σ A} {s s' : σ} {y : B} {m' : Prop} {x : α} (e : a s = some (y, s', m'))
    (h : Returns Rep (m ∨ m') R x tr (k y s')) : Returns Rep m R x tr ((a >>= k) s) := by
  obtain ⟨z, s'', m'', e', h1, h2⟩ := h
  exact ⟨z, s'', m' ∨ m'', by rw [Soft.bind_some e, e']; rfl, h1, by rwa [← or_assoc]⟩
@[inherit_doc Returns.after]
theorem Agrees.after {a : Soft σ B} {k : B → Soft σ A} {s s' : σ} {y : B} {m' : Prop} {r : core.result.Result α ε}
    (e : a s = some (y, s', m')) (h : Agrees Rep (m ∨ m') R r tr (k y s')) : Agrees Rep m R r tr ((a >>= k) s) := by
  cases r with
  | Ok x => exact Agrees.ok.2 ((Agrees.ok.1 h).after e)
  | Err _ => exact Agrees.err.2 (by rw [Soft.bind_some e, Agrees.err.1 h]; rfl)
/-- A first step that refuses makes the whole refuse. -/
theorem Agrees.stop {β : Type} {Q : β → B → Prop} {a : Soft σ B} {k : B → Soft σ A} {s : σ} {e e' : ε} {tr' : τ}
    (h : Agrees Rep' m Q (.Err e : core.result.Result β ε) tr' (a s)) :
    Agrees Rep m R (.Err e' : core.result.Result α ε) tr ((a >>= k) s) := Agrees.err.2 (Soft.bind_none (Agrees.err.1 h) k)
theorem Returns.pure {x : α} {y : A} {s : σ} (h1 : R x y) (h2 : Rep tr s m) : Returns Rep m R x tr ((pure y : Soft σ A) s) :=
  ⟨y, s, False, rfl, h1, by rwa [or_false]⟩
theorem Agrees.pure {x : α} {y : A} {s : σ} (h1 : R x y) (h2 : Rep tr s m) :
    Agrees Rep m R (.Ok x : core.result.Result α ε) tr ((pure y : Soft σ A) s) := Agrees.ok.2 (Returns.pure h1 h2)

theorem branch_ok (x : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α ε) =
    ok (core.ops.control_flow.ControlFlow.Continue x) := rfl
theorem branch_err (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α ε) =
    ok (core.ops.control_flow.ControlFlow.Break (.Err e)) := rfl
theorem residual_err (e : ε) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Flat
