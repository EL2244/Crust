import Refine.Stateless.Proof.RoundsWipe
import Refine.Stateless.Statement.Calls
import Refine.Stateless.Proof.StartBase
import Refine.Stateless.Proof.LinkRead
/-! # What a call gives if it returns, and the parts of a run that the early rounds keep -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless

abbrev Res (α : Type) := core.result.Result α Abort
abbrev Buf := alloc.vec.Vec U8
theorem of_bind {α β : Type} {x : Result α} {f : α → Result β} {b : β} (h : (x >>= f) = ok b) :
    ∃ a, x = ok a ∧ f a = ok b := by
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => rw [bind_tc_vis] at h; have := congrArg Result.match h; simp at this
  | div => rw [bind_tc_div] at h; have := congrArg Result.match h; simp at this
/-- If the call returns, its value meets P. -/
def Part {α : Type} (x : Result α) (P : α → Prop) : Prop := ∀ a, x = ok a → P a
namespace Part
variable {α β γ : Type} {P : β → Prop}
theorem ret {b : β} (h : P b) : Part (ok b) P := fun _ e => by cases Result.ok_injective e; exact h
theorem bind {x : Result α} {f : α → Result β} (h : ∀ a, x = ok a → Part (f a) P) : Part (x >>= f) P :=
  fun b e => let ⟨a, e₁, e₂⟩ := of_bind e; h a e₁ b e₂
theorem use {x : Result α} {f : α → Result β} {Q : α → Prop} (hx : Part x Q) (h : ∀ a, Q a → Part (f a) P) :
    Part (x >>= f) P := bind fun a e => h a (hx a e)
theorem of_spec {x : Result β} (h : x ⦃ P ⦄) : Part x P := fun a e => by
  obtain ⟨b, e', hb⟩ := spec_imp_exists h
  cases Result.ok_injective (e.symm.trans e'); exact hb
theorem mono {x : Result β} {Q : β → Prop} (hx : Part x Q) (h : ∀ a, Q a → P a) : Part x P := fun a e => h a (hx a e)
theorem pair {f : α → γ → Result β} {x : α × γ} (h : Part (f x.1 x.2) P) : Part (Std.uncurry f x) P := by
  cases x; simpa only [Std.uncurry_apply_pair] using h
theorem ite {c : Prop} [Decidable c] {x y : Result β} (h₁ : c → Part x P) (h₂ : ¬ c → Part y P) :
    Part (if c then x else y) P := by split <;> simp_all
theorem tried {r : Res α}
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result β}
    (hok : ∀ v, r = .Ok v → Part (f (.Continue v)) P) (herr : ∀ a, r = .Err a → Part (f (.Break (.Err a))) P) :
    Part (core.result.Result.Insts.CoreOpsTry.branch r >>= f) P := by
  cases r with
  | Ok v => simpa [branch_ok] using hok v rfl
  | Err a => simpa [branch_err] using herr a rfl
theorem passed {U : Type} {a : Abort} {f : Res U → Result β} (h : Part (f (.Err a)) P) :
    Part (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual U (core.convert.FromSame Abort)
      (.Err a : core.result.Result core.convert.Infallible Abort) >>= f) P := by simpa [try_err] using h
theorem passes {U : Type} {a : Abort} {P : Res U → Prop} (h : P (.Err a)) :
    Part (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual U (core.convert.FromSame Abort)
      (.Err a : core.result.Result core.convert.Infallible Abort)) P := by rw [try_err]; exact ret h
/-- A loop on a range keeps an invariant of its state. -/
theorem range {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : σ → Prop)
    (hs : ∀ it s, I s → Part (body (it, s)) fun r => match r with
      | .cont y => I y.2 ∧ y.1.end.val - y.1.start.val < it.end.val - it.start.val
      | .done y => P y) (it : Span) (s : σ) (h0 : I s) : Part (loop body (it, s)) P := by
  generalize hn : it.end.val - it.start.val = n
  induction n using Nat.strong_induction_on generalizing it s with
  | _ n ih =>
    rw [loop.eq_def]
    refine use (hs it s h0) fun r hr => ?_
    match r, hr with
    | .cont (it', s'), hr => exact ih _ (hn ▸ hr.2) it' s' hr.1 rfl
    | .done y, hr => exact ret hr
theorem next (it : Span) : Part (nextOf it) fun y => y.1.isSome → y.2.end.val - y.2.start.val < it.end.val - it.start.val := by
  refine of_spec (spec_mono (core.iter.range.IteratorRange.next_Usize_spec it) ?_)
  rintro ⟨o, it'⟩ ⟨h, e⟩ hs
  simp only [uncurry'_pair] at h e hs ⊢
  split at h
  · rw [e, h.2]; omega
  · simp [h.1] at hs
end Part

/-- The parts of a run that the early rounds keep. -/
@[reducible] def kept (r : party.Run) :=
  (r.session, r.role, r.me, r.parties, r.mu, r.view, r.round, r.exchanges, r.words, r.sent, r.nonces, r.xi2, r.salt,
    r.dealer_salt, r.attempts, r.passes, r.report, r.reported_until, r.signature)
theorem early_of {r r' : party.Run} (h : kept r' = kept r) : Early r r' := by
  cases r; cases r'
  simp only [kept, Prod.mk.injEq] at h
  simp [Early, h]

end Refine.Stateless.Round
