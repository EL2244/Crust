import Gyre.Keyed.Proof.Defs
import Common.Tools.Law
/-! # What a move leaves unchanged -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {p : Setup} {π : Primitives}

theorem lv_bind {P : α → Prop} {P' : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P c)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem lv_true (c : Prog Q R α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem lv_seq {P' : β → Prop} (c : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P' (f a)) : Leaves P' (c >>= f) :=
  lv_bind (lv_true c) fun a _ => hf a
theorem lv_map {P' : β → Prop} (c : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Leaves P' (f <$> c) := lv_seq c hf
theorem lv_map' {P' : β → Prop} {c : Prog Q R α} {f : α → β} (h : Leaves (fun a => P' (f a)) c) : Leaves P' (f <$> c) :=
  lv_bind h fun _ h => h
theorem lv_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem lv_mono {P P' : α → Prop} {c : Prog Q R α} (h : Leaves P c) (i : ∀ a, P a → P' a) : Leaves P' c := by
  simpa using lv_bind (f := pure) h i
theorem lv_ite {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog Q R α} (ha : c → Leaves P a) (hb : ¬ c → Leaves P b) :
    Leaves P (if c then a else b) := by split; exacts [ha ‹_›, hb ‹_›]
theorem lv_serve {P : α → Prop} {c : Prog Q R α} (h : Leaves P c) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (c.serve g s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact lv_seq (g x s) fun r => ih r.1 (h r.1) r.2

/-- The parts of a process that only dealing sets. -/
structure Proc.Keeps (x y : Proc p π) : Prop where
  (party : y.party = x.party) (job : y.job = x.job) (spare : y.spare = x.spare) (members : y.members = x.members)
  (out : y.out = x.out) (own : y.own = x.own) (said : ∀ c ∈ x.said, c ∈ y.said) (coins : y.coins = x.coins) (mine : y.mine = x.mine)
/-- A move other than dealing changes one process in its other parts, or starts a new one. -/
def State.Frame (n : ℕ) (s t : State p π) : Prop :=
  t.procs = s.procs ∨ (∃ x y, s.procs[n]? = some x ∧ t.procs = s.procs.set n y ∧ x.Keeps y) ∨
    ∃ y, t.procs = s.procs ++ [y] ∧ y.members = none ∧ y.own = none ∧ y.party ∉ p.C ∧ s.procs.length < p.procs
variable (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem test_keeps (x : Proc p π) (sid D h s a) : Leaves (fun y => x.Keeps y.2) (test enc x sid D h s a) := by
  unfold test
  refine lv_seq _ fun _ => lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩) fun _ => ?_
  refine lv_seq _ fun ok => lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩) fun _ => ?_
  refine lv_ite (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩) fun _ => lv_seq _ fun keys => ?_
  refine lv_ite (fun _ => lv_seq _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩) fun _ => lv_seq _ fun pts => lv_pure ?_
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩
theorem step_frame (n : ℕ) (x : Proc p π) (sid e mv) (s : State p π) (hx : s.procs[n]? = some x) :
    Leaves (fun y => State.Frame n s y.2) (step enc Γ H E n x sid e mv s) := by
  have same {o : Sent p π} : Leaves (fun y : Sent p π × State p π => State.Frame n s y.2) (pure (o, s) : Code p π _) := .inl rfl
  have put {y : Proc p π} {t : State p π} (h : x.Keeps y) (e : t.procs = s.procs.set n y) : State.Frame n s t :=
    .inr (.inl ⟨x, y, hx, e, h⟩)
  have k0 : ∀ {o k pt sc h}, x.Keeps ⟨x.party, x.job, x.spare, x.members, x.out, x.coins, x.own, x.mine, o, k, pt, sc, h, x.said⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩
  have k1 : ∀ {o k pt sc h c}, x.Keeps ⟨x.party, x.job, x.spare, x.members, x.out, x.coins, x.own, x.mine, o, k, pt, sc, h, c :: x.said⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .tail _ h, rfl, rfl⟩
  unfold step
  rcases place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · cases x.own.bind _ with
    | none => exact same
    | some w => exact lv_seq _ fun _ => lv_ite (fun _ => same) fun _ => lv_seq _ fun _ => .inl rfl
  · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => same
  · exact lv_ite (fun _ => same) fun _ => lv_map _ fun _ => put k1 rfl
  · exact lv_map _ fun _ => by split <;> exact .inl rfl
  · exact lv_ite (fun _ => same) fun _ => lv_map' (lv_mono (test_keeps enc x ..) fun y h => put h rfl)
  · split
    · split
      · exact lv_ite (fun _ => lv_map _ fun _ => .inl rfl) fun _ => same
      · refine lv_pure ?_; dsimp only; split; exacts [put k0 rfl, .inl rfl]
      · exact lv_map _ fun _ => put k0 rfl
      · exact lv_map _ fun _ => put k1 rfl
      · refine lv_map _ fun _ => ?_; dsimp only; split; exacts [put k0 rfl, .inl rfl]
      · exact put k0 rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact put k1 rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split <;> exact put k1 rfl
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split
        · split <;> exact put k0 rfl
        · exact .inl rfl
      · exact same
    · exact same
theorem drive_frame (mv : Move p π) (hmv : ¬ mv matches .deal ..) (s : State p π) :
    Leaves (fun y => State.Frame mv.proc s y.2) (drive enc Γ H E mv s) := by
  unfold drive
  split
  · exact lv_map _ fun _ => .inl rfl
  · exact lv_ite (fun h => lv_seq _ fun _ => lv_seq _ fun _ => .inr (.inr ⟨_, rfl, rfl, rfl, h.1, h.2.1⟩)) fun _ => .inl rfl
  · simp at hmv
  · exact .inl rfl
  · next x _ _ _ _ _ =>
    cases x.members with
    | none => exact .inl rfl
    | some M => exact step_frame enc Γ H E _ x _ _ _ s ‹_›
  · exact .inl rfl
end Gyre.Keyed
