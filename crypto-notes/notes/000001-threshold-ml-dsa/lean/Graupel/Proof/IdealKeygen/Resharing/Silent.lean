import Graupel.Proof.IdealKeygen.Resharing.Plan
/-! # Graupel across resharing after the ideal key generation: no step hashes the name of a dealt key -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {m : Q → Bool} {m' : Q' → Bool}

/-! ## Programs that make no marked call on any path -/
abbrev Mute (m : Q → Bool) (p : Prog Q R α) : Prop := p.Calls m 0
theorem mute_pure (a : α) : Mute m (pure a : Prog Q R α) := trivial
theorem mute_sample (p : PMF α) : Mute m (sample p : Prog Q R α) := fun _ => trivial
theorem mute_call {x : Q} (h : m x = false) : Mute m (call x : Prog Q R _) := ⟨by simp [h], fun _ => trivial⟩
theorem mute_ask {x : Q} {k : R x → Prog Q R α} : Mute m (.ask x k) ↔ m x = false ∧ ∀ r, Mute m (k r) := by
  show (m x).toNat ≤ 0 ∧ (∀ r, (k r).Calls m (0 - (m x).toNat)) ↔ _
  cases m x <;> simp
theorem mute_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Mute m p) (h' : ∀ a, Mute m (f a)) : Mute m (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact mute_ask.2 ((mute_ask.1 h).imp_right fun u r => ih r (u r))
theorem mute_map {p : Prog Q R α} (f : α → β) (h : Mute m p) : Mute m (f <$> p) := mute_bind h fun _ => trivial
theorem mute_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Mute m (f i)) : Mute m (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact mute_bind (h 0) fun _ => mute_bind (ih fun i => h i.succ) fun _ => trivial
theorem mute_mapM {γ : Type} {f : γ → Prog Q R α} (h : ∀ b, Mute m (f b)) : ∀ l : List γ, Mute m (l.mapM f)
  | [] => trivial
  | b :: l => by rw [List.mapM_cons]; exact mute_bind (h b) fun _ => mute_bind (mute_mapM h l) fun _ => trivial
theorem mute_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Mute m p) (h' : ∀ b, Mute m (f b)) :
    Mute m (o.elim p f) := by cases o; exacts [h, h' _]
theorem mute_via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Mute m p) (hr : ∀ x, m x = false → Mute m' (r x)) :
    Mute m' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact mute_bind (p := r x) (hr x (mute_ask.1 h).1) fun y => ih y ((mute_ask.1 h).2 y)
theorem Mute.calls {p : Prog Q R α} (h : Mute m p) : Law.Calls m p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => by simpa using ih r ((mute_ask.1 h).2 r)⟩
/-- Two hosts that agree on the calls without the mark serve such a program alike. -/
theorem Mute.serve {p : Prog Q R α} (h : Mute m p) {g g' : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (same : ∀ x s, m x = false → g x s = g' x s) (s : σ) : p.serve g s = p.serve g' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b) s)
  | ask x k ih =>
    obtain ⟨u, v⟩ := mute_ask.1 h
    exact (congrArg (Prog.bind · _) (same x s u)).trans (congrArg _ (funext fun r => ih r.1 (v _) r.2))

/-! ## The steps -/
variable {E : Evaluator} {L : Line} {CT EK : Type}
/-- Marks the calls that hash the name of a dealt key. -/
def names : Ask E L CT → Bool := (· matches .hash (.inl (.sharing ..)))
def names' : Graupel.Call E → Bool := (· matches .hash (.sharing ..))
theorem mute_signing (s : State E) (r : ℕ) (x : Input) : Mute names' (Graupel.step s r x) := by
  unfold Graupel.step commitW gated shareValue shareResponse pickChallenge openAll pad coins digest shake Graupel.hash oracle forEach
  dsimp only
  repeat' first
    | with_reducible exact mute_pure _
    | with_reducible exact mute_sample _
    | ((with_reducible refine mute_call ?_); exact rfl)
    | with_reducible refine mute_mapM (fun _ => ?_) _
    | with_reducible refine mute_elim ?_ fun _ => ?_
    | with_reducible refine mute_map _ ?_
    | with_reducible refine mute_each fun _ => ?_
    | with_reducible refine mute_bind ?_ fun _ => ?_
    | split
theorem mute_step (c : Core E L) (r : ℕ) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : Mute names (c.step r x) := by
  unfold Core.step greet advance Role.tags Role.heard whenever keys digestOf
  dsimp only
  repeat' first
    | with_reducible exact mute_pure _
    | with_reducible exact mute_sample _
    | ((with_reducible refine mute_call ?_); exact rfl)
    | with_reducible refine mute_elim ?_ fun _ => ?_
    | with_reducible refine mute_map _ ?_
    | with_reducible refine mute_each fun _ => ?_
    | with_reducible refine mute_bind ?_ fun _ => ?_
    | with_reducible refine mute_via (mute_signing ..) ?_
    | split
  rintro (z | y | ⟨j, y⟩) h
  exacts [mute_call rfl, mute_call (by cases y <;> first | rfl | cases h), mute_call rfl]
theorem steps_silent : Silent := fun _ _ _ _ c r x => (mute_step c r x).calls
end Graupel.Reshare.AfterKeygen
