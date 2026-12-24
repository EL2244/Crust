import Resets.Proof.Guarded
/-! # A part of each machine's state that no step changes -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold
variable {τ : Types} {O α β γ : Type} {RO : O → Type} {S : Scheme τ O RO}

theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {G : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    {p : Prog Q R α} (hp : Leaves G p) (s : σ) : Leaves (fun r => G r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Leaves.bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {G : α → Prop} (h : (x : Q) → Prog Q' R' (R x))
    {p : Prog Q R α} (hp : Leaves G p) : Leaves G (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Leaves.bind (leaves_true _) fun r _ => ih r (hp r)
theorem leaves_after {Q : Type} {R : Q → Type} {G : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves G (k a)) :
    Leaves G (p >>= k) := Leaves.bind (leaves_true _) fun a _ => h a
theorem bind_congr {Q : Type} {R : Q → Type} {G : α → Prop} {p : Prog Q R α} (hp : Leaves G p) {k k' : α → Prog Q R β}
    (e : ∀ a, G a → k a = k' a) : p >>= k = p >>= k' := by
  induction p with
  | ret a => exact e a hp
  | draw l c ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x c ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))
/-- What follows a run may read the kept part in the first state. -/
theorem kept (M : Model S) (π : S.State → γ) (hs : ∀ i run x c s, Leaves (fun r => π r.2 = π s) (S.step i run x c s))
    (p : Prog (Move S) Move.Reply α) (g : Config S) {k k' : α × Config S → Prog O RO β}
    (e : ∀ r, (fun i => π (r.2.state i)) = (fun i => π (g.state i)) → k r = k' r) :
    p.serve M.answer g >>= k = p.serve M.answer g >>= k' := by
  refine bind_congr (Leaves.serve (B := fun g' : Config S => (fun i => π (g'.state i)) = fun i => π (g.state i)) _
    (fun x g' h => ?_) p g rfl) e
  cases x with
  | oracle x => exact fun _ => h
  | step i run x =>
    simp only [Model.answer]; split_ifs
    · refine fun c => Leaves.bind (p := Prog.serve _ _ _) (leaves_serve _ (hs i run x c _) _) fun r y =>
        Eq.trans (funext fun j => ?_) h
      by_cases d : j = i
      · subst d; simpa using y
      · simp [d]
    · exact h
  | corrupt i => simp only [Model.answer]; split_ifs <;> exact h
  | ideal c x =>
    simp only [Model.answer]; split_ifs
    exacts [Leaves.bind (leaves_true _) fun _ _ => h, h]
end Resets
