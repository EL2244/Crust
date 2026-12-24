import Gyre.Party.Statement.Member
/-! # A member stores one share at most -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}

/-- The member's program has ended. -/
def Over (x : Member) : Prop := ∃ r, x.phase = .running r ∧ r.plan = .stop
/-- From `x` to `y` a share is stored only as the program ends, and nothing changes it after. -/
def Kept (x y : Member) : Prop := (x.stored = none → y.stored = none ∨ Over y) ∧ (Over x → y.stored = x.stored ∧ Over y)
theorem enter_kept {x : Member} (h : x.stored = none) (me req) : ∀ (P : Plan Fq) (r : Run),
    (x.enter O E Ends me req r P).2.stored = none ∨ Over (x.enter O E Ends me req r P).2
  | .coin k, _ => enter_kept h me req (k _) _
  | .lock k, _ => enter_kept h me req k _
  | .store .., _ => .inr ⟨_, rfl, rfl⟩
  | .tell .., _ => by unfold Member.enter; split_ifs <;> exact .inl h
  | .sum .., _ | .echo _, _ | .show .., _ | .ask _, _ | .stop, _ => .inl h
theorem answer_eq {x y : Member} {b rep} (h : x.answer O b = .ok (rep, y)) : y = x := by
  unfold Member.answer at h
  split at h <;> cases h
  rfl
theorem run_fresh {x y : Member} (s : x.stored = none) {me r kind b rep} (h : x.run O E Ends me r kind b = .ok (rep, y)) :
    y.stored = none ∨ Over y := by
  have en : ∀ {z : Member} {req r P}, z.stored = none → (pure (z.enter O E Ends me req r P) : Reply) = .ok (rep, y) → y.stored = none ∨ Over y :=
    fun hz e => by
      obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
      exact enter_kept hz ..
  unfold Member.run at h
  simp only [bind, Except.bind, Option.elim] at h
  repeat' split at h
  all_goals first | (cases h; done) | exact .inl (answer_eq h ▸ s) | exact en s h | exact en (by exact s) h | (cases h; exact .inl s)
theorem run_over {x y : Member} {me r kind b rep} (p : x.phase = .running r) (s : r.plan = .stop)
    (h : x.run O E Ends me r kind b = .ok (rep, y)) : y.stored = x.stored ∧ Over y := by
  unfold Member.run at h
  simp only [bind, Except.bind, s] at h
  repeat' split at h
  all_goals first | (cases h; done) | contradiction | (obtain rfl := answer_eq h; exact ⟨rfl, r, p, s⟩) | (cases h; exact ⟨rfl, r, p, s⟩) |
    (cases h; exact ⟨rfl, _, rfl, rfl⟩)
theorem handle_kept {x y : Member} {me kind b rep} (h : x.handle O H E Ends me kind b = .ok (rep, y)) : Kept x y := by
  have bg : ∀ {own got failed D b req}, x.stored = none → (pure (x.begin O H E Ends me own got failed D b req) : Reply) = .ok (rep, y) →
      y.stored = none ∨ Over y := fun s e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    exact enter_kept s ..
  refine ⟨fun s => ?_, fun ⟨r, p, s⟩ => ?_⟩
  · unfold Member.handle Member.start Member.test Member.answered at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | (cases h; done) | exact .inl (answer_eq h ▸ s) | exact run_fresh s h | exact bg s h | (cases h; exact .inl s)
  · unfold Member.handle at h
    rw [p] at h
    repeat' split at h
    all_goals first | (cases h; done) | contradiction | skip
    · next e _ _ => cases e; exact run_over p s h
    · next e _ _ _ _ => cases e; cases h; exact ⟨rfl, _, rfl, s⟩
theorem Kept.trans {x y z : Member} (a : Kept x y) (b : Kept y z) : Kept x z :=
  ⟨fun s => (a.1 s).elim b.1 fun o => .inr (b.2 o).2, fun o => ⟨(b.2 (a.2 o).2).1.trans (a.2 o).1, (b.2 (a.2 o).2).2⟩⟩
theorem frames_kept (me) : ∀ n (x : Member) last b, Kept x (Member.frames O H E Ends me n x last b).2 := by
  intro n
  induction n with
  | zero => exact fun x _ _ => ⟨.inl, fun o => ⟨rfl, o⟩⟩
  | succ n ih =>
    intro x last b
    have same : Kept x x := ⟨.inl, fun o => ⟨rfl, o⟩⟩
    obtain _ | ⟨a, l⟩ := b
    · exact same
    rw [Member.frames]
    dsimp only
    split_ifs
    any_goals first | exact same | exact ih ..
    split
    · next e => have k := handle_kept e; refine Kept.trans ?_ (ih ..); exact k
    · exact same
theorem step_kept (x : Member) (me b) : Kept x (x.step O H E Ends me b).2 := by
  have := frames_kept (O := O) (H := H) (E := E) (Ends := Ends) (me.map fun id => { id with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) })
    b.length { x with calls := (x.calls + 1) % 2 ^ 64 } (if b = [] then pure (9 :: word x.seen) else throw .outOfTurn) b
  unfold Member.step
  dsimp only
  split <;> first | (next e => rw [e] at this; exact this) | exact this
end Gyre.Party.Witness
