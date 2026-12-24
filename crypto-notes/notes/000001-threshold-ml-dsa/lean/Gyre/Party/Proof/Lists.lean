import Gyre.Party.Statement.Held
/-! # A member keeps the key that its task lists for it -/
noncomputable section
namespace Gyre.Party
open Common Classical
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {k : Bytes} {x y : Member}

theorem stepOwn_eq {me : Option Identity} {b} (h : ∀ id ∈ me, x.Lists id) : x.stepOwn O H E Ends me b = x.step O H E Ends me b := if_pos h
theorem stepOwn_some {id : Identity} {b} (h : x.Lists id) : x.stepOwn O H E Ends (some id) b = x.step O H E Ends (some id) b :=
  stepOwn_eq fun _ e => by cases e; exact h
theorem stepOwn_none {b} : x.stepOwn O H E Ends none b = x.step O H E Ends none b := stepOwn_eq nofun
/-- The task lists the key `k` at the member's number. -/
def Keyed (k : Bytes) (x : Member) : Prop := x.task.who.keys.getD (x.me - 1) [] = k
theorem Keyed.enter (h : Keyed k x) (me req) : ∀ (P : Plan Fq) (r : Run), Keyed k (x.enter O E Ends me req r P).2
  | .coin k, _ => h.enter me req (k _) _
  | .lock k, _ => h.enter me req k _
  | .store .., _ => h
  | .tell .., _ => by unfold Member.enter; split_ifs <;> exact h
  | .show .., _ | .sum .., _ | .echo _, _ | .ask _, _ | .stop, _ => h
theorem Keyed.answer (h : Keyed k x) {b rep} (e : x.answer O b = .ok (rep, y)) : Keyed k y := by
  unfold Member.answer at e
  repeat' split at e
  all_goals first | (cases e; done) | (cases e; exact h)
theorem Keyed.run (h : Keyed k x) {me r kind b rep} (e : x.run O E Ends me r kind b = .ok (rep, y)) : Keyed k y := by
  have en : ∀ {z : Member} {req r P}, Keyed k z → (pure (z.enter O E Ends me req r P) : Reply) = .ok (rep, y) → Keyed k y :=
    fun hz e => by
      obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
      exact hz.enter _ _ _ _
  have h' : Keyed k { x with approved := none } := h
  unfold Member.run at e
  simp only [bind, Except.bind, Option.elim] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact h.answer e | (cases e; exact h) | exact en h e | exact en h' e
theorem Keyed.handle (h : Keyed k x) {me kind b rep} (e : x.handle O H E Ends me kind b = .ok (rep, y)) : Keyed k y := by
  have bg : ∀ {own got failed D b req}, (pure (x.begin O H E Ends me own got failed D b req) : Reply) = .ok (rep, y) → Keyed k y := fun e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    exact h.enter _ _ _ _
  unfold Member.handle Member.start Member.test Member.answered at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact h.answer e | exact h.run e | exact bg e | (cases e; exact h)
theorem Keyed.frames (me) : ∀ n (x : Member) last (b : Bytes), Keyed k x → Keyed k (Member.frames O H E Ends me n x last b).2 := by
  intro n
  induction n with
  | zero => exact fun x _ _ h => h
  | succ n ih =>
    intro x last b h
    obtain _ | ⟨a, l⟩ := b
    · exact h
    rw [Member.frames]
    dsimp only
    split_ifs
    any_goals first | exact h | exact ih _ _ _ h
    have h' : Keyed k { x with last := (a :: l).length = 8 + number (cut (a :: l) 4 4) } := h
    split
    · next e => have k := h'.handle e; exact ih _ _ _ k
    · exact h'
theorem Keyed.step (h : Keyed k x) (me) (b : Bytes) : Keyed k (x.step O H E Ends me b).2 := by
  have := Keyed.frames (O := O) (H := H) (E := E) (Ends := Ends) (me.map fun id => { id with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) })
    b.length { x with calls := (x.calls + 1) % 2 ^ 64 } (if b = [] then pure (9 :: word x.seen) else throw .outOfTurn) b h
  unfold Member.step
  dsimp only
  split <;> first | (next e => rw [e] at this; exact this) | exact this
theorem Member.Lists.step {id : Identity} (h : x.Lists id) (me) (b : Bytes) : (x.step O H E Ends me b).2.Lists id := Keyed.step (k := id.vk) h me b
theorem Member.Lists.approve {id : Identity} (h : x.Lists id) (ctx m : Bytes) : (x.approve O ctx m).Lists id := h
theorem Member.Lists.take {id : Identity} (h : x.Lists id) (held) : (x.takeShare held).2.Lists id := h
theorem lists_join {me task i link share fresh a} (h : join O me task i link share fresh = some a) : a.1.Lists me := by
  simp only [join] at h
  split_ifs at h with c
  cases h
  exact c.2.2.1
end Gyre.Party
