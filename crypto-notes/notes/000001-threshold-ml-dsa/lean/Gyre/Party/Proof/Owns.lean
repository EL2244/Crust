import Gyre.Party.Statement.Held
/-! # A member keeps its link seed, and the share that it stores holds this seed -/
noncomputable section
namespace Gyre.Party
open Common Classical
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {L : Bytes} {x y : Member}

theorem joinOwn_eq {me task i link share fresh} (h : ∀ s ∈ share, s.link = link) :
    joinOwn O me task i link share fresh = join O me task i link share fresh := if_pos h
theorem joinOwn_none {me task i link fresh} : joinOwn O me task i link none fresh = join O me task i link none fresh := joinOwn_eq nofun
theorem joinOwn_some {me task i link share fresh a} (h : joinOwn O me task i link share fresh = some a) :
    ∀ s ∈ share, s.link = link := by
  by_contra c
  rw [joinOwn, if_neg c] at h; cases h
/-- The member has the link seed `L`, and so has the share that it holds for its caller. -/
def Owns (L : Bytes) (x : Member) : Prop := x.link = L ∧ ∀ a ∈ x.stored, a.1.link = L
theorem Owns.enter (h : Owns L x) (me req) : ∀ (P : Plan Fq) (r : Run), Owns L (x.enter O E Ends me req r P).2
  | .coin k, _ => h.enter me req (k _) _
  | .lock k, _ => h.enter me req k _
  | .store .., _ => ⟨h.1, fun a ha => by
      unfold Member.enter at ha
      dsimp only at ha
      split at ha
      · cases ha; exact h.1
      · exact h.2 a ha⟩
  | .tell .., _ => by unfold Member.enter; split_ifs <;> exact h
  | .show .., _ | .sum .., _ | .echo _, _ | .ask _, _ | .stop, _ => h
theorem Owns.answer (h : Owns L x) {b rep} (e : x.answer O b = .ok (rep, y)) : Owns L y := by
  unfold Member.answer at e
  repeat' split at e
  all_goals first | (cases e; done) | (cases e; exact h)
theorem Owns.run (h : Owns L x) {me r kind b rep} (e : x.run O E Ends me r kind b = .ok (rep, y)) : Owns L y := by
  have en : ∀ {z : Member} {req r P}, Owns L z → (pure (z.enter O E Ends me req r P) : Reply) = .ok (rep, y) → Owns L y :=
    fun hz e => by
      obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
      exact hz.enter _ _ _ _
  have h' : Owns L { x with approved := none } := h
  unfold Member.run at e
  simp only [bind, Except.bind, Option.elim] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact h.answer e | (cases e; exact h) | exact en h e | exact en h' e
theorem Owns.handle (h : Owns L x) {me kind b rep} (e : x.handle O H E Ends me kind b = .ok (rep, y)) : Owns L y := by
  have bg : ∀ {own got failed D b req}, (pure (x.begin O H E Ends me own got failed D b req) : Reply) = .ok (rep, y) → Owns L y := fun e => by
    obtain rfl : _ = y := congrArg Prod.snd (Except.ok.inj e)
    exact h.enter _ _ _ _
  unfold Member.handle Member.start Member.test Member.answered at e
  simp only [bind, Except.bind] at e
  repeat' split at e
  all_goals first | (cases e; done) | exact h.answer e | exact h.run e | exact bg e | (cases e; exact h)
theorem Owns.frames (me) : ∀ n (x : Member) last (b : Bytes), Owns L x → Owns L (Member.frames O H E Ends me n x last b).2 := by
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
    have h' : Owns L { x with last := (a :: l).length = 8 + number (cut (a :: l) 4 4) } := h
    split
    · next e => have k := h'.handle e; exact ih _ _ _ k
    · exact h'
theorem Owns.step (h : Owns L x) (me) (b : Bytes) : Owns L (x.step O H E Ends me b).2 := by
  have := Owns.frames (O := O) (H := H) (E := E) (Ends := Ends) (me.map fun id => { id with fresh := O.hedge x.hedge ((x.calls + 1) % 2 ^ 64) })
    b.length { x with calls := (x.calls + 1) % 2 ^ 64 } (if b = [] then pure (9 :: word x.seen) else throw .outOfTurn) b h
  unfold Member.step
  dsimp only
  split <;> first | (next e => rw [e] at this; exact this) | exact this
theorem Owns.approve (h : Owns L x) (ctx m : Bytes) : Owns L (x.approve O ctx m) := h
theorem Owns.take (h : Owns L x) (held) : Owns L (x.takeShare held).2 ∧ ∀ a ∈ (x.takeShare held).1, a.1.link = L :=
  ⟨⟨h.1, nofun⟩, fun a ha => by
    simp only [Member.takeShare] at ha
    split_ifs at ha
    · cases ha
    · exact h.2 a ha⟩
theorem owns_join {me task i link share fresh a} (h : join O me task i link share fresh = some a) : Owns link a.1 := by
  simp only [join] at h
  split_ifs at h
  cases h
  exact ⟨rfl, nofun⟩
end Gyre.Party
