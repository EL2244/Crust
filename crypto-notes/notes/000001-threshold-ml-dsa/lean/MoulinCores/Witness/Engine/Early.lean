import MoulinCores.Statement.Engine.Early
import MoulinCores.Witness.Engine.Budgets

/-! # Controls on early calls for weights -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Common.KeyOnly SeedEngine Wire Frame

/-- Before any move, a call for weights is answered by the hash that honest signers read in the host of `onMessagesAnytime`, and is refused in the hosts of
`onMessagesEarly` and of `onMessagesShown`. -/
theorem early_differs {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key) (a : Name) (v : View) :
    early ν N (F.mailPorts C C') True Mail.sent key (.inr (.weights a v)) ({}, 0) = (fun y => (some y, {}, 0)) <$> look (.hash (.weights a v)) ∧
    early ν N (F.mailPorts C C') False Mail.sent key (.inr (.weights a v)) ({}, 0) = pure (none, {}, 0) ∧
    turnWith ν N (F.mailPorts C C') key (.hash (.weights a v)) {} = pure (none, {}) :=
  ⟨if_pos (.inl trivial), if_neg (by rintro (h | ⟨_, h, _⟩); exacts [h, nomatch h]), if_neg id⟩
/-- Once one honest signer of a listed batch has gone on after the reply to the round of the terms, the host of `onMessagesEarly` answers, also if no other signer has sent a round and no
attempt is rounded, and the host of `onMessagesShown` then refuses. -/
theorem early_answers {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key) (v : View)
    (o : F.Order) (h : o.program = .attempts) (size : 0 < o.size) (j : p.Party) (honest : j ∈ p.signers o.crew \ C) :
    let s : F.Home C C' := { orders := [o] }; let k : Steps p := fun l _ => if l = j then o.sends + 1 else 0
    early ν N (F.mailPorts C C') False Mail.sent key (.inr (.weights (0, 0) v)) (s, k) = (fun y => (some y, s, k)) <$> look (.hash (.weights (0, 0) v)) ∧
    turnWith ν N (F.mailPorts C C') key (.hash (.weights (0, 0) v)) s = pure (none, s) :=
  ⟨if_pos (.inr ⟨o, rfl, h, size, j, honest, by simp⟩), if_neg id⟩
/-- Each list of `n` calls meets all counts at `n`, in both games. -/
theorem early_met {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α Y : Type} {V : Y → Type} (marked : Y → Bool) (a : α) (l : List _) :
    let n := l.length; CallsBeside (F := F) (C := C) (C' := C') (V := V) marked (Budgets.script a l) n n n n n n :=
  ⟨Budgets.calls _ a l, Budgets.calls _ a l, Budgets.calls _ a l, Budgets.calls _ a l, Budgets.names _ a l, Budgets.calls _ a l⟩

end MoulinCores.Run.Witness
