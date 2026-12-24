import MoulinMajority.Proof.LinkFindLate
import MoulinMajority.WithoutKeyFile.Proof.GatePlan
open MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding
open MoulinMajority.ByteBlame.Road.Empty (noted All)
variable {G : Setup} {α β : Type} {k : Kit G} {g : Linking.Keep.Fix'} {N : ℕ} {m : ByteBlame.CoordRuns G} {z : Road.St G} {ω : Ledger G} {U U' : Finset (Party G)}

theorem WqM.mono {p} {Q Q' : α → Road.St G → Ledger G → Prop} (h : WqM k g N p z ω U Q) (u : ∀ a z ω, Q a z ω → Q' a z ω) : WqM k g N p z ω U Q' := by
  induction p generalizing z ω U with
  | ret a => exact u _ _ _ h
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨fun y z' r => ih _ (h.1 y z' r), fun y r => ih _ (h.2 y r)⟩, ih _ h, fun a z' e r => ih _ (h a z' e r), fun y r => ih _ (h y r)]
theorem WqM.more {p} {Q : α → Road.St G → Ledger G → Prop} (h : WqM k g N p z ω U Q) (e : U ⊆ U') : WqM k g N p z ω U' Q := by
  induction p generalizing z ω U U' with
  | ret a => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb) e
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨fun y z' r => ih _ (h.1 y z' r) e, fun y r => ih _ (h.2 y r) (union_subset_union_left e)⟩, ih _ h e,
      fun a z' u r => h a z' (e.trans u) r, fun y r => ih _ (h y r) e]
theorem WqM.bind {p} {f : α → HubbedM G β} {Q : β → Road.St G → Ledger G → Prop} (h : WqM k g N p z ω U fun a z' ω' => WpM k g N (f a) z' ω' Q) :
    WqM k g N (p.bind f) z ω U Q := by
  induction p generalizing z ω U with
  | ret a => exact WqM.more h (empty_subset _)
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨fun y z' r => ih _ (h.1 y z' r), fun y r => ih _ (h.2 y r)⟩, ih _ h, fun a z' e r => ih _ (h a z' e r), fun y r => ih _ (h y r)]
theorem WqM.up {p : Prog (Finding.Asked G) (Two ByteMove.Reply (Asks G)) α} {Q : α → Road.St G → Ledger G → Prop}
    (h : Wq k g p z U fun a z' _ => Q a z' ω) : WqM k g N (p.via fun z => .ask (.inl z) .ret) z ω U Q := by
  induction p generalizing z U with
  | ret a => exact h
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with x | _ | x
    exacts [⟨fun y z' r => ih _ (h.1 y z' r), fun y r => ih _ (h.2 y r)⟩, ih _ h, fun a z' e r => ih _ (h a z' e r)]
theorem WqM.steady {p} {I : Road.St G → Ledger G → Prop} (move : ∀ ω, Road.Steady k g (I · ω)) (note : ∀ z ω x y, I z ω → I z (noted g N z ω x y))
    (h : I z ω) : WqM k g N p z ω U fun (_ : α) => I := by
  induction p generalizing z ω U with
  | ret a => exact h
  | draw p f ih => exact fun b _ => ih b h
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨fun y z' r => ih _ (move ω x z y z' h r), fun _ _ => ih _ h⟩, ih _ h, fun a z' _ r => ih _ ((move ω).free r h),
      fun y _ => ih _ (note z ω x y h)]
theorem WqM.and {p} {Q Q' : α → Road.St G → Ledger G → Prop} (h : WqM k g N p z ω U Q) (h' : WqM k g N p z ω U Q') :
    WqM k g N p z ω U fun a z ω => Q a z ω ∧ Q' a z ω := by
  induction p generalizing z ω U with
  | ret a => exact ⟨h, h'⟩
  | draw p f ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨fun y z' r => ih _ (h.1 y z' r) (h'.1 y z' r), fun y r => ih _ (h.2 y r) (h'.2 y r)⟩, ih _ h h',
      fun a z' e r => ih _ (h a z' e r) (h' a z' e r), fun y r => ih _ (h y r) (h' y r)]
theorem wqM_erase {p : HubbedM G α} {Q : α → Road.St G → Prop} (h : Wq k g (p.via unmark) z U fun a z _ => Q a z) :
    WqM k g N p z ω U fun a z _ => Q a z := by
  induction p generalizing z ω U with
  | ret a => exact h
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with (x | _ | x) | _ | _ | _
    exacts [⟨fun y z' r => ih _ (h.1 y z' r), fun y r => ih _ (h.2 y r)⟩, ih _ h, fun a z' e r => ih _ (h a z' e r), fun _ _ => ih _ h,
      fun y r => by obtain ⟨v, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 r; exact ih _ (h v u),
      fun y r => by obtain ⟨v, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 r; exact ih _ (h v u)]
theorem WpM.mono {p} {Q Q' : α → Road.St G → Ledger G → Prop} (h : WpM k g N p z ω Q) (u : ∀ a z ω, Q a z ω → Q' a z ω) : WpM k g N p z ω Q' :=
  WqM.mono h u
theorem WpM.bind {p} {f : α → HubbedM G β} {Q : β → Road.St G → Ledger G → Prop} (h : WpM k g N p z ω fun a z' ω' => WpM k g N (f a) z' ω' Q) :
    WpM k g N (p.bind f) z ω Q := WqM.bind h
theorem WpM.up {p : Prog (Finding.Asked G) (Two ByteMove.Reply (Asks G)) α} {Q : α → Road.St G → Ledger G → Prop} (h : Wp k g p z fun a z' => Q a z' ω) :
    WpM k g N (p.via fun z => .ask (.inl z) .ret) z ω Q := WqM.up h
theorem WpM.steady {p} {I : Road.St G → Ledger G → Prop} (move : ∀ ω, Road.Steady k g (I · ω)) (note : ∀ z ω x y, I z ω → I z (noted g N z ω x y))
    (h : I z ω) : WpM k g N p z ω fun (_ : α) => I := WqM.steady move note h
variable {p : HubM G α} {Q Q' : α → ByteBlame.CoordRuns G → Road.St G → Ledger G → Prop}
theorem GivesM.mono (h : GivesM k g N p m z ω Q) (u : ∀ a m z ω, Q a m z ω → Q' a m z ω) : GivesM k g N p m z ω Q' :=
  WpM.mono h fun _ _ _ => u _ _ _ _
theorem GivesM.pure {a : α} (h : Q a m z ω) : GivesM k g N (Pure.pure a) m z ω Q := h
theorem GivesM.bind {f : α → HubM G β} {Q : β → ByteBlame.CoordRuns G → Road.St G → Ledger G → Prop}
    (h : GivesM k g N p m z ω fun a m' z' ω' => GivesM k g N (f a) m' z' ω' Q) : GivesM k g N (p >>= f) m z ω Q := WpM.bind h
theorem GivesM.up {p : ByteBlame.Coordinator G α} (h : Gives k g p m z fun a m' z' => Q a m' z' ω) : GivesM k g N (Finding.up p) m z ω Q := WpM.up h
theorem GivesM.then {p : ByteBlame.Coordinator G α} {f : α → HubM G β} {Q : β → ByteBlame.CoordRuns G → Road.St G → Ledger G → Prop}
    (h : Gives k g p m z fun a m' z' => GivesM k g N (f a) m' z' ω Q) : GivesM k g N (Finding.up p >>= f) m z ω Q := .bind (.up h)
theorem GivesM.mark {x : Mark G} {Q : x.Reply → ByteBlame.CoordRuns G → Road.St G → Ledger G → Prop} (h : ∀ y ∈ x.law.support, Q y m z (noted g N z ω x y)) :
    GivesM k g N (Finding.mark x) m z ω Q := h
theorem GivesM.ite {c : Prop} [Decidable c] {q : HubM G α} (a : c → GivesM k g N p m z ω Q) (b : ¬ c → GivesM k g N q m z ω Q) :
    GivesM k g N (if c then p else q) m z ω Q := by split_ifs with e; exacts [a e, b e]
theorem GivesM.and (h : GivesM k g N p m z ω Q) (h' : GivesM k g N p m z ω Q') :
    GivesM k g N p m z ω fun a m z ω => Q a m z ω ∧ Q' a m z ω := WqM.and h h'
theorem givesM_erase {Q : α → ByteBlame.CoordRuns G → Road.St G → Prop} (h : Gives k g (eraseH p) m z Q) :
    GivesM k g N p m z ω fun a m z _ => Q a m z := wqM_erase (p := p m) (Q := fun r => Q r.1 r.2) h
theorem all_gives {P : β → Prop} {p : ByteBlame.Coordinator G β} (h : All P p) : Gives k g p m z fun a _ _ => P a := by
  have := h m
  unfold Gives Wp
  generalize p m = x, (∅ : Finset (Party G)) = U at this ⊢
  induction x generalizing z U with
  | ret a => exact this
  | draw q f ih => exact fun b _ => ih b _ (this b)
  | ask x f ih =>
    rcases x with x | _ | x
    exacts [⟨fun y _ _ => ih _ _ (this _), fun _ _ => ih _ _ (this _)⟩, ih _ _ (this _), fun _ _ _ _ => ih _ _ (this _)]
end MoulinMajority.WithoutKeyFile.Gate.Empty
