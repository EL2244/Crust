import Block.Requests.Statement
import Block.Proof.Many.Moves
/-! # One step of one attempt -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {i k : ℕ} {m : Machine} {o : Order} {a : Slot} {α : Type}

abbrev Acts := List (Act rounds Val F)
def catcher : (c : PCall) → Acts → Ora (PAns c × Acts)
  | .inl (.inl z), l => (·, l) <$> call z
  | .inl (.inr (.name ..)), l => pure ((), l)
  | .inl (.inr (.fetch ..)), l => pure (none, l)
  | .inl (.inr (.join _)), l => pure ((), l)
  | .inl (.inr (.coin _)), l => pure (none, l)
  | .inr y, l => pure (Act.idle (τ := τ) y, l ++ [y])
theorem caught_eq (p : Machine.Result) : caught p = (fun r => (r.2, r.1.2)) <$> p.serve catcher [] := by
  unfold caught; congr
def Shape : List Reply → Option Pick → Prop
  | [], c => c = none
  | [.W _], c | [.v _, .W _], c => c.isSome
  | _, _ => False
def Fits : List Reply → Prop | [.W _] | [.v _, .W _] | [.sum _, .v _, .W _] => True | _ => False
/-- The attempt has ended, or it has taken in the view of the request. -/
def Ahead (o : Order) (a : Slot) (ρ : Option Run) : Prop :=
  ρ = none ∨ ∃ c, ρ = some (.online o.sid a o.msg c (o.view.map (·.at a))) ∧ Shape o.view c
def place (o : Order) (b : Loaded) (a : Slot) : rounds.At := Round.single ⟨o, [], b.task, [.loaded b.D b.dw]⟩ a
structure Turn (Go : Prop) (k : ℕ) (o : Order) (a : Slot) (m : Machine) (r : Acts × Machine) : Prop where
  got : r.2.got = m.got
  stored : r.2.stored = m.stored
  loaded : r.2.loaded = m.loaded
  runs : ∀ k', k' ≠ k → r.2.runs k' = m.runs k'
  go : Go → Ahead o a (r.2.runs k)
  stop : ¬ Go → r = ([], m)
  acts : (r.1 = [] ∧ r.2.spent = m.spent ∧ (Go → r.2.runs k = none)) ∨ ∃ b v pre, m.loaded o.sid = some b ∧ r.1 = pre ++ [.send (place o b a) v] ∧
    (pre = [] ∨ ∃ q, pre = [.follow q]) ∧ r.2.spent = insert (o.sid, a) m.spent ∧ (o.view ≠ [] → m.runs k ≠ none)
/-- The calls of an attempt. -/
def Mild : PCall → Prop | .inl (.inl _) | .inr (.send ..) | .inr (.follow _) => True | _ => False
def NoKey (r r' : Res) : Prop := r = r' ∧ ∀ y, .key y ∉ r.1.2
theorem catch_plain {P : Res × Acts → Prop} {q : Party α} (c : q.Calls Tw.isOra 0) {f : α → Machine.Result} {l}
    (h : ∀ x, Leaves P ((f x).serve catcher l)) : Leaves P ((q >>= f).serve catcher l) := by
  induction q with
  | ret x => exact h x
  | draw d q ih => exact fun b => ih b (c b)
  | ask x q ih =>
    rcases x with (z | _) | _
    · exact fun r => ih r (c.2 r)
    all_goals exact absurd c.1 (Nat.not_succ_le_zero 0)
theorem calls_digest (pk msg) : (digest (ora <| .hash ·) pk msg).Calls Tw.isOra 0 := Prog.Calls.digest (k := 0) (fun _ => Tw.calls_ora _) _ _
theorem calls_openV (x : Attempt) (f ρ d A mu W) : (x.openV f (ora <| .hash ·) ρ d A mu W).Calls Tw.isOra 0 :=
  Prog.Calls.bind_le (calls_pick (a := 0) (fun _ => Tw.calls_ora _) _ _ _) (fun _ => .pure _ 0) le_rfl
theorem mild_online (sid a msg c L) : Twin Mild (fun _ _ => True) NoKey (m.online i k sid a msg c L) (m.online i k sid a msg c L) := by
  have q {m : Machine} : Twin Mild (fun _ _ => True) NoKey m.quiet m.quiet := .ret ⟨rfl, nofun⟩
  have o {z} {f : z.Answer → Machine.Result} (h : ∀ r, Twin Mild (fun _ _ => True) NoKey (f r) (f r)) :
      Twin Mild (fun _ _ => True) NoKey (ora z >>= f) (ora z >>= f) := by
    refine .ask _ trivial fun r _ => ?_; exact h r
  have pl (x) (e : Tw.isOra x = false) : Mild x := by rcases x with (_ | _) | _ <;> trivial
  unfold Machine.online
  cases m.loaded sid with
  | none => exact q
  | some b =>
    refine o fun _ => ?_
    dsimp only
    split
    · exact .ask _ trivial fun _ _ => .ask _ trivial fun _ _ => .ret ⟨rfl, by simp⟩
    · refine .plain (calls_digest ..) pl fun _ => .plain (calls_openV ..) pl fun r => ?_
      split; exacts [.ask _ trivial fun _ _ => q, q]
    · exact .ask _ trivial fun _ _ => q
    · exact .ask _ trivial fun _ _ => q
    · exact q
theorem set_other (ρ k') (e : k' ≠ k) : (m.set k ρ).runs k' = m.runs k' := update_of_ne e ..
theorem set_self (ρ) : (m.set k ρ).runs k = ρ := update_self ..
theorem turn_start {h S Go} (hG : Go ↔ ∃ b ∈ m.loaded o.sid, b.hold = h ∧ b.task.S = S) (v : o.view = []) (fresh : (o.sid, a) ∉ m.spent) :
    let p := m.step i k (.inl (.sign ⟨h, S, o.msg, .attempt o.sid a⟩))
    Leaves (Turn Go k o a m) (caught p) ∧ Twin Mild (fun _ _ => True) NoKey p p := by
  simp only [Machine.step, Machine.start]
  split_ifs with c
  · refine ⟨?_, mild_online ..⟩
    have g := hG.2 c.1
    obtain ⟨⟨b, l, hb⟩, -⟩ := c
    rw [caught_eq]; unfold Machine.online
    rw [show Machine.loaded _ o.sid = some b from l]
    exact fun _ => ⟨rfl, rfl, rfl, set_other _, fun _ => .inr ⟨none, by rw [v]; exact set_self _, by rw [v]; rfl⟩, fun n => (n g).elim,
      .inr ⟨b, _, [.follow b.run], l, by simp only [place, Round.single, v]; rfl, .inr ⟨_, rfl⟩, rfl, fun n => (n v).elim⟩⟩
  · have n : ¬ Go := fun e => c ⟨hG.1 e, fresh⟩
    exact ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, fun e => (n e).elim, fun _ => rfl, .inl ⟨rfl, rfl, fun e => (n e).elim⟩⟩, .ret ⟨rfl, nofun⟩⟩
attribute [local irreducible] digest Attempt.openV in
theorem turn_next {y V Go} (hG : Go ↔ Fits o.view ∧ m.loaded o.sid ≠ none) (v : o.view = y :: V) (was : Ahead { o with view := V } a (m.runs k))
    (spent : m.runs k ≠ none → (o.sid, a) ∈ m.spent) : let p := m.step i k (.inr (y.at a))
    Leaves (Turn Go k o a m) (caught p) ∧ Twin Mild (fun _ _ => True) NoKey p p := by
  rcases was with e | ⟨c, e, sh⟩
  · simp only [Machine.step, e]
    exact ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => .inl e, fun _ => rfl, .inl ⟨rfl, rfl, fun _ => e⟩⟩, .ret ⟨rfl, nofun⟩⟩
  simp only [Machine.step, e]
  refine ⟨?_, mild_online ..⟩
  have sp := (Set.insert_eq_of_mem (spent (e ▸ nofun))).symm
  have quiet (n : ¬ Go) : Turn Go k o a m ([], m) :=
    ⟨rfl, rfl, rfl, fun _ _ => rfl, fun g => (n g).elim, fun _ => rfl, .inl ⟨rfl, rfl, fun g => (n g).elim⟩⟩
  rw [caught_eq]; unfold Machine.online
  cases l : m.loaded o.sid with
  | none => exact quiet fun g => (hG.1 g).2 l
  | some b =>
    have yes (f : Fits o.view) : Go := hG.2 ⟨f, l ▸ nofun⟩
    have go (f : Fits o.view) {x ρ} (h : Ahead o a ρ) : Turn Go k o a m ([.send (place o b a) x], m.set k ρ) :=
      ⟨rfl, rfl, rfl, set_other _, fun _ => (set_self ρ).symm ▸ h, fun n => (n (yes f)).elim,
        .inr ⟨b, x, [], l, rfl, .inl rfl, sp, fun _ => e ▸ nofun⟩⟩
    have no (n : ¬ Fits o.view) : Turn Go k o a m ([], m) := quiet fun g => n (hG.1 g).1
    refine Leaves.map _ fun A => ?_
    obtain ⟨sid, list, once, msg, view⟩ := o
    cases v
    rcases V with _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _ | _⟩⟩ <;> first | cases sh | skip
    · cases y
      · refine catch_plain (calls_digest ..) fun _ => catch_plain (calls_openV ..) fun r => ?_
        rcases r with _ | ⟨p, x⟩
        · exact ⟨rfl, rfl, rfl, set_other _, fun _ => .inl (set_self _), fun n => (n (yes trivial)).elim, .inl ⟨rfl, rfl, fun _ => set_self _⟩⟩
        · exact go trivial (.inr ⟨some p, rfl, rfl⟩)
      all_goals exact no id
    · obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 sh
      cases y; exacts [no id, go trivial (.inr ⟨some p, rfl, rfl⟩), no id]
    · obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 sh
      cases y; exacts [no id, no id, go trivial (.inl rfl)]
end Block.Requests
