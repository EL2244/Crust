import Sylvanite.Spec.Passwords.YardLive
import Sylvanite.Proof.Math.Passwords.WebLin
import Sylvanite.Proof.Math.Passwords.InstRaid
import Sylvanite.Proof.Math.Passwords.LiveKit
/-! The costs of the game of Yard itself. -/
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web Sylvanite.Comp

namespace Bill
variable {K St SK α β : Type} (shape : Bytes → Option Shape) {a : Price} {m n : ℕ}

theorem still_heard (r) : Deskly fun _ _ _ => Account.heard r := by
  rcases r with (_ | e) | a
  · exact .mk (.error none)
  · cases e <;> exact .mk (.error _)
  · unfold Account.heard; dsimp only; split_ifs; exacts [.pure' _, .mk (.error none)]

theorem faulty_cost {P : α → Prop} {c : Hon K St SK α} (h : Sp a P c n) (f) :
    Sp a (fun o => ∀ v, o.1 = some v → P v) (faulty c f) n := by
  induction c generalizing n f with
  | pure v => rintro _ ⟨⟩; exact h
  | sample p k ih => exact fun r e => ih r (h r e) f
  | query q k ih =>
    have this (f) : Sp a (fun o => ∀ v, o.1 = some v → P v) (.query q fun r => faulty (k r) f) n :=
      ⟨h.1, fun r e => ih r (h.2 r e) f⟩
    rcases q with _ | _ | _ | _
    case rand => simp only [faulty]; split; exacts [nofun, this _]
    case hard => simp only [faulty]; split; exacts [nofun, this _]
    all_goals exact this _

def SpA (a : Price) (P : α → Prop) (p : Web.Act K St SK α) (n : ℕ) : Prop :=
  ∀ d, Sp a (fun o => ∀ v, o.1 = .ok v → P v) (p.run d) n

theorem SpA.still {y : ∀ K St SK, Web.Act K St SK α} (h : Deskly y) : SpA a (fun _ => True) (y K St SK) 0 := fun d => by
  obtain ⟨g, h⟩ := h; rw [h]; exact fun _ _ => trivial
theorem SpA.party {P : α → Prop} {c : Party K St SK α} (h : SpP a P c n) : SpA a P (party c) n := fun d =>
  (faulty_cost h.run d.faults).map (by
    rintro ⟨_ | _ | _, _⟩ e v ⟨⟩
    exact e _ rfl) le_rfl
theorem SpA.guarded {P : α → Prop} {c : Party K St SK α} (h : SpP a P c n) : SpA a P (guarded c) n := fun d => by
  obtain ⟨g, e⟩ := still_reserved
  rw [guarded_split, act_bind, e, pure_bind]
  split
  swap; · exact nofun
  rw [act_bind, act_lift]
  refine SP.bind (m := n) (SP.map (T := fun o => ∃ r, o.1 = .ok r ∧ ∀ v, r = .ok v → P v) (SpA.party h _)
    (fun _ e => ⟨_, rfl, e⟩) le_rfl) ?_ le_rfl
  rintro ⟨_, ⟨_, _, _ | ⟨_ | _, _⟩, _⟩⟩ ⟨r, rfl, e⟩ <;> unfold settled <;>
    rcases r with (_ | (_|_|_|_|_|_|_|_)) | _ <;> exact e

theorem SpA.heard {P : α → Prop} (r) {f : Bytes → Web.Act K St SK α} (h : ∀ y, SpA a P (f y) n) :
    SpA a P (Account.heard r >>= f) n := fun d => by
  obtain ⟨g, e⟩ := still_heard r
  rw [act_bind, e, pure_bind]
  split
  exacts [h _ _, nofun]


theorem SpA.bind {P : α → Prop} {T : β → Prop} {p : Web.Act K St SK α} {f : α → Web.Act K St SK β} (h : SpA a P p m)
    (hf : ∀ v, P v → SpA a T (f v) (n - m)) (le : m ≤ n := by omega) : SpA a T (p >>= f) n := fun d => by
  rw [act_bind]
  refine SP.bind (h d) ?_ le
  rintro ⟨_ | v, d⟩ e
  exacts [nofun, hf v (e v rfl) d]
theorem SpA.zb {T : β → Prop} {y : ∀ K St SK, Web.Act K St SK α} {f : α → Web.Act K St SK β} (h : Deskly y)
    (hf : ∀ v, SpA a T (f v) n) : SpA a T (y K St SK >>= f) n := (SpA.still h).bind (fun v _ => hf v) (Nat.zero_le _)
theorem SpA.pure' {P : α → Prop} {v} (h : P v) : SpA a P (pure v : Web.Act K St SK α) n := fun _ _ e => by cases e; exact h
theorem SpA.throw' {P : α → Prop} (e) : SpA a P (throw e : Web.Act K St SK α) n := fun _ => nofun
theorem SpA.map {P : α → Prop} {T : β → Prop} {p : Web.Act K St SK α} {f : α → β} (h : SpA a P p m)
    (hf : ∀ v, P v → T (f v)) (le : m ≤ n := by omega) : SpA a T (f <$> p) n := by
  rw [map_eq_pure_bind]; exact h.bind (fun v e => .pure' (hf v e)) le
theorem SpA.ite {P : α → Prop} {c : Prop} [Decidable c] {p q : Web.Act K St SK α} (h : SpA a P p n) (h' : SpA a P q n) :
    SpA a P (if c then p else q) n := by split_ifs <;> assumption

theorem enrol_cost' (w : Web K) (y pw) {k : Option Bytes} (hk : ∀ z ∈ k, z.length ≤ 32) :
    SpP a (fun o => o.2.1.states.length ≤ 2 ∧ o.2.2.length ≤ 32) (enrol shape w y pw k : Party K St SK _) ((a.rand * 2 + a.block * 2 + a.start * 2)) := by
  cases k with
  | some z => exact (enrol_cost shape ..).mono fun _ e => ⟨e.1, e.2 ▸ hk z rfl⟩
  | none =>
    exact SpP.bind (SpP.rand 32) fun z e => SpP.mono (enrol_cost shape w y pw (s := z)) fun _ e' => ⟨e'.1, e'.2 ▸ e.le⟩


def job : Account.Job St → Prop
  | .check p .. => p.states.length ≤ 2
  | .set p s _ => p.states.length ≤ 2 ∧ s.length ≤ 32
def slim : Account.Next St → Prop | .send _ j => job j | .passed n => n.secret.length ≤ 32 | .done _ => True

def opening (a : Price) : ℕ := a.rand * 2 + a.block * 2 + a.start * 2
def closing (a : Price) : ℕ := a.fin * 2 + a.block * 4 + a.hard + a.rand

variable (w : Web K)
theorem set_cost (y pw o) {k : Option Bytes} (hk : ∀ z ∈ k, z.length ≤ 32) :
    SpA a slim (Account.set shape w y pw k o : Web.Act K St SK _) (opening a) :=
  (SpA.party (enrol_cost' shape w y pw hk)).map (fun _ e => e) le_rfl

theorem test_cost (y pw new) : SpA a slim (Account.test shape w y pw new : Web.Act K St SK _) (opening a) := by
  have v (r) {f : _ → Account.Next St} (h : ∀ o : Bytes × Waiting St × Bool, o.2.1.states.length ≤ 2 → slim (f o)) :
      SpA a slim (f <$> party (verify shape w y pw r) : Web.Act K St SK _) (opening a) :=
    (SpA.party (verify_cost shape ..)).map (fun o e => h o (e.trans one_le_two)) (by unfold opening; omega)
  unfold Account.test
  refine .zb (.lookup' y) ?_
  rintro (_ | b)
  · exact v _ fun _ e => e
  dsimp only
  cases Record.read.all b
  · exact .throw' _
  exact .ite (v _ fun _ e => e) ((SpA.party (SpP.lift _)).bind (fun _ _ => v _ fun _ e => e) (Nat.zero_le _))

theorem begin_cost (q) : SpA a slim (Account.begin shape w q : Web.Act K St SK _) (opening a) := by
  unfold Account.begin
  cases q <;> dsimp only <;> split_ifs
  all_goals first
    | exact SpA.bind (P := fun _ => False) (m := 0) (.throw' _) nofun (Nat.zero_le _)
    | exact .zb .ready' fun _ => test_cost shape w _ _ _
    | exact .zb .ready' fun _ => .zb (.lookup' _) fun _ => .ite (.throw' _) (set_cost shape w _ _ _ (by simp))

theorem renew_cost {x : Account.Renewal} (h : x.secret.length ≤ 32) :
    SpA a slim (Account.renew shape w x : Web.Act K St SK _) (opening a) := by
  refine .zb .ready' fun _ => ?_
  cases x.handle
  · exact set_cost shape w _ _ _ fun _ e => by cases e; exact h
  · exact (SpA.party (rekey_cost shape ..)).map (fun _ e => ⟨e.1, e.2 ▸ h⟩) (by unfold opening; omega)

theorem resume_cost (r) {j : Account.Job St} (h : job j) :
    SpA a slim (Account.resume r j : Web.Act K St SK _) (closing a) := by
  cases j with
  | check p rec new moves =>
    refine .heard r fun _ => (SpA.guarded (verified_cost 2 _ _ h)).bind (fun o e => ?_) (by unfold closing; omega)
    cases rec
    · exact .throw' _
    refine .zb (.lookup' _) fun _ => ?_
    dsimp only
    split_ifs
    all_goals first
      | exact SpA.bind (P := fun _ => False) (m := 0) (.throw' _) nofun (Nat.zero_le _)
      | exact .pure' (by cases new <;> exact (by first | exact e | trivial))
  | set p s old =>
    exact .heard r fun _ => (SpA.guarded (enrolled_cost 2 _ h.1 h.2)).bind
      (fun _ _ => .zb (.swap' ..) fun _ => .pure' trivial) (by unfold closing; omega)
end Bill
open Bill

variable [Raid.Channel] {K St SK α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes) {a : Price} {n : ℕ}

def Op.cost (a : Price) : Op → ℕ
  | .key => a.gen + a.load
  | .load .. => a.load
  | .corrupt _ => a.corrupt
  | .send .. => a.block * 4 + a.eval * 2
  | .enrol .. | .check .. | .change .. | .renew .. => opening a
  | .answer .. => a.block * 4 + a.eval * 2 + closing a
  | _ => 0

structure State.Slim (s : State K St SK) : Prop where
  book : s.book.Small
  jobs : ∀ j, some j ∈ s.jobs → job j.1
  renewals : ∀ x, some x ∈ s.renewals → x.1.secret.length ≤ 32

namespace State.Slim
variable {s : State K St SK} (h : s.Slim)
include h
omit [Raid.Channel] in
theorem run (d) {p} (hp : SpA a slim p n) (m x) : Sp a (·.2.Slim) (s.run d p m x) n := by
  refine (hp _).map ?_ le_rfl
  rintro ⟨_ | _ | _ | _, b⟩ e
  · exact ⟨h.1, h.2, h.3⟩
  rotate_right
  · exact ⟨h.1, h.2, h.3⟩
  · exact ⟨h.1, fun j m => (List.mem_append.1 m).elim (h.2 j) fun m => by
      cases List.mem_singleton.1 m; exact e _ rfl, h.3⟩
  · exact ⟨h.1, h.2, fun j m => (List.mem_append.1 m).elim (h.3 j) fun m => by
      cases List.mem_singleton.1 m; exact e _ rfl⟩

omit [Raid.Channel] in
theorem start (c d) {p} (hp : ∀ w, SpA a slim (p w) n) (m x) : Sp a (·.2.Slim) (s.start tenant c d p m x) n := by
  refine SP.bind (m := 0) (web_cost _ _).run ?_ (Nat.zero_le _)
  rintro (_ | w) _
  exacts [h, h.run d (hp w) m x]

omit [Raid.Channel] in
theorem reply (d j) {x : Account.Job St} (hx : job x) (y r g k) :
    Sp a (·.2.Slim) (s.reply tenant d j x y r g k) (closing a) := by
  refine SP.bind (State.Slim.run ?_ d (resume_cost r hx) _ _) (fun o e => SP.pure' ⟨e.1, e.2, e.3⟩) le_rfl
  exact ⟨h.1, fun z m => (List.mem_or_eq_of_mem_set m).elim (h.2 z) nofun, h.3⟩

theorem raid (q) : Sp a (·.2.Slim) (s.raid shape rates q) (q.cost a) :=
  (Raid.Site.step_cost shape rates h.1 false q).map (fun _ e => ⟨e, h.2, h.3⟩) le_rfl

theorem step (q) : Sp a (·.2.Slim) (State.step shape rates tenant q s) (q.cost a) := by
  cases q <;> simp only [State.step, Op.cost]
  · exact h.raid shape rates .key
  · exact h.raid shape rates (.load ..)
  · exact h.raid shape rates (.corrupt _)
  · split_ifs
    exacts [h.raid shape rates (.draw _), h]
  · exact h.raid shape rates (.send ..)
  · cases s.word _
    exacts [h, h.start tenant _ _ (fun w => begin_cost shape w _) _ _]
  · cases s.word _
    exacts [h, h.start tenant _ _ (fun w => begin_cost shape w _) _ _]
  · generalize Option.bind _ _ = x
    cases x
    exacts [h, h.start tenant _ _ (fun w => begin_cost shape w _) _ _]
  · rename_i d j src k
    rcases e : s.jobs[j]?.join with _ | ⟨x, y⟩
    · exact h
    have hx := h.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
    cases src
    · exact (h.raid shape rates (.send ..)).bind (fun o e => (e.reply tenant d j hx ..).map (fun _ e => e)
        (by simp [Raid.Op.cost])) (by simp [Raid.Op.cost])
    · exact .ite (fun _ => (h.reply tenant d j hx ..).map (fun _ e => e) (by omega)) fun _ => h
    · exact (h.reply tenant d j hx ..).map (fun _ e => e) (by omega)
  · rename_i c d i
    rcases e : s.renewals[i]?.join with _ | x
    · exact h
    have h' : State.Slim { s with renewals := s.renewals.set i none } :=
      ⟨h.1, h.2, fun z m => (List.mem_or_eq_of_mem_set m).elim (h.3 z) nofun⟩
    refine h'.start tenant _ _
      (fun w => renew_cost shape w ?_) _ _
    exact h.3 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
  · refine SP.pure' ?_
    dsimp only
    split
    exacts [⟨h.1, h.2, h.3⟩, h]
  · exact ⟨h.1, h.2, h.3⟩
  · rename_i i
    refine SP.pure' ?_
    dsimp only
    cases s.past[i]?
    exacts [h, ⟨h.1, h.2, h.3⟩]
end State.Slim

noncomputable def yard_covered (win : ∀ {K St SK}, α → State K St SK → Prop) (U) :
    Covered (yard shape rates tenant win) Op.weights U where
  v := Op.cost
  u _ := 0
  costed a :=
    { I := fun _ s => s.Slim, init := ⟨⟨by simp, by simp⟩, by simp, by simp⟩
      step := fun q _ _ h => h.step shape rates tenant q, tick := fun _ _ _ h => h }
  u_le _ := Nat.zero_le _
  none q := by cases q <;> simp [Op.cost, opening, closing]
  gen q := by cases q <;> simp [Op.cost, opening, closing, Op.weights]
  eval q := by cases q <;> simp [Op.cost, opening, closing, Op.weights, Raid.Op.weights]
  load q := by cases q <;> simp [Op.cost, opening, closing, Op.weights, Raid.Op.weights]
  start q := by cases q <;> simp [Op.cost, opening, closing, Op.weights, Raid.Op.weights, Op.runs]
  fin q := by cases q <;> simp [Op.cost, opening, closing, Op.weights, Raid.Op.weights, Op.runs]
  corrupt q := by cases q <;> simp [Op.cost, opening, closing, Op.weights, Raid.Op.weights]
  block q := by cases q <;> simp [Op.cost, opening, closing, Op.weights, Raid.Op.weights]

noncomputable def failing_covered (firm U) : Covered (failing shape rates tenant firm) Op.weights U :=
  (yard_covered shape rates tenant _ U).watch

end Sylvanite.Pw.Yard
