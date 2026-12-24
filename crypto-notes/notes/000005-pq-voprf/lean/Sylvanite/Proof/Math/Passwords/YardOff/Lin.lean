import Sylvanite.Spec.Passwords.YardOffline
import Sylvanite.Proof.Math.Passwords.Yard.Lin
import Sylvanite.Proof.Math.Passwords.Yard.Costs
import Sylvanite.Proof.Math.Passwords.Aided.Raid
/-! The game with counts is linear and covered by its weights. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable [Raid.Channel] {K St SK α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)

def State.ticked (m : ℕ) (s : State K St SK) : State K St SK := { s with book := s.book.ticked m }

theorem yardOff_linear (win : ∀ {K St SK}, α → State K St SK → Prop)
    (hw : ∀ {K St SK K' St' SK'} (f : K → K') (g : St → St') (h : SK → SK') a s, win a (s.map f g h) ↔ win a s) :
    (yardOff shape rates tenant win).Linear :=
  (yardShaped shape rates tenant win).charged _ _ (yard_init shape rates tenant win) (yard_step shape rates tenant win)
    (fun _ _ _ => rfl) (fun _ _ => rfl) fun F a s => by classical exact decide_eq_decide.2 (hw ..)

theorem guessingOff_linear (off g p) : (guessingOff shape rates tenant off g p).Linear :=
  yardOff_linear shape rates tenant _ fun _ _ _ _ _ =>
    and_congr .rfl (and_congr (Raid.Site.fair_map ..) Option.map_eq_none_iff)
theorem forgingOff_linear (off g p) : (forgingOff shape rates tenant off g p).Linear :=
  yardOff_linear shape rates tenant _ fun f g h _ s => by
    change (∃ b ∈ s.first.map _, _) ↔ _
    cases s.first <;> simp [Raid.Site.fair_map]

/-! ### Costs -/
variable {a : Price}

def JobSmall : Account.Job St → Prop
  | .check p .. => p.states.length ≤ 2
  | .set p k _ => p.states.length ≤ 2 ∧ k.length ≤ 32
def NextSmall : Account.Next St → Prop | .send _ j => JobSmall j | .passed n => n.secret.length ≤ 32 | .done _ => True
def State.Small (s : State K St SK) : Prop :=
  s.book.Small ∧ (∀ j, some j ∈ s.jobs → JobSmall j.1) ∧ ∀ n, some n ∈ s.renewals → n.1.secret.length ≤ 32

def Op.outlay (a : Price) : Op → ℕ
  | .key => a.gen + a.load
  | .load .. => a.load
  | .corrupt _ => a.corrupt
  | .send .. => a.block * 4 + a.eval * 2
  | .enrol .. | .check .. | .change .. | .renew .. => a.rand * 2 + a.block * 2 + a.start * 2
  | .answer .. => a.block * 8 + a.eval * 2 + a.fin * 2 + a.hard + a.rand
  | _ => 0

omit [Raid.Channel] in
theorem SpA.bind {β γ} {P : β → Prop} {T : γ → Prop} {p : Web.Act K St SK β} {f : β → Web.Act K St SK γ} {m n} (h : SpA a P p m)
    (hf : ∀ v, P v → SpA a T (f v) (n - m)) (le : m ≤ n := by omega) : SpA a T (p >>= f) n := fun d => by
  rw [act_bind]
  refine SP.bind (h d) ?_ le
  rintro ⟨_ | v, t⟩ e
  exacts [fun _ => nofun, hf v (e v rfl) t]
omit [Raid.Channel] in
theorem SpA.zb {β γ} {T : γ → Prop} {y : ∀ K St SK, Web.Act K St SK β} {f : β → Web.Act K St SK γ} {n} (h : Deskly y)
    (hf : ∀ v, SpA a T (f v) n) : SpA a T (y K St SK >>= f) n := (SpA.still h).bind fun v _ => hf v
omit [Raid.Channel] in
theorem SpA.throw' {β} {T : β → Prop} (e n) : SpA a T (throw e : Web.Act K St SK β) n := fun _ => by exact fun _ => nofun
omit [Raid.Channel] in
theorem SpA.pure' {β} {T : β → Prop} {v n} (h : T v) : SpA a T (pure v : Web.Act K St SK β) n := fun _ => by
  rintro _ ⟨⟩; exact h
omit [Raid.Channel] in
theorem SpA.map {β γ} {P : β → Prop} {T : γ → Prop} {p : Web.Act K St SK β} {f : β → γ} {m n} (h : SpA a P p m)
    (hf : ∀ v, P v → T (f v)) (le : m ≤ n := by omega) : SpA a T (f <$> p) n := by
  rw [map_eq_pure_bind]; exact h.bind (fun v e => .pure' (hf v e)) le

omit [Raid.Channel] in
theorem set_small (w : Web K) (y pw old) {k : Option Bytes} (hk : ∀ z ∈ k, z.length ≤ 32) :
    SpA a NextSmall (Account.set shape w y pw k old : Web.Act K St SK _) (a.rand * 2 + a.block * 2 + a.start * 2) :=
  (SpA.party (enrol_cost' shape w y pw hk)).map fun _ e => e

omit [Raid.Channel] in
theorem test_small (w : Web K) (y pw new) :
    SpA a NextSmall (Account.test shape w y pw new : Web.Act K St SK _) (a.rand * 2 + a.block * 2 + a.start * 2) := by
  have v (r) {f : Bytes × Waiting St × Bool → Account.Next St} (hf : ∀ o, o.2.1.states.length ≤ 1 → NextSmall (f o)) :
      SpA a NextSmall (f <$> party (verify shape w y pw r) : Web.Act K St SK _) (a.rand * 2 + a.block * 2 + a.start * 2) :=
    (SpA.party (verify_cost shape ..)).map hf
  refine SpA.zb (.lookup' _) fun r => ?_
  rcases r with _ | b
  · exact v _ fun _ e => e.trans one_le_two
  dsimp only
  split
  · split
    · exact v _ fun _ e => e.trans one_le_two
    · exact SpA.zb (Account.still_lift _) fun _ => v _ fun _ e => e.trans one_le_two
  · exact .throw' _ _

omit [Raid.Channel] in
theorem begin_small (w : Web K) (q) :
    SpA a NextSmall (Account.begin shape w q : Web.Act K St SK _) (a.rand * 2 + a.block * 2 + a.start * 2) := by
  have i {c : Prop} [Decidable c] {f : Unit → Web.Act K St SK (Account.Next St)} {x n} (h : SpA a NextSmall x n) :
      SpA a NextSmall (if c then fail .malformed >>= f else x) n := by
    split
    exacts [(SpA.throw' (T := fun _ => False) _ 0).bind nofun, h]
  cases q <;> refine i (SpA.zb .ready' fun _ => ?_)
  · refine SpA.zb (.lookup' _) fun _ => ?_
    split
    exacts [.throw' _ _, set_small shape _ _ _ _ nofun]
  all_goals exact test_small shape _ _ _ _

omit [Raid.Channel] in
theorem renew_small (w : Web K) {n : Account.Renewal} (h : n.secret.length ≤ 32) :
    SpA a NextSmall (Account.renew shape w n : Web.Act K St SK _) (a.rand * 2 + a.block * 2 + a.start * 2) := by
  refine SpA.zb .ready' fun _ => ?_
  cases n.handle
  · exact set_small shape _ _ _ _ (by rintro _ ⟨⟩; exact h)
  · exact (SpA.party (rekey_cost shape ..)).map fun _ e => ⟨e.1, (congrArg List.length e.2).trans_le h⟩

omit [Raid.Channel] in
theorem resume_small (r) {j : Account.Job St} (h : JobSmall j) :
    SpA a NextSmall (Account.resume r j : Web.Act K St SK _) (a.fin * 2 + a.block * 4 + a.hard + a.rand) := by
  cases j
  · refine SpA.heard r fun _ => (SpA.guarded (verified_cost 2 _ _ h)).bind fun o e => ?_
    split
    swap; · exact .throw' _ _
    refine SpA.zb (.lookup' _) fun _ => ?_
    dsimp only
    split
    · exact (SpA.throw' (T := fun _ => False) _ 0).bind nofun
    · refine .pure' ?_
      have z (new : Option Bytes) (f : Bytes → Account.Next St) (h : ∀ x, NextSmall (f x)) :
          NextSmall (new.elim (.done o.secret) f) := by cases new; exacts [trivial, h _]
      exact z _ _ fun _ => e
  · exact SpA.heard r fun _ => (SpA.guarded (enrolled_cost 2 _ h.1 h.2)).bind fun _ _ => SpA.zb (.swap' ..) fun _ => .pure' trivial

namespace State
variable {s : State K St SK} (h : s.Small)
include h

omit [Raid.Channel] in
theorem run_cost (d) {p n} (hp : SpA a NextSmall p n) (m x) : Sp a (·.2.Small) (s.run d p m x) n := by
  refine SP.map (hp _) ?_ le_rfl
  rintro ⟨_ | _ | _ | _, _⟩ e
  · exact h
  · exact ⟨h.1, fun j m => (List.mem_append.1 m).elim (h.2.1 j) fun m => by cases List.mem_singleton.1 m; exact e _ rfl, h.2.2⟩
  · exact ⟨h.1, h.2.1, fun j m => (List.mem_append.1 m).elim (h.2.2 j) fun m => by cases List.mem_singleton.1 m; exact e _ rfl⟩
  · exact h

omit [Raid.Channel] in
theorem start_cost (c d) {p n} (hp : ∀ w, SpA a NextSmall (p w) n) (m x) : Sp a (·.2.Small) (s.start tenant c d p m x) n := by
  refine SP.bind (m := 0) (web_cost _ _).run ?_
  rintro (_ | w) -
  exacts [h, run_cost h d (hp w) ..]

omit [Raid.Channel] in
theorem reply_cost (d) {j job x} (e : JobSmall job) (r g k) :
    Sp a (·.2.Small) (s.reply tenant d j job x r g k) (a.fin * 2 + a.block * 4 + a.hard + a.rand) :=
  SP.bind (run_cost (s := { s with records := _, jobs := s.jobs.set j none })
    ⟨h.1, fun z m => h.2.1 z ((List.mem_or_eq_of_mem_set m).resolve_right (by simp)), h.2.2⟩ d (resume_small r e) ..)
    (fun _ e => e) le_rfl

theorem raid_cost (q) : Sp a (·.2.Small) (s.raid shape rates q) (q.cost a) :=
  (Raid.Site.step_cost shape rates h.1 false q).map (fun _ e => ⟨e, h.2⟩) le_rfl

theorem step_cost (q) : Sp a (·.2.Small) (State.step shape rates tenant q s) (q.outlay a) := by
  cases q <;> dsimp only [State.step]
  case key => exact raid_cost shape rates h .key
  case load p r => exact raid_cost shape rates h (.load p r)
  case corrupt i => exact raid_cost shape rates h (.corrupt i)
  case send t m n => exact raid_cost shape rates h (.send t m n)
  case draw D => split; exacts [raid_cost shape rates h (.draw D), h]
  case enrol _ _ _ pw | check _ _ _ pw =>
    cases s.word pw
    exacts [h, start_cost tenant h _ _ (fun _ => begin_small shape _ _) ..]
  case change =>
    generalize Option.bind _ _ = x
    cases x
    exacts [h, start_cost tenant h _ _ (fun _ => begin_small shape _ _) ..]
  case renew c d i =>
    rcases e : s.renewals[i]?.join with _ | n
    · exact h
    exact start_cost tenant (s := { s with renewals := s.renewals.set i none })
      ⟨h.1, h.2.1, fun z m => h.2.2 z ((List.mem_or_eq_of_mem_set m).resolve_right (by simp))⟩ _ _ (fun _ =>
        renew_small shape _ (h.2.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e)))) ..
  case answer d j src k =>
    rcases e : s.jobs[j]?.join with _ | ⟨job, x⟩
    · exact h
    have z := h.2.1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
    simp only [Option.elim_some, Op.outlay]
    cases src <;> dsimp only
    · exact (raid_cost shape rates h (.send ..)).bind (fun _ e => (reply_cost tenant e _ z ..).map (fun _ e => e)
        (by simp only [Raid.Op.cost]; omega)) (by simp only [Raid.Op.cost]; omega)
    · exact .ite (fun _ => (reply_cost tenant h _ z ..).map fun _ e => e) fun _ => h
    · exact (reply_cost tenant h _ z ..).map fun _ e => e
  case steal y => show Small _; split <;> exact h
  case plant => exact h
  case restore i => show Small _; cases s.past[i]? <;> exact h
end State

noncomputable def yardOff_covered (win : ∀ {K St SK}, α → State K St SK → Prop) (U) :
    Covered (yardOff shape rates tenant win) Op.weights U where
  v := Op.outlay
  u _ := 0
  costed a :=
    { I := fun _ s => s.Small
      init := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
      step := fun q _ s h => State.step_cost shape rates tenant (s := s.ticked q.toll) h q
      tick := fun _ _ _ h => h }
  u_le _ := Nat.zero_le _
  none q := by cases q <;> simp [Op.outlay]
  gen q := by cases q <;> simp [Op.outlay, Op.weights]
  eval q := by cases q <;> simp [Op.outlay, Op.weights, Raid.Op.weights]
  load q := by cases q <;> simp [Op.outlay, Op.weights, Raid.Op.weights]
  start q := by cases q <;> simp [Op.outlay, Op.weights, Raid.Op.weights, Op.runs]
  fin q := by cases q <;> simp [Op.outlay, Op.weights, Raid.Op.weights, Op.runs]
  corrupt q := by cases q <;> simp [Op.outlay, Op.weights, Raid.Op.weights]
  block q := by cases q <;> simp [Op.outlay, Op.weights, Raid.Op.weights]

end Sylvanite.Pw.Yard
