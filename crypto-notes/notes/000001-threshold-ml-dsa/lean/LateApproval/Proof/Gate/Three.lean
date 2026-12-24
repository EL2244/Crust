import LateApproval.Proof.Gate
import LateApproval.Statement.Three
import MoulinTables.Proof.Use.Keeps

/-! # Three rounds: what the gate keeps, and the order of the notions -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Book
open MoulinTables.Wire (sent done)
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ} {B B' : Book p} {G : Gate p}

theorem leaves_length {X α β : Type} {R : X → Type} (f : α → Prog X R β) (l : List α) : Leaves (fun b => b.length = l.length) (l.mapM f) := by
  induction l with
  | nil => exact rfl
  | cons a l ih => rw [List.mapM_cons]; exact Ends.seq _ fun b => Ends.after ih fun c e => congrArg (· + 1) e

theorem leaves_ite {X α : Type} {R : X → Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Prog X R α} (ha : c → Leaves P a) (hb : ¬ c → Leaves P b) :
    Leaves P (if c then a else b) := by split_ifs with h; exacts [ha h, hb h]

/-- The signers are `T` preparers. -/
def Sized (l : Listing p) : Prop := l.signers ⊆ p.preparers ∧ #l.signers = p.T
/-- What one call does to the views and the open lists: nothing but forgetting, a List, or a later request. -/
inductive Effect (B : Book p) (x : Call p) (r : x.Reply) (B' : Book p) : Prop
  | quiet (no : door.joins x r = none) (called : B'.called = B.called) (lists : ∀ j n o, B'.lists j n = some o → B.lists j n = some o)
  | list (j l) (yes : door.joins x r = some (j, l)) (sized : Sized l) (called : B'.called = (B.listed j l).called) (lists : B'.lists = (B.listed j l).lists)
  | step (j n toss reply more o chals) (e : x = .step j n toss reply more) (ho : B.lists j n = some o) (len : reply.length = o.chals.length - o.sent)
      (hc : chals.length = more) (called : B'.called = (B.stepped j n o toss reply more chals).called)
      (lists : B'.lists = (B.stepped j n o toss reply more chals).lists)
theorem left {j n keep l m o} (e : (B.leave j n keep).lists l m = some o) : B.lists l m = some o := by
  rw [leave_lists] at e; split_ifs at e; exact e

theorem act_effect (F : Finset p.Party) (k : Public) (x : Call p) (B : Book p) : Leaves (fun r => Effect B x r.1 r.2) (B.act C F Q k x) := by
  cases x with
  | list j l =>
    simp only [Book.act]
    split_ifs with e a
    · exact Ends.fmap _ fun κ => .list j l rfl ⟨e.1, e.2.1⟩ rfl rfl
    · exact Effect.list j l rfl ⟨e.1, e.2.1⟩ rfl rfl
    · exact Effect.quiet rfl rfl fun _ _ _ e => e
  | step j n toss reply more =>
    simp only [Book.act]
    cases ho : B.lists j n with
    | none => exact Effect.quiet rfl rfl fun _ _ _ e => e
    | some o =>
      simp only [Option.elim_some]
      refine leaves_ite (fun e => Ends.after (leaves_length _ _) fun picks len => leaves_ite (fun _ => ?_) fun hn => ?_) fun _ => ?_
      · exact Effect.quiet rfl rfl fun _ _ _ e => left e
      · have hc : (picks.filterMap id).length = more := by simpa [len] using congrArg List.length (length_chals hn)
        have fine {r : (Call.step j n toss reply more).Reply} {B' : Book p}
            (a : B'.called = (B.stepped j n o toss reply more (picks.filterMap id)).called)
            (b : B'.lists = (B.stepped j n o toss reply more (picks.filterMap id)).lists) : Effect B (.step j n toss reply more) r B' :=
          .step j n toss reply more o _ rfl ho e.1 hc a b
        generalize Book.records _ n = t
        cases t with
        | none => exact fine rfl rfl
        | some r => exact leaves_ite (fun _ => Ends.seq _ fun D => fine rfl rfl) fun _ => fine rfl rfl
      · exact Effect.quiet rfl rfl fun _ _ _ e => e
  | restart j =>
    refine Effect.quiet rfl rfl fun l n o e => ?_
    by_cases a : l = j
    · subst a; simp at e
    · simpa [update_of_ne a] using e
  | ask n =>
    simp only [Book.act]
    cases B.records n with
    | none => exact Effect.quiet rfl rfl fun _ _ _ e => e
    | some r =>
      simp only [Option.elim_some]
      repeat' first
        | exact Effect.quiet rfl rfl fun _ _ _ e => e
        | refine Ends.fmap _ fun _ => ?_
        | split
  | _ =>
    simp only [Book.act]
    repeat' first
      | exact Effect.quiet rfl rfl fun _ _ _ e => e
      | exact Effect.quiet rfl rfl fun _ _ _ e => left e
      | refine Ends.fmap _ fun _ => ?_
      | split
      | change Effect _ _ _ _
theorem joins_refuse (x : Call p) : door.joins x x.refuse = none := by cases x <;> rfl
theorem step_effect (F : Finset p.Party) (x : Call p) (B : Book p) : Leaves (fun r => Effect B x r.1 r.2) (Book.step C F Q x B) := by
  unfold Book.step
  split
  · exact act_effect F _ x B
  · split
    · split_ifs
      · exact Effect.quiet rfl rfl fun _ _ _ e => e
      · exact Ends.fmap _ fun _ => .quiet rfl rfl fun _ _ _ e => e
    · exact Effect.quiet (joins_refuse _) rfl fun _ _ _ e => e

/-- The invariant of the gate and the book. -/
structure Held (G : Gate p) (B : Book p) : Prop where
  lists : ∀ j n o, B.lists j n = some o → G.joined j n = some o.view.list ∧ Sized o.view.list ∧ o.chals.length = o.view.total ∧ o.sent = done o.view
  sized : ∀ j, ∀ v ∈ B.called j, Sized v.list
  given : ∀ j, ∀ v ∈ B.called j, Opening v → ⟨j, v.list, v.list.msg⟩ ∈ G.given
theorem Held.first (h₁ : B.lists = fun _ _ => none) (h₂ : B.called = fun _ => ∅) : Held G B := by constructor <;> simp [h₁, h₂]
theorem Held.give (h : Held G B) (a) : Held { G with given := insert a G.given } B :=
  ⟨h.lists, h.sized, fun j v e o => .inr (h.given j v e o)⟩
theorem Held.quiet (h : Held G B) (hc : B'.called = B.called) (hl : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) : Held G B' :=
  ⟨fun j n o e => h.lists j n o (hl j n o e), hc ▸ h.sized, hc ▸ h.given⟩
theorem done_next (o : Open p) (toss reply more) : done (next o toss reply more) = o.view.total := by simp [done, View.total]
theorem sent_next (o : Open p) (toss reply more) : sent (next o toss reply more) = done o.view := by simp [sent, done]
theorem Held.effect (h : Held G B) {x r} (w : ∀ y ∈ door.opens x, ¬ G.Waits y.1 y.2.1) (e : Effect B x r B') : Held (G.join (door.joins x r)) B' := by
  rcases e with ⟨no, hc, hl⟩ | ⟨j, l, yes, sz, hc, hl⟩ | ⟨j, n, toss, reply, more, o, chals, rfl, ho, len, cl, hc, hl⟩
  · rw [no]; exact h.quiet hc hl
  · rw [yes]
    refine ⟨fun k n o e => ?_, fun k v e => ?_, fun k v e op => ?_⟩
    · rw [hl, listed, send_lists] at e
      split_ifs at e with a
      · obtain rfl := Option.some.inj e
        exact ⟨by simp [Gate.join, a.1, a.2], sz, rfl, rfl⟩
      · obtain ⟨b, c⟩ := h.lists k n o e
        refine ⟨Eq.trans ?_ b, c⟩
        by_cases z : k = j
        · subst z; simp [Gate.join, update_of_ne fun z => a ⟨rfl, z⟩]
        · simp [Gate.join, update_of_ne z]
    · rcases (listed_called ..).1 (hc ▸ e) with ⟨-, rfl⟩ | e
      exacts [sz, h.sized k v e]
    · rcases (listed_called ..).1 (hc ▸ e) with ⟨-, rfl⟩ | e
      exacts [absurd op (Nat.not_lt_zero _), h.given k v e op]
  · obtain ⟨a, b, c, d⟩ := h.lists j n o ho
    refine ⟨fun k m o' e => ?_, fun k v e => ?_, fun k v e op => ?_⟩
    · rw [hl, stepped, send_lists] at e
      split_ifs at e with z
      · obtain rfl := Option.some.inj e
        obtain ⟨rfl, rfl⟩ := z
        exact ⟨a, b, by simp [total_next, c, cl], by rw [done_next]; exact c⟩
      · exact h.lists k m o' e
    · rcases (stepped_called ..).1 (hc ▸ e) with ⟨-, rfl⟩ | e
      exacts [b, h.sized k v e]
    · rcases (stepped_called ..).1 (hc ▸ e) with ⟨rfl, rfl⟩ | e
      · rw [Opening, sent_next, done_next] at op
        cases reply with
        | nil => simp at len; omega
        | cons y ys => exact by_contra fun no => w _ rfl ⟨_, a, no⟩
      · exact h.given k v e op
/-- **One call that the gate lets pass keeps the invariant,** whoever may reclaim. -/
theorem Held.step (h : Held G B) (F : Finset p.Party) (x : Call p) (w : ∀ y ∈ door.opens x, ¬ G.Waits y.1 y.2.1) :
    Leaves (fun r => Held (G.join (door.joins x r.1)) r.2) (Book.step C F Q x B) := Ends.mono (step_effect F x B) fun _ e => h.effect w e
theorem First.opening {v : View p} (h : First v) : Opening v := by rw [Opening, h.1]; exact h.2
theorem Held.kept (h : Held G B) : Kept C B G := ⟨h.given, fun _ ⟨v, e, f, ⟨j, hj⟩, a⟩ =>
  ⟨v.list, e, (h.sized j v (a j hj)).1, (h.sized j v (a j hj)).2, fun k hk => e ▸ h.given k v (a k hk) f.opening⟩⟩
theorem held {α : Type} (A : Late p α) : Leaves (fun r => Held r.1.2 r.2) (around C C' Q (door.gated A)) := by
  unfold around Door.gated
  refine door.keeps (I := Held) ?_ (fun a _ _ i => i.give a) ?_ A (.first rfl rfl)
  exacts [fun _ _ _ i => Ends.fmap _ fun _ => i, fun x _ _ i w => i.step C' x w]

/-! ## A released message is signed late -/
/-- The monitor with no rule. -/
abbrev idle (p : Profile) : Monitor p := ⟨Unit, fun _ _ => True, fun _ _ => True, fun _ _ _ _ => True⟩
theorem abides_idle {α : Type} {P : α → Unit → Prop} {c : Code p α} {s} : Abides (idle p) P c s ↔ Leaves (P · ()) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact forall_congr' ih
  | ask x k ih => cases x with
    | inl x => exact ⟨fun h r => (ih r).1 (h r trivial), fun h r _ => (ih r).2 (h r)⟩
    | inr x => exact ⟨fun h r => (ih r).1 (h.2 r () trivial), fun h => ⟨trivial, fun r _ _ => (ih r).2 (h r)⟩⟩
/-- A view with released positions that all honest signers share has a first such view. -/
theorem first_agreed (h : B.Local C C') (s : List (List Fp × ℕ)) :
    ∀ v : View p, v.steps = s → B.Agreed C v → 0 < done v → ∃ w : View p, w.list = v.list ∧ First w ∧ B.Agreed C w := by
  induction s using List.reverseRecOn with
  | nil => intro v e _ d; simp [done, e] at d
  | append_singleton s x ih =>
    intro v e a d
    by_cases z : sent v = 0
    · exact ⟨v, rfl, ⟨z, d⟩, a⟩
    · exact ih ⟨v.list, if s = [] then 0 else v.toss, s⟩ rfl (fun k hk => h.before k v (a k hk) s x e)
        (by simpa [sent, done, e] using Nat.pos_of_ne_zero z)
/-- A list with positions that may be asked for has had its first bodies sent by all honest signers. -/
def Ready (C : Finset p.Party) (B : Book p) : Prop := ∀ n r, B.records n = some r → 0 < r.ready →
  ∃ v : View p, v.list = r.list ∧ First v ∧ (v.list.signers \ C).Nonempty ∧ B.Agreed C v
theorem Ready.grow (h : Ready C B) (hc : ∀ j, B.called j ⊆ B'.called j) (hr : ∀ n r, B'.records n = some r → 0 < r.ready →
    (∃ r', B.records n = some r' ∧ r'.list = r.list ∧ 0 < r'.ready) ∨
      ∃ v : View p, v.list = r.list ∧ First v ∧ (v.list.signers \ C).Nonempty ∧ B'.Agreed C v) : Ready C B' := fun n r e lt =>
  (hr n r e lt).elim (fun ⟨r', a, b, c⟩ => let ⟨v, x, y, z, w⟩ := h n r' a c; ⟨v, x.trans b, y, z, fun k hk => hc k (w k hk)⟩) id
theorem follows_idle (k : Public) : Follows (idle p) C C' Q k (fun B _ => Ready C B) fun _ _ _ _ _ => True where
  fades _ f _ _ _ _ h := h.grow (fun _ => f.called ▸ le_rfl) fun _ r e lt => .inl ⟨r, f.records ▸ e, rfl, lt⟩
  nonce _ h _ := abides_idle.2 (Ends.any _ fun _ => h)
  kit _ h _ := abides_idle.2 (Ends.any _ fun _ => h)
  coin _ h _ := abides_idle.2 (Ends.any _ fun _ => h)
  commit _ h _ _ _ _ := abides_idle.2 (Ends.any _ fun _ => h)
  plus h := abides_idle.2 (Ends.any _ fun _ => h)
  list _ h _ := h.grow (fun _ _ e => (listed_called ..).2 (.inr e)) fun _ r e lt => .inl ⟨r, e, rfl, lt⟩
  complete _ h _ _ := abides_idle.2 (Ends.any _ fun _ => h.grow (fun _ _ e => (listed_called ..).2 (.inr e)) fun n r e lt => by
    replace e := (note_records ..).symm.trans e
    split_ifs at e
    · obtain rfl := Option.some.inj e; exact absurd lt (lt_irrefl _)
    · exact .inl ⟨r, e, rfl, lt⟩)
  pick h := abides_idle.2 (Ends.any _ fun _ => ⟨h, trivial, fun _ _ _ => trivial⟩)
  step _ h _ := h.grow (fun _ _ e => (stepped_called ..).2 (.inr e)) fun _ r e lt => .inl ⟨r, e, rfl, lt⟩
  masks {B _ j n o toss reply more chals r} hs h ho hm hc hr ha _ T _ _ := by
    refine abides_idle.2 (Ends.mono (leaves_length _ _) fun D len => ⟨?_, by rw [len]; simp [hc]; omega⟩)
    refine h.grow (fun _ _ e => (stepped_called ..).2 (.inr e)) fun m t e lt => ?_
    rw [note_records] at e
    split_ifs at e with z y y
    · obtain rfl := Option.some.inj e
      obtain ⟨oc, -, ol, -⟩ := hs.opened j n o ho
      obtain ⟨os, oh, -⟩ := hs.called j _ oc
      obtain ⟨w, a, b, c⟩ := first_agreed (hs.toLocal.step (toss := toss) (reply := reply) ho hm hc) _ _ rfl ha (by rw [done_next, ← ol]; exact lt)
      exact .inr ⟨w, a.trans (hs.aligned ho hm hc hr ha).1.symm, b, ⟨j, mem_sdiff.2 ⟨a ▸ os, oh⟩⟩, c⟩
    · obtain rfl := Option.some.inj e; exact .inl ⟨r, z ▸ hr, rfl, lt⟩
    all_goals exact .inl ⟨t, e, rfl, lt⟩
  ask {B _ n r _ _} _ h hr _ _ _ _ := abides_idle.2 (Ends.any _ fun _ => h.grow (fun _ => le_rfl) fun m t e lt => by
    rw [note_records] at e
    split_ifs at e with z
    · obtain rfl := Option.some.inj e; exact .inl ⟨r, z ▸ hr, rfl, lt⟩
    · exact .inl ⟨t, e, rfl, lt⟩)

section
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
include ok hC hf
theorem step_ready (h : B.Sound C C' ∧ Ready C B) (x : Call p) : Leaves (fun r => r.2.Sound C C' ∧ Ready C r.2) (Book.step C C' Q x B) := by
  unfold Book.step
  split
  · exact abides_idle.1 ((follows_idle _).act (s := ()) ok hC hf h.1 h.2 x)
  · split
    · split_ifs
      · exact h
      · exact Ends.fmap _ fun _ => ⟨h.1.fades (.grow h.1.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e), h.2⟩
    · exact h
theorem sound_ready {α : Type} (A : Adversary p α) : Leaves (fun r => r.2.Sound C C' ∧ Ready C r.2) (around C C' Q A) :=
  Ends.serve (I := fun B => B.Sound C C' ∧ Ready C B) (fun x B h => by
    rcases x with x | x
    · exact Ends.fmap _ fun _ => h
    · exact step_ready ok hC hf h x) A ⟨Sound.first ok hC hf, nofun⟩
/-- **A released message is signed late,** with or without the gate. -/
theorem released_late {α : Type} (A : Adversary p α) : Leaves (fun r => ∀ msg, Released r.2 msg → SignedLate C r.2 msg) (around C C' Q A) :=
  Ends.mono (sound_ready ok hC hf A) fun r ⟨s, h⟩ msg ⟨n, t, e, m, x⟩ => by
    obtain ⟨-, -, -, -, -, a, -, b⟩ := s.records n t e
    obtain ⟨k, x⟩ := Option.ne_none_iff_exists'.1 x
    obtain ⟨v, c, d⟩ := h n t e (by have := b k x; omega)
    exact ⟨v, c ▸ m, d⟩
end
theorem orders : Orders := fun _ _ _ _ _ A ok hC hf => Ends.and (Ends.mono (held A) fun _ h => h.kept) (released_late ok hC hf _)

end LateApproval.Three
