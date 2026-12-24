import LargeFew.Proof.Use.Defs

/-! # Where marks, lists, views and records after a move come from -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fit)
variable {p : Profile}
namespace Book
variable {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {G : Call p → Prop} {B B' : Book p} {j k : p.Signer} {n m : Coin p} {o v : View p} {y : Item}
  {l : Listing p} {r : Record p} {i count : ℕ} {s : Step p}

theorem taken_mark {x w} : (B.taken j x w).mark k y = if k = j then (if x.Has y then .free else B.mark j y) else B.mark k y := setMarks_mark (B := B.forgot j) _
theorem marked_mark : (B.marked j l).mark k y = if k = j then (if y ∈ l.items then .listed l.coin else B.mark j y) else B.mark k y := setMarks_mark (B := B) _
theorem marked_lists : (B.marked j l).lists k m = if k = j ∧ m = l.coin then some (base l) else B.lists k m := put_lists
theorem marked_called : v ∈ (B.marked j l).called k ↔ (k = j ∧ v = base l) ∨ v ∈ B.called k := send_called
/-- The item is one of the kits that a step masks. -/
def Newly (o : View p) (count : ℕ) (y : Item) : Prop := ∃ i < count, y = .kit (o.list.at (o.picks.length + i)).kit
theorem stepped_mark : (B.stepped j n o count s).mark k y = if k = j then (if Newly o count y then .masked n else B.mark j y) else B.mark k y :=
  (setMarks_mark (B := B) _).trans (by unfold Newly; congr)
theorem stepped_lists : (B.stepped j n o count s).lists k m = if k = j ∧ m = o.list.coin then some (o.next s) else B.lists k m := put_lists
theorem stepped_called : v ∈ (B.stepped j n o count s).called k ↔ (k = j ∧ v = o.next s) ∨ v ∈ B.called k := send_called
theorem restarted_mark : (B.restarted j).mark k y = if k = j then .spent else B.mark k y := setMarks_mark (B := B) _
/-- The three ends of List agree on the memory of the signers. -/
structure Marked (B' B : Book p) (j : p.Signer) (l : Listing p) : Prop where
  (mark : B'.mark = (B.marked j l).mark) (lists : B'.lists = (B.marked j l).lists) (called : B'.called = (B.marked j l).called)
theorem marked_listed {e} : Marked (B.listed j l e) B j l := by constructor <;> dsimp only [listed]
theorem marked_completed {e named} : Marked (B.completed Cs j l e named) B j l := by constructor <;> dsimp only [listed, completed, note]
theorem marked_voided {e} : Marked (B.voided j l e) B j l := by constructor <;> dsimp only [listed, voided]

/-- The moves, by what they do to the memory of the signers. -/
inductive Kinds (G : Call p → Prop) (B B' : Book p) : Prop
  | same : B'.mark = B.mark → B'.lists = B.lists → B'.called = B.called → B'.coins = B.coins → Kinds G B B'
  | take {j : p.Signer} {x w} : B.Takes j x → G (.take j x w) → B' = B.taken j x w → Kinds G B B'
  | list {j : p.Signer} {l : Listing p} : B.Joins j l → Marked B' B j l → B'.coins = (B.marked j l).coins → Kinds G B B'
  | seeds {j : p.Signer} {n : Coin p} {v : View p} {e} : B.lists j n = some v → v.seeds = none → G (.seeds j n e) → B' = B.put j { v with seeds := some e } → Kinds G B B'
  | step {j : p.Signer} {n : Coin p} {v : View p} {count : ℕ} {s : Step p} : B.Steps j n v s.numbers count → s.picks.length = count → B' = B.stepped j n v count s → Kinds G B B'
  | leave {j : p.Signer} {n : Coin p} {keep : Item → Prop} : (∀ y, keep y → B.mark j y = .listed n ∧ ∃ o i i', B.lists j n = some o ∧ G (.show j n i) ∧ i < i' ∧ o.list.At i' y) →
      B' = B.leave j n keep → Kinds G B B'
  | spend {j : p.Signer} {y : Item} : (∀ n, ¬ B.In j n y) → B' = B.setMarks j (update (B.mark j) y .spent) → Kinds G B B'
  | restart {j : p.Signer} : B' = B.restarted j → Kinds G B B'
theorem Next.kinds (q : Next C Cs Q G B B') : Kinds G B B' := by
  cases q with
  | quiet q => cases q with
    | take a b => exact .take a b rfl
    | seeds a b c => exact .seeds a b c rfl
    | close => exact .leave (fun _ => False.elim) rfl
    | free a _ _ g => exact .leave (fun y e => ⟨e.1, let ⟨k, u, w⟩ := Listing.mem_drop.1 e.2; ⟨_, _, k, a, g, u, w⟩⟩) rfl
    | spend a => exact .spend a rfl
    | restart => exact .restart rfl
    | same | erase => exact .same rfl rfl rfl rfl
    | _ => refine .same ?_ ?_ ?_ ?_ <;> first | dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks] | rfl
  | list a => exact .list a marked_listed (by dsimp only [listed])
  | complete a => exact .list a marked_completed (by dsimp only [listed, completed, note])
  | voided a => exact .list a marked_voided (by dsimp only [listed, Book.voided])
  | step a b => exact .step a b rfl
  | _ => refine .same ?_ ?_ ?_ ?_ <;> first | dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks] | rfl
theorem Next.called_back (q : Next C Cs Q G B B') (e : v ∈ B'.called k) : v ∈ B.called k ∨ (∃ l, B.Joins k l ∧ v = base l ∧ Marked B' B k l) ∨
    ∃ n o count s, B.Steps k n o s.numbers count ∧ s.picks.length = count ∧ v = o.next s ∧ B' = B.stepped k n o count s := by
  cases q.kinds with
  | same _ _ c => exact .inl (c ▸ e)
  | list t a => exact (marked_called.1 (a.called ▸ e)).symm.imp id fun ⟨u, w⟩ => .inl ⟨_, u ▸ t, w, u ▸ a⟩
  | step t a b => subst b; exact (stepped_called.1 e).symm.imp id fun ⟨u, w⟩ => .inr ⟨_, _, _, _, u ▸ t, a, w, u ▸ rfl⟩
  | take _ _ b | seeds _ _ _ b | leave _ b | spend _ b | restart b => subst b; exact .inl e
theorem Next.base_back (q : Next C Cs Q G B B') (e : base l ∈ B'.called k) : base l ∈ B.called k ∨ (B.Joins k l ∧ Marked B' B k l) := by
  rcases q.called_back e with e | ⟨l', a, b, c⟩ | ⟨_, _, _, _, _, _, b, _⟩
  · exact .inl e
  · cases b; exact .inr ⟨a, c⟩
  · simpa using congrArg View.steps b
theorem Next.owns_back (q : Next C Cs Q G B B') (e : B'.Owns k n) : B.Owns k n ∨ ∃ w, G (.take k n.1 w) := by
  rcases e with e | ⟨l, e, rfl⟩
  swap; · exact .inl ((q.base_back e).elim (fun e => .inr ⟨l, e, rfl⟩) fun e => .inl e.1.coin)
  cases q.kinds with
  | same _ _ _ c => exact .inl (.inl (c ▸ e))
  | list _ _ c => exact .inl (.inl (mem_less.1 (c ▸ e :)).1)
  | @take j x w _ g b =>
    subst b; simp only [taken, update_apply] at e; split_ifs at e with u
    exacts [e.imp (fun e => .inl (u ▸ e)) fun (e : n.1 = x ∧ _) => ⟨w, by rw [u, e.1]; exact g⟩, .inl (.inl e)]
  | leave _ b => subst b; exact .inl (.inl (mem_less.1 e).1)
  | restart b => subst b; simp only [restarted, setMarks, update_apply] at e; split_ifs at e; exacts [e.elim, .inl (.inl e)]
  | step _ _ b | seeds _ _ _ b | spend _ b => subst b; exact .inl (.inl e)
theorem Next.barred_back (q : Next C Cs Q G B B') (l) : B'.barred l = B.barred l ∨
    (B.barred l = none ∧ ¬ B.Agreed Cs (base l) ∧ B'.called = B.called ∧ B'.records = B.records ∧ ∃ b ∈ l.signers \ Cs, B'.barred l = some b) := by
  cases q with
  | quiet q => cases q with
    | @void l' j a b c =>
      by_cases e : l = l'
      · subst e; exact .inr ⟨b, a, rfl, rfl, j, c, by simp [barring]⟩
      · exact .inl (by simp [barring, e])
    | _ => refine .inl ?_; dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
  | _ => refine .inl ?_; dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
theorem Next.barred (q : Next C Cs Q G B B') {b} (e : B.barred l = some b) : B'.barred l = some b :=
  (q.barred_back l).elim (·.trans e) fun u => by rw [e] at u; cases u.1
theorem Next.shown (q : Next C Cs Q G B B') (l k) : B'.shown l k = B.shown l k ∨ B.Joins k l := by
  have up {j l' e} (t : B.Joins j l') : update B.shown l' (update (B.shown l') j e) l k = B.shown l k ∨ B.Joins k l := by
    by_cases a : l = l'
    · subst a; by_cases b : k = j
      exacts [.inr (b ▸ t), .inl (by simp [b])]
    · exact .inl (by simp [a])
  cases q with
  | quiet q => cases q <;> refine .inl ?_ <;> dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
  | list t | complete t | voided t => exact up t
  | _ => refine .inl ?_; dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]
theorem Quiet.rest (q : Quiet C Cs Q G B B') : B'.records = B.records ∧ B'.made = B.made ∧ B'.committed = B.committed ∧ B'.key = B.key ∧
    B'.signed = B.signed ∧ B'.called = B.called := by cases q <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]

namespace Logged
variable (h : B.Logged Cs) (q : Next C Cs Q G B B')
include h q
/-- Records stay, and keep what they hold. -/
theorem grows (hr : B.records n = some r) : ∃ r', B'.records n = some r' ∧ r.Le r' := by
  have up {r₀ r' : Record p} (e : B.records r₀.list.coin = some r₀ ∨ B.records r'.list.coin = none) (le : r₀.Le r') :
      ∃ r'', (B.note r').records n = some r'' ∧ r.Le r'' := by
    rw [note_records]; split_ifs with u
    · refine ⟨_, rfl, ?_⟩
      rw [u] at hr
      rcases e with e | e
      · rw [← le.list, hr] at e; cases e; exact le
      · rw [hr] at e; cases e
    · exact ⟨r, hr, .rfl⟩
  cases q with
  | quiet q => exact ⟨r, q.rest.1 ▸ hr, .rfl⟩
  | @complete j l e named t => exact up (r' := ⟨l, update (B.known Cs l named) j e, fun _ => none, 0, none⟩) (.inr (h.untossed t.coin)) .rfl
  | @number m r₀ i π D a b =>
    refine up (r₀ := r₀) (.inl ((h.records _ _ a).coin ▸ a)) ⟨rfl, rfl, fun i' y z => (update_of_ne ?_ ..).trans z, le_rfl, fun _ => id⟩
    rintro rfl; rw [b.1] at z; cases z
  | @ask r₀ v b a c => exact up (r₀ := r₀) (.inl (c.1 ▸ a)) ⟨rfl, rfl, fun _ _ => id, Nat.le_succ _, fun k z => by rw [c.2.2.2.1] at z; cases z⟩
  | _ => exact ⟨r, hr, .rfl⟩
theorem dead (a : B.Dead l i) : B'.Dead l i :=
  let ⟨_, b, c, k, d, e⟩ := a; let ⟨r', u, v⟩ := h.grows q b; ⟨r', u, v.list.trans c, k, d, v.passed _ e⟩
end Logged

namespace Inv
variable (h : B.Inv C Cs Q) (ok : Bounded C Cs) (q : Next C Cs Q G B B') (hG : ∀ x, G x → B.Lets C x)
include h
/-- Each item of an open list is held by it. -/
theorem bound_in (ho : B.lists j n = some o) (a : y ∈ o.list.items) : B.In j n y := by
  obtain ⟨i, hi, rfl | rfl⟩ := Listing.mem_items.1 a <;> have := h.bound _ _ _ ho i hi <;> grind [In]
/-- The kits that are masked next are still listed. -/
theorem next_listed {numbers} (t : B.Steps j n o numbers count) (a : Newly o count y) : B.mark j y = .listed n := by
  obtain ⟨i, lt, rfl⟩ := a
  have := t.room
  simpa using (h.bound _ _ _ t.list (o.picks.length + i) (by omega)).2
include ok q hG
theorem turn (k y) : B'.mark k y = B.mark k y ∨ B'.mark k y = .spent ∨ (¬ B.Held C Cs k y ∧ B'.mark k y = .free ∧ B'.Held C Cs k y) ∨
    (∃ l, B.Joins k l ∧ y ∈ l.items ∧ B'.mark k y = .listed l.coin ∧ B'.lists k l.coin = some (base l)) ∨
    (∃ n, B.mark k y = .listed n ∧ B'.mark k y = .masked n) ∨
    ∃ n o i i', B.mark k y = .listed n ∧ B.lists k n = some o ∧ G (.show k n i) ∧ i < i' ∧ o.list.At i' y ∧ B'.mark k y = .free := by
  cases q.kinds with
  | same a => exact .inl (a ▸ rfl)
  | @take j x w t g b =>
    subst b; rw [taken_mark]; split_ifs with u v
    · subst u
      obtain ⟨t₁, t₂, ⟨z, t₃, t₄⟩, -⟩ := id t
      exact .inr (.inr (.inl ⟨h.new_pool ok t (hG _ g) v, rfl, x, ⟨mem_sdiff.2 ⟨t₁, (h.newest _ z t₃).2⟩, t₂, t₄ ▸ (h.newest _ z t₃).1,
        fun y e => by simp [taken, forgot, setMarks] at e⟩, Full.next (hG _ g) q, v⟩))
    exacts [.inl (u ▸ rfl), .inl rfl]
  | @list j l t a =>
    rw [a.mark, a.lists, marked_mark]; split_ifs with u v
    exacts [.inr (.inr (.inr (.inl ⟨l, u ▸ t, v, rfl, by rw [marked_lists, if_pos ⟨u, rfl⟩]⟩))), .inl (u ▸ rfl), .inl rfl]
  | seeds _ _ _ b => subst b; exact .inl rfl
  | step t _ b =>
    subst b; rw [stepped_mark]; split_ifs with u v
    exacts [.inr (.inr (.inr (.inr (.inl ⟨_, u ▸ h.next_listed t v, rfl⟩)))), .inl (u ▸ rfl), .inl rfl]
  | leave a b =>
    subst b; rw [leave_mark]; split_ifs with u v
    · obtain ⟨c, o, i, i', d⟩ := a y v
      exact .inr (.inr (.inr (.inr (.inr ⟨_, o, i, i', u.1 ▸ c, u.1 ▸ d.1, u.1 ▸ d.2.1, d.2.2.1, d.2.2.2, rfl⟩))))
    exacts [.inr (.inl rfl), .inl rfl]
  | spend _ b => subst b; simp only [setMarks_mark, update_apply]; grind
  | restart b => subst b; rw [restarted_mark]; grind
theorem lists_back {o'} (e : B'.lists k m = some o') : (B.lists k m = some o' ∧ ∀ y ∈ o'.list.items, B'.mark k y = B.mark k y) ∨
    (∃ l, B.Joins k l ∧ m = l.coin ∧ o' = base l ∧ Marked B' B k l) ∨
    (∃ o e, B.lists k m = some o ∧ o.seeds = none ∧ G (.seeds k m e) ∧ o' = { o with seeds := some e } ∧ B'.mark = B.mark) ∨
    ∃ o count s, B.Steps k m o s.numbers count ∧ s.picks.length = count ∧ o' = o.next s ∧ B' = B.stepped k m o count s := by
  cases q.kinds with
  | same a b => exact .inl ⟨b ▸ e, fun _ _ => a ▸ rfl⟩
  | @take j x w t g b =>
    subst b
    refine .inl ⟨e, fun y z => ?_⟩
    rw [taken_mark]; split_ifs with u v
    exacts [(h.new_pool ok t (hG _ g) v (h.listed_held ok (u ▸ (h.opened _ _ _ e).listed) z)).elim, u ▸ rfl, rfl]
  | @list j l t a =>
    rw [a.lists, marked_lists] at e; split_ifs at e with u
    · cases e; exact .inr (.inl ⟨l, u.1 ▸ t, u.2, rfl, u.1 ▸ a⟩)
    · refine .inl ⟨e, fun y z => ?_⟩
      have := h.bound_in e z; have := t.items y
      rw [a.mark, marked_mark]; grind [In]
  | @seeds j n v s ho a g b =>
    subst b; rw [put_lists] at e; split_ifs at e with u
    · obtain ⟨rfl, u⟩ := u; cases e
      obtain rfl : m = n := u.trans (h.opened _ _ _ ho).coin
      exact .inr (.inr (.inl ⟨v, s, ho, a, g, rfl, rfl⟩))
    · exact .inl ⟨e, fun _ _ => rfl⟩
  | @step j n v count s t a b =>
    subst b; rw [stepped_lists, (h.opened _ _ _ t.list).coin] at e; split_ifs at e with u
    · obtain ⟨rfl, rfl⟩ := u; cases e; exact .inr (.inr (.inr ⟨v, count, s, t, a, rfl, rfl⟩))
    · refine .inl ⟨e, fun y z => ?_⟩
      have := h.bound_in e z; have := h.next_listed (y := y) t
      rw [stepped_mark]; grind [In]
  | leave a b =>
    subst b; rw [leave_lists] at e; split_ifs at e with u
    refine .inl ⟨e, fun y z => ?_⟩
    have := h.bound_in e z
    rw [leave_mark]; grind [In]
  | spend a b =>
    subst b
    refine .inl ⟨e, fun y z => ?_⟩
    have := h.bound_in (B := B) e z; have := a m
    simp only [setMarks_mark, update_apply]; grind
  | @restart j b =>
    subst b
    by_cases x : k = j
    · simp [restarted, x] at e
    · exact .inl ⟨by simpa [restarted, setMarks, x] using e, fun _ _ => by simp [restarted_mark, x]⟩
omit ok hG in
theorem lists_on (ho : B.lists k m = some o) : (∃ o', B'.lists k m = some o' ∧ o'.list = o.list) ∨ ∀ y, B.In k m y → ¬ B'.In k m y := by
  cases q.kinds with
  | same _ b => exact .inl ⟨o, b ▸ ho, rfl⟩
  | take _ _ b | spend _ b => subst b; exact .inl ⟨o, ho, rfl⟩
  | @list j l t a =>
    refine .inl ⟨o, ?_, rfl⟩
    rw [a.lists, marked_lists, if_neg, ho]; rintro ⟨rfl, rfl⟩; rw [h.toLocal.unopened t.coin] at ho; cases ho
  | @seeds j n v s hv _ _ b =>
    subst b; rw [put_lists]; split_ifs with u
    · obtain ⟨rfl, u⟩ := u
      obtain rfl : m = n := u.trans (h.opened _ _ _ hv).coin
      cases ho.symm.trans hv; exact .inl ⟨_, rfl, rfl⟩
    · exact .inl ⟨o, ho, rfl⟩
  | @step j n v count s t _ b =>
    subst b; rw [stepped_lists, (h.opened _ _ _ t.list).coin]; split_ifs with u
    · obtain ⟨rfl, rfl⟩ := u; cases ho.symm.trans t.list; exact .inl ⟨_, rfl, rfl⟩
    · exact .inl ⟨o, ho, rfl⟩
  | leave _ b =>
    subst b; rw [leave_lists]; split_ifs with u
    · obtain ⟨rfl, rfl⟩ := u; refine .inr fun y z => ?_
      simp only [In, leave_mark] at z ⊢; grind
    · exact .inl ⟨o, ho, rfl⟩
  | @restart j b =>
    subst b
    by_cases x : k = j
    · exact .inr fun y _ => by simp [In, restarted_mark, x]
    · exact .inl ⟨o, by simpa [restarted, setMarks, x] using ho, rfl⟩
theorem left (a : B.Left Cs l i) : B'.Left Cs l i := by
  obtain ⟨j, s, c, e, u⟩ := a
  refine ⟨j, s, q.called j c, by_contra fun z => ?_, fun v z w => ?_⟩
  · obtain ⟨o, z⟩ := Option.ne_none_iff_exists'.1 z
    rcases h.lists_back ok q hG z with ⟨x, -⟩ | ⟨l', t, x, -⟩ | ⟨_, _, x, -⟩ | ⟨_, _, _, x, -⟩
    exacts [by simp [e] at x, h.toLocal.fresh t.coin c x, by simp [e] at x, by simpa [e] using x.list]
  · rcases q.called_back z with z | ⟨_, _, rfl, _⟩ | ⟨n, o, _, _, t, _, rfl, _⟩
    · exact u v z w
    · exact Nat.zero_le _
    · have := t.list; rw [← (h.opened _ _ _ this).coin, show o.list = l from w, e] at this; cases this
omit ok hG in
theorem seeded_next (a : B.Seeded j v) : B'.Seeded j v := a.imp (fun ⟨b, c, d⟩ => ⟨b, q.barred c, d⟩) fun ⟨_, b, c, d⟩ =>
  let ⟨r', u, w⟩ := h.grows q b; ⟨r', u, w.list.trans c, w.seeds ▸ d⟩
end Inv
end Book

end LargeFew
