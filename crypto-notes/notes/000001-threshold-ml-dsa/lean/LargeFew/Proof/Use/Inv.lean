import LargeFew.Proof.Use.Back

/-! # Each move under the gates of the functionality keeps the invariant -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fit)
open OutsideTables (After Runs)
variable {p : Profile}
namespace Book
variable {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {G : Call p → Prop} {B B' : Book p} {j k : p.Signer} {n m : Coin p} {o v : View p} {y : Item}
  {l : Listing p} {r : Record p} {i : ℕ}
theorem completed_records {e named} : (B.completed Cs j l e named).records m =
    if m = l.coin then some ⟨l, update (B.known Cs l named) j e, fun _ => none, 0, none⟩ else B.records m := note_records (B := B.listed j l e)
theorem complete_marked (t : (B.marked j l).Agreed Cs (base l)) (a : Marked B' B j l) : B'.Complete Cs l :=
  ⟨⟨j, a.called ▸ marked_called.2 (.inl ⟨rfl, rfl⟩)⟩, fun k e => a.called ▸ t k e⟩
/-- A list becomes complete at the last call of List only. -/
theorem Next.complete_back (q : Next C Cs Q G B B') (a : B'.Complete Cs l) : B.Complete Cs l ∨ ∃ j, B.Joins j l ∧ (B.marked j l).Agreed Cs (base l) ∧
    ((∃ e named, B.barred l = none ∧ B' = B.completed Cs j l e named) ∨ ∃ e, B.barred l ≠ none ∧ B' = B.voided j l e) := by
  by_cases e : ∀ k, base l ∈ B'.called k → base l ∈ B.called k
  · exact .inl ⟨a.1.imp e, fun k u => e k (a.2 k u)⟩
  obtain ⟨k, u, w⟩ : ∃ k, base l ∈ B'.called k ∧ base l ∉ B.called k := by simpa using e
  have same {j l'} (b : Marked B' B j l') : l' = l := by
    have := (marked_called.1 (b.called ▸ u)).resolve_right w
    exact (congrArg View.list this.2).symm
  cases q with
  | quiet q => exact (w (q.rest.2.2.2.2.2 ▸ u)).elim
  | list t b => obtain rfl := same marked_listed; exact (b fun k e => marked_listed.called ▸ a.2 k e).elim
  | complete t b c => obtain rfl := same marked_completed; exact .inr ⟨_, t, b, .inl ⟨_, _, c, rfl⟩⟩
  | voided t b c => obtain rfl := same marked_voided; exact .inr ⟨_, t, b, .inr ⟨_, c, rfl⟩⟩
  | step => exact ((stepped_called.1 u).elim (fun z => by simpa using congrArg View.steps z.2) w).elim
  | _ => exact (w u).elim
theorem Next.signed_back (q : Next C Cs Q G B B') {m} (e : m ∈ B'.signed) : m ∈ B.signed ∨ ∃ l, l.msg = m ∧ B'.Complete Cs l := by
  cases q with
  | quiet q => exact .inl (q.rest.2.2.2.2.1 ▸ e)
  | complete t a => exact (List.mem_cons.1 e).symm.imp id fun e => ⟨_, e.symm, complete_marked a marked_completed⟩
  | voided t a => exact (List.mem_cons.1 e).symm.imp id fun e => ⟨_, e.symm, complete_marked a marked_voided⟩
  | _ => dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks] at e; exact .inl e

namespace Logged
variable (h : B.Logged Cs) (q : Next C Cs Q G B B')
include h q
theorem filed (hr : B.records n = some r) : B'.Filed Cs n r := by
  have F := h.records n r hr
  refine ⟨F.coin, F.complete.next q, (q.barred_back _).elim (·.trans F.named) fun u => (u.2.1 F.complete.2).elim, fun j e => ?_,
    fun i y e j s => (F.numbers i y e j s).imp fun v z => ⟨q.called j z.1, z.2⟩, fun i e => (F.asked i e).imp fun v z => ⟨z.1, z.2.1.next q, z.2.2⟩, F.passed⟩
  exact (q.shown r.list j).elim (fun u => (F.seeds j e).trans u.symm) fun t => (h.incomplete t.coin F.complete rfl).elim
theorem next_records (m r) (z : B'.records m = some r) : B'.Filed Cs m r := by
  have old {r' : Record p} (e : B'.records = update B.records r'.list.coin (some r')) (a : B'.Filed Cs r'.list.coin r') : B'.Filed Cs m r := by
    rw [e, update_apply] at z; split_ifs at z with x
    · cases z; exact x ▸ a
    · exact h.filed q z
  have q' := q
  cases q with
  | quiet q => exact h.filed q' (q.rest.1 ▸ z)
  | @complete j l e named t a b =>
    refine old (r' := ⟨l, update (B.known Cs l named) j e, fun _ => none, 0, none⟩) rfl
      ⟨rfl, complete_marked a marked_completed, b, fun k u => ?_, nofun, nofun, nofun⟩
    show update (B.known Cs l named) j e k = update B.shown l (update (B.shown l) j e) l k
    rw [update_self, update_apply, update_apply, known, if_neg u]
  | @number n r₀ i π D a b =>
    have F := h.filed q' a
    refine old (r' := { r₀ with numbers := update r₀.numbers i (some (π, D)) }) rfl
      ⟨rfl, F.complete, F.named, F.seeds, fun i' y e => ?_, fun i' e => (F.asked i' e).imp fun v z => ⟨z.1, z.2.1, z.2.2.1, fun k lt => ?_⟩, F.passed⟩
    · simp only [update_apply] at e; split_ifs at e with x
      · cases e; exact x ▸ b.2
      · exact F.numbers i' y e
    · have := z.2.2.2 k lt
      refine (congrArg _ (update_of_ne ?_ ..)).trans this
      rintro rfl
      rw [b.1, List.getElem?_eq_getElem (lt.trans_le View.answered_le)] at this; cases this
  | @ask r₀ v b a c =>
    have F := h.filed q' a
    refine old (r' := { r₀ with asked := r₀.asked + 1, passed := if b then some r₀.asked else none }) rfl
      ⟨rfl, F.complete, F.named, F.seeds, F.numbers, fun i e => ?_, fun i e => ?_⟩
    · exact (Nat.lt_succ_iff_lt_or_eq.1 e).elim (F.asked i) fun u => ⟨v, c.1.symm, c.2.1.next q', u ▸ c.2.2.1, c.2.2.2.2⟩
    · dsimp only at e ⊢; split_ifs at e; cases e; rfl
  | _ => exact h.filed q' z
theorem next : B'.Logged Cs := by
  refine ⟨h.toLocal.next q, h.next_records q, fun l a b => ?_, fun l b e => ?_⟩
  · rcases q.complete_back a with a | ⟨j, t, -, ⟨e, named, -, rfl⟩ | ⟨e, c, rfl⟩⟩
    · obtain ⟨r, u, w⟩ := h.recorded l a ((q.barred_back l).elim (·.symm.trans b) (·.1))
      obtain ⟨r', x, z⟩ := h.grows q u
      exact ⟨r', x, z.list.trans w⟩
    · exact ⟨_, completed_records.trans (if_pos rfl), rfl⟩
    · exact (c b).elim
  · exact (q.barred_back l).elim (fun u => h.barred l b (u ▸ e)) fun ⟨_, _, _, _, b', u, w⟩ => by cases e.symm.trans w; exact u
end Logged

namespace Inv
variable (h : B.Inv C Cs Q) (ok : Bounded C Cs) (q : Next C Cs Q G B B') (hG : ∀ x, G x → B.Lets C x)
include h q ok hG
theorem spent (a : B.Held C Cs k y) (e : B.mark k y = .spent) : B'.mark k y = .spent := by
  rcases h.turn ok q hG k y with u | u | u | ⟨l, t, u, -⟩ | ⟨_, u, -⟩ | ⟨_, _, _, _, u, -⟩
  exacts [u.trans e, u, (u.1 a).elim, by simpa [e] using t.items y u, by simp [e] at u, by simp [e] at u]
theorem kept (a : B.mark k y = .masked n) : B'.mark k y = .masked n ∨ B'.mark k y = .spent := by
  rcases h.turn ok q hG k y with u | u | u | ⟨l, t, u, -⟩ | ⟨_, u, -⟩ | ⟨_, _, _, _, u, -⟩
  exacts [.inl (u.trans a), .inr u, (u.1 (h.marks k y (by simp [a]))).elim, by simpa [a] using t.items y u, by simp [a] at u, by simp [a] at u]

/-- **Each move under the gates of the functionality keeps the invariant.** -/
theorem next : B'.Inv C Cs Q := by
  have turn := h.turn ok q hG
  have dead {l i} (a : B.Dead l i) := h.dead q a
  refine ⟨h.toStocked.next q, h.toLogged.next q, fun k y e => ?_, fun k n e => ?_, fun k m y e => ?_, fun k m o' e i lt => ?_, fun k v e i lt => ?_,
    fun k v e v' e' i lt i' lt' z => ?_, fun k l i y e a => ?_, fun k l l' i i' y e e' ne a a' => ?_, fun k m o' e s => ?_,
    fun k v e s => ?_, ?_⟩
  · rcases turn k y with u | u | u | ⟨l, t, u, -⟩ | ⟨_, u, -⟩ | ⟨_, _, _, _, u, -⟩
    exacts [(h.marks k y (u ▸ e)).next q, (e u).elim, u.2.2, (h.marks k y (by simp [t.items y u])).next q, (h.marks k y (by simp [u])).next q,
      (h.marks k y (by simp [u])).next q]
  · exact (q.owns_back e).elim (fun e => (h.full k n e).next q) fun ⟨_, g⟩ => Full.next (hG _ g) q
  · have stay (a : B.In k m y) : ∃ o, B'.lists k m = some o ∧ y ∈ o.list.items :=
      let ⟨o, b, c⟩ := h.holds k m y a; (h.lists_on q b).elim (fun ⟨o', u, w⟩ => ⟨o', u, w ▸ c⟩) fun u => (u y a e).elim
    rcases turn k y with u | u | u | ⟨l, t, u, w, x⟩ | ⟨n, u, w⟩ | ⟨_, _, _, _, _, _, _, _, _, u⟩
    · exact stay (by simpa only [In, u] using e)
    · simp [In, u] at e
    · simp [In, u.2.1] at e
    · obtain rfl : l.coin = m := by simpa [In, w] using e
      exact ⟨_, x, u⟩
    · obtain rfl : n = m := by simpa [In, w] using e
      exact stay (.inl u)
    · simp [In, u] at e
  · rcases h.lists_back ok q hG e with ⟨a, b⟩ | ⟨l, t, rfl, rfl, a⟩ | ⟨o, s, a, -, -, rfl, b⟩ | ⟨o, count, s, t, a, rfl, rfl⟩
    · rw [b _ (Listing.at_attempt lt).mem, b _ (Listing.at_kit lt).mem]; exact h.bound k m o' a i lt
    · simp [a.mark, marked_mark, (Listing.at_attempt (l := l) lt).mem, (Listing.at_kit (l := l) lt).mem, View.picks]
    · rw [b]; exact h.bound k m o a i lt
    · have := h.bound k m o t.list i lt
      have nd := (h.listed _ _ (h.opened _ _ _ t.list).listed).1.nodup
      have nw : Newly o count (.kit (o.list.at i).kit) ↔ o.picks.length ≤ i ∧ i < o.picks.length + count := by
        refine ⟨fun ⟨u, b, c⟩ => ?_, fun ⟨b, c⟩ => ⟨i - o.picks.length, by omega, by rw [Nat.add_sub_cancel' b]⟩⟩
        have := (Listing.at_kit (l := o.list) lt).unique nd (c ▸ Listing.at_kit (i := o.picks.length + u) (by have := t.room; omega))
        omega
      have na : ¬ Newly o count (.attempt (o.list.at i).attempt) := fun ⟨_, _, c⟩ => by cases c
      simp only [stepped_mark, if_true, View.next_list, View.next_picks, List.length_append, a, nw, na, if_false, this]
      grind
  · rcases q.called_back e with e | ⟨_, _, rfl, _⟩ | ⟨n, o, count, s, t, a, rfl, rfl⟩
    · have lt' := lt.trans_le (h.views k v e).2.1.short
      exact (h.masked k v e i lt).elim (h.kept ok q hG) fun u => .inr (h.spent ok q hG (h.listed_held ok (h.views k v e).1 (Listing.at_kit lt').mem) u)
    · simp [View.picks] at lt
    · have b := h.opened _ _ _ t.list
      rw [View.next_picks, List.length_append, a] at lt
      have := (h.bound _ _ _ t.list i (lt.trans_le t.room)).2
      refine .inl ?_
      rw [stepped_mark, if_pos rfl, View.next_list, b.coin]; split_ifs with u
      · rfl
      · rw [this, if_pos]; by_contra w; exact u ⟨i - o.picks.length, by omega, by rw [Nat.add_sub_cancel' (not_lt.1 w)]⟩
  · have new {n o count} {s : Step p} (t : B.Steps k n o s.numbers count) (a : s.picks.length = count) {i} (lt : i < (o.next s).picks.length) {v'} (e' : v' ∈ B.called k)
        {i'} (lt' : i' < v'.picks.length) (z : (o.list.at i).kit = (v'.list.at i').kit) : o.list = v'.list := by
      have b := h.opened _ _ _ t.list
      rw [View.next_picks, List.length_append, a] at lt
      by_cases w : i < o.picks.length
      · exact h.oneMask k o (b.called (View.steps_ne w)) v' e' i w i' lt' z
      · have := (h.bound _ _ _ t.list i (lt.trans_le t.room)).2
        have := h.masked k v' e' i' lt'
        grind
    rcases q.called_back e with e | ⟨_, _, rfl, _⟩ | ⟨n, o, count, s, t, a, rfl, b⟩
    · rcases q.called_back e' with e' | ⟨_, _, rfl, _⟩ | ⟨n, o, count, s, t, a, rfl, -⟩
      exacts [h.oneMask k v e v' e' i lt i' lt' z, by simp [View.picks] at lt', (new t a lt' e lt z.symm).symm]
    · simp [View.picks] at lt
    · subst b
      exact (stepped_called.1 e').elim (fun u => u.2 ▸ rfl) fun e' => new t a lt e' lt' z
  · rcases q.base_back e with e | ⟨t, b⟩
    swap; · exact .inr (.inl (.inl (by simp [b.mark, marked_mark, a.mem])))
    rcases h.held k l i y e a with b | b | b
    · exact .inl (h.spent ok q hG (h.listed_held ok e a.mem) b)
    · rcases turn k y with u | u | u | ⟨l, t, u, -⟩ | ⟨n, u, w⟩ | ⟨n, o, i₀, i', u, ho, g, lt, d, -⟩
      · exact .inr (.inl (by simpa only [In, u] using b))
      · exact .inl u
      · exact (u.1 (h.listed_held ok e a.mem)).elim
      · simp [In, t.items y u] at b
      · obtain rfl : n = l.coin := by simpa [In, u] using b
        exact .inr (.inl (.inr w))
      · obtain rfl : n = l.coin := by simpa [In, u] using b
        obtain ⟨r, x, w, z⟩ := hG _ g o ho
        have ol : o.list = l := h.toLocal.once (h.opened _ _ _ ho).listed e (h.opened _ _ _ ho).coin
        obtain rfl := a.unique (h.listed k l e).1.nodup (ol ▸ d)
        exact .inr (.inr (dead ⟨r, x, w.trans ol, i₀, lt, z⟩))
    · exact .inr (.inr (dead b))
  · have new {l l' : Listing p} {i i'} (e : base l ∈ B.called k) (t : B.Joins k l') (a : l.At i y) (a' : l'.At i' y) : B'.Dead l i :=
      dead (by simpa [In, t.items y a'.mem] using h.held k l i y e a)
    rcases q.base_back e with u | ⟨t, b⟩ <;> rcases q.base_back e' with u' | ⟨t', b'⟩
    · exact (h.twice k l l' i i' y u u' ne a a').imp dead dead
    · exact .inl (new u t' a a')
    · exact .inr (new u' t a' a)
    · exact (marked_called.1 (b.called ▸ e')).elim (fun z => (ne (congrArg View.list z.2).symm).elim) fun z => (h.toLocal.fresh t'.coin z rfl).elim
  · rcases h.lists_back ok q hG e with ⟨a, -⟩ | ⟨l, -, -, rfl, -⟩ | ⟨o, s, a, -, g, rfl, -⟩ | ⟨o, count, _, t, -, rfl, -⟩
    · exact h.seeded_next q (h.seeded k m o' a s)
    · exact (s rfl).elim
    · refine h.seeded_next q ?_
      have := hG _ g o a
      rcases b : B.barred o.list with _ | b <;> rw [b] at this
      · obtain ⟨r, u, w, rfl⟩ := this
        exact .inr ⟨r, (h.opened _ _ _ a).coin ▸ u, w, rfl⟩
      · exact .inl ⟨_, ‹_›, this⟩
    · exact h.seeded_next q (v := o) (h.seeded k m o t.list t.seeds)
  · rcases q.called_back e with e | ⟨_, _, rfl, _⟩ | ⟨n, o, count, _, t, -, rfl, -⟩
    exacts [h.seeded_next q (h.stepped k v e s), (s rfl).elim, h.seeded_next q (v := o) (h.seeded k n o t.list t.seeds)]
  · exact fun m e => (q.signed_back e).elim (fun e => let ⟨l, a, b⟩ := h.signed m e; ⟨l, a, b.next q⟩) id
end Inv
theorem leaves_mono {Z α : Type} {V : Z → Type} {P P' : α → Prop} {c : Prog Z V α} (h : Leaves P c) (e : ∀ a, P a → P' a) : Leaves P' c := by
  induction c with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
/-- One call under the gate of the functionality keeps the invariant, on all replies. -/
theorem Inv.step (h : B.Inv C Cs Q) (ok : Bounded C Cs) {gate : Prop} {x : Call p} (g : gate → B.Lets C x) :
    Leaves (fun o => o.2.Inv C Cs Q) (B.step C Cs Q gate x) :=
  leaves_mono (step_next gate x B) fun _ q => h.next ok q fun _ e => e.1 ▸ g e.2
end Book
open Book

variable {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {σ α : Type}
/-- A link between the book and a host, which each call keeps, holds at the end of the run. -/
theorem around_runs (ok : Bounded C Cs) {w : After (Two (fun _ : Bytes => Out) (Ask.Reply (p := p))) σ} (m : w.Mono) (L : Book p → σ → Prop)
    (hash : ∀ x B s, L B s → w (.inl x) s fun _ s => L B s)
    (step : ∀ (G : Call p → Prop) B s, (∀ x, G x → B.Lets C x) → B.Inv C Cs Q → L B s → Asks C Cs Q G w L B s) (A : Adversary p α) {s} (h : L {} s) :
    Runs w (fun o s => o.2.Inv C Cs Q ∧ L o.2 s) (around C Cs Q A) s := by
  refine Runs.serve m (fun B s => B.Inv C Cs Q ∧ L B s) _ (fun x B s ⟨a, b⟩ => ?_) A {} s ⟨.first, h⟩
  rcases x with x | x
  · exact m _ _ _ _ (fun _ _ e => ⟨a, e⟩) (hash x B s b)
  have g : ∀ y, y = x ∧ B.Lets C x → B.Lets C y := fun _ e => e.1 ▸ e.2
  exact Runs.map m ((runs_and m (Asks.call m (step _ B s g a b)) (a.step ok id)).mono m fun _ _ e => e.symm)

end LargeFew
