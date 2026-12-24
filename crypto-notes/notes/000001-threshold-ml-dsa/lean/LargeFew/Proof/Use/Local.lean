import LargeFew.Proof.Use.Stock

/-! # Salts, coins and views of the signers, under every gate -/
noncomputable section
namespace LargeFew
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fit)
variable {p : Profile}
namespace Book
variable (Cs : Finset p.Signer) (B : Book p)

/-- The salt of j in x is used up, so j does not take x again. -/
structure Past (j : p.Signer) (x : p.Req) : Prop where
  (member : j ∈ x.signers \ Cs) (sized : Sized x) (old : x.salt j ≤ B.salts j) (used : ∀ y, B.newest j = some y → y.1 ≠ x.salt j)
/-- The coin is free at j, or j has listed on it. -/
def Owns (j : p.Signer) (n : Coin p) : Prop := n ∈ B.coins j ∨ ∃ l, base l ∈ B.called j ∧ l.coin = n
/-- The view that j holds for the coin n. All views that j has called on for this coin come before it. -/
structure Opened (j : p.Signer) (n : Coin p) (o : View p) : Prop where
  (coin : o.list.coin = n) (listed : base o.list ∈ B.called j) (paced : o.Paced) (called : o.steps ≠ [] → o ∈ B.called j)
  last : ∀ v ∈ B.called j, v.list.coin = n → v.Before o
structure Local : Prop where
  newest : ∀ j y, B.newest j = some y → y.1 ≤ B.salts j ∧ j ∉ Cs
  owns : ∀ j n, B.Owns j n → B.Past Cs j n.1
  salted : ∀ j n n', B.Owns j n → B.Owns j n' → n.1.salt j = n'.1.salt j → n.1 = n'.1
  listed : ∀ j l, base l ∈ B.called j → l.Valid ∧ l.coin ∉ B.coins j
  views : ∀ j, ∀ v ∈ B.called j, base v.list ∈ B.called j ∧ v.Paced ∧ (v.steps = [] → v = base v.list) ∧ ∀ k, 0 < k → v.upTo k ∈ B.called j
  chain : ∀ j, ∀ v ∈ B.called j, ∀ v' ∈ B.called j, v.list.coin = v'.list.coin → v.Before v' ∨ v'.Before v
  opened : ∀ j n o, B.lists j n = some o → B.Opened j n o

variable {Cs B} {C : Finset p.Helper} {Q : ℕ} {G : Call p → Prop} {B' : Book p} {j k : p.Signer} {n m : Coin p} {o v : View p} {y : Item} {l : Listing p}
/-! ## Fields after the basic changes -/
@[simp] theorem setMarks_mark (f) : (B.setMarks j f).mark k y = if k = j then f y else B.mark k y := by by_cases e : k = j <;> simp [setMarks, e]
theorem put_lists : (B.put j v).lists k m = if k = j ∧ m = v.list.coin then some v else B.lists k m := by by_cases e : k = j <;> simp [put, e, update_apply]
theorem send_called {u} : u ∈ (B.send j v).called k ↔ (k = j ∧ u = v) ∨ u ∈ B.called k := by by_cases e : k = j <;> simp [send, e]
theorem leave_mark (keep) : (B.leave j n keep).mark k y = if k = j ∧ B.In j n y then (if keep y then .free else .spent) else B.mark k y := by
  show (B.setMarks j _).mark k y = _; rw [setMarks_mark]; by_cases e : k = j <;> simp [e]
theorem leave_lists (keep) : (B.leave j n keep).lists k m = if k = j ∧ m = n then none else B.lists k m := by
  by_cases e : k = j <;> simp [leave, e, update_apply]
theorem note_records {r} : (B.note r).records m = if m = r.list.coin then some r else B.records m := by simp [note, update_apply]
theorem mem_less {T : p.Signer → Set (Coin p)} : m ∈ update T j (T j \ {n}) k ↔ m ∈ T k ∧ ¬ (k = j ∧ m = n) := by by_cases e : k = j <;> simp [e]

theorem Next.salts (q : Next C Cs Q G B B') (j) : B.salts j ≤ B'.salts j ∧
    ∀ y, B'.newest j = some y → B.newest j = some y ∨ (B.salts j < y.1 ∧ y.1 ≤ B'.salts j ∧ j ∉ Cs) := by
  have none {i} {y : ℕ × ℕ} (e : update B.newest i none j = some y) : B.newest j = some y := by rw [update_apply] at e; split_ifs at e; exact e
  cases q with
  | quiet q => cases q with
    | @draw i c e =>
      simp only [drawn, update_apply]; split_ifs with u
      · subst u; exact ⟨Nat.le_succ _, fun y z => .inr (by cases z; exact ⟨Nat.lt_succ_self _, le_rfl, e⟩)⟩
      · exact ⟨le_rfl, fun _ => .inl⟩
    | forget | take | restart => exact ⟨le_rfl, fun _ e => .inl (none e)⟩
    | _ => exact ⟨le_rfl, fun _ => .inl⟩
  | _ => exact ⟨le_rfl, fun _ => .inl⟩
theorem Past.next {x} (h : B.Past Cs j x) (q : Next C Cs Q G B B') : B'.Past Cs j x :=
  ⟨h.member, h.sized, h.old.trans (q.salts j).1, fun y e => ((q.salts j).2 y e).elim (h.used y) fun u => by have := h.old; omega⟩
theorem Next.called (q : Next C Cs Q G B B') (j) : B.called j ⊆ B'.called j := by
  cases q with
  | quiet q => cases q <;> exact fun _ => id
  | list | complete | voided | step => exact fun _ e => send_called.2 (.inr e)
  | _ => exact fun _ => id
theorem Agreed.next (h : B.Agreed Cs v) (q : Next C Cs Q G B B') : B'.Agreed Cs v := fun j e => q.called j (h j e)

namespace Local
variable (h : B.Local Cs)
include h
theorem once {l'} (a : base l ∈ B.called j) (b : base l' ∈ B.called j) (e : l.coin = l'.coin) : l = l' := (h.chain j _ a _ b e).elim (·.list) (·.list.symm)
theorem same {v'} (a : v ∈ B.called j) (b : v' ∈ B.called j) (e : v.list.coin = v'.list.coin) : v.list = v'.list := (h.chain j _ a _ b e).elim (·.list) (·.list.symm)
theorem past (a : v ∈ B.called j) : B.Past Cs j v.list.coin.1 := h.owns j _ (.inr ⟨_, (h.views j v a).1, rfl⟩)
theorem valid (a : v ∈ B.called j) : v.list.Valid := (h.listed j _ (h.views j v a).1).1
/-- A signer has not called on a list with a coin that is free. -/
theorem fresh (t : n ∈ B.coins j) (e : v ∈ B.called j) : v.list.coin ≠ n := fun a => (h.listed j _ (h.views j v e).1).2 (a ▸ t)
theorem unopened (t : n ∈ B.coins j) : B.lists j n = none := by
  by_contra e; obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 e
  exact h.fresh t (h.opened _ _ o e).listed (h.opened _ _ o e).coin
theorem newest' (q : Next C Cs Q G B B') (j y) (e : B'.newest j = some y) : y.1 ≤ B'.salts j ∧ j ∉ Cs :=
  ((q.salts j).2 y e).elim (fun u => ⟨(h.newest j y u).1.trans (q.salts j).1, (h.newest j y u).2⟩) (·.2)

theorem fades (q : Next C Cs Q G B B') (a : B'.called = B.called) (b : ∀ j, B'.coins j ⊆ B.coins j) (c : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) :
    B'.Local Cs := by
  have ow {j n} (e : B'.Owns j n) : B.Owns j n := e.imp (b j ·) (a ▸ id)
  refine ⟨h.newest' q, fun j n e => (h.owns j n (ow e)).next q, fun j n n' e e' => h.salted j n n' (ow e) (ow e'),
    fun j l e => (h.listed j l (a ▸ e)).imp id fun u v => u (b j v), a ▸ h.views, a ▸ h.chain, fun j n o e => ?_⟩
  have := h.opened j n o (c j n o e)
  exact ⟨this.coin, a ▸ this.listed, this.paced, a ▸ this.called, a ▸ this.last⟩
theorem take {x w} (t : B.Takes j x) (q : Next C Cs Q G B (B.taken j x w)) : (B.taken j x w).Local Cs := by
  obtain ⟨t₁, t₂, ⟨y, t₃, t₄⟩, -⟩ := t
  have co {k n} (e : n ∈ (B.taken j x w).coins k) : n ∈ B.coins k ∨ k = j ∧ n.1 = x := by
    simp only [taken, update_apply] at e; split_ifs at e with u
    exacts [e.imp (u ▸ id) fun e => ⟨u, e.1⟩, .inl e]
  have ow {k n} (e : (B.taken j x w).Owns k n) : B.Owns k n ∨ k = j ∧ n.1 = x := e.elim (fun e => (co e).imp .inl id) fun e => .inl (.inr e)
  have new : (B.taken j x w).Past Cs j x :=
    ⟨mem_sdiff.2 ⟨t₁, (h.newest j y t₃).2⟩, t₂, t₄ ▸ (h.newest j y t₃).1, fun y e => by simp [taken, forgot, setMarks] at e⟩
  have old {n} (e : B.Owns j n) : n.1.salt j ≠ x.salt j := fun u => (h.owns j n e).used y t₃ (t₄.trans u.symm)
  refine ⟨h.newest' q, fun k n e => (ow e).elim (fun e => (h.owns k n e).next q) fun e => by rw [e.1, e.2]; exact new, fun k n n' e e' s => ?_,
    fun k l e => (h.listed k l e).imp id fun u v => (co v).elim u fun z => old (.inr ⟨l, z.1 ▸ e, rfl⟩) (z.2 ▸ rfl), h.views, h.chain,
    fun k n o e => { h.opened k n o e with }⟩
  rcases ow e with a | ⟨rfl, a⟩ <;> rcases ow e' with b | ⟨u, b⟩
  · exact h.salted k n n' a b s
  · subst u; exact (old a (b ▸ s)).elim
  · exact (old b (a ▸ s.symm)).elim
  · exact a.trans b.symm
theorem list (t : B.Joins j l) (q : Next C Cs Q G B B') (a : B'.called = (B.marked j l).called) (b : B'.coins = (B.marked j l).coins)
    (c : B'.lists = (B.marked j l).lists) : B'.Local Cs := by
  have ca {k u} : u ∈ B'.called k ↔ (k = j ∧ u = base l) ∨ u ∈ B.called k := a ▸ send_called
  have co {k n} : n ∈ B'.coins k ↔ n ∈ B.coins k ∧ ¬ (k = j ∧ n = l.coin) := b ▸ mem_less
  have li {k n} : B'.lists k n = if k = j ∧ n = l.coin then some (base l) else B.lists k n := c ▸ put_lists
  have ow {k n} (e : B'.Owns k n) : B.Owns k n := e.elim (fun e => .inl (co.1 e).1) fun ⟨l', e, u⟩ =>
    (ca.1 e).elim (fun z => .inl (by cases z.2; exact z.1 ▸ u ▸ t.coin)) fun z => .inr ⟨l', z, u⟩
  have pc : (base l).Paced := ⟨rfl, Nat.zero_le _, nofun, fun e => (e rfl).elim⟩
  refine ⟨h.newest' q, fun j n e => (h.owns j n (ow e)).next q, fun j n n' e e' => h.salted j n n' (ow e) (ow e'), fun k l' e => ?_, fun k v e => ?_,
    fun k v e v' e' s => ?_, fun k n o e => ?_⟩
  · rcases ca.1 e with ⟨rfl, u⟩ | e
    · cases u; exact ⟨t.valid, fun z => (co.1 z).2 ⟨rfl, rfl⟩⟩
    · exact (h.listed k l' e).imp id fun u v => u (co.1 v).1
  · rcases ca.1 e with ⟨rfl, rfl⟩ | u
    · exact ⟨e, pc, fun _ => rfl, fun _ _ => by simpa [View.upTo] using e⟩
    · obtain ⟨u₁, u₂, u₃, u₄⟩ := h.views k v u
      exact ⟨ca.2 (.inr u₁), u₂, u₃, fun i z => ca.2 (.inr (u₄ i z))⟩
  · rcases ca.1 e with ⟨rfl, rfl⟩ | e <;> rcases ca.1 e' with ⟨u, rfl⟩ | e'
    · exact .inl .rfl
    · exact (h.fresh t.coin e' s.symm).elim
    · exact (h.fresh t.coin (u ▸ e) s).elim
    · exact h.chain k v e v' e' s
  · rw [li] at e; split_ifs at e with u
    · obtain ⟨rfl, rfl⟩ := u; cases e
      exact ⟨rfl, ca.2 (.inl ⟨rfl, rfl⟩), pc, fun e => (e rfl).elim, fun v e s => (ca.1 e).elim (fun z => z.2 ▸ .rfl) fun z => (h.fresh t.coin z s).elim⟩
    · have := h.opened k n o e
      exact ⟨this.coin, ca.2 (.inr this.listed), this.paced, fun z => ca.2 (.inr (this.called z)),
        fun v z s => (ca.1 z).elim (fun w => (u ⟨w.1, by rw [← s, w.2]⟩).elim) fun w => this.last v w s⟩
theorem seeds {e} (ho : B.lists j n = some o) (no : o.seeds = none) (q : Next C Cs Q G B (B.put j { o with seeds := some e })) :
    (B.put j { o with seeds := some e }).Local Cs := by
  have a := h.opened j n o ho
  have st : o.steps = [] := by_contra fun z => a.paced.seeds z no
  refine ⟨h.newest, fun j n e => (h.owns j n e).next q, h.salted, h.listed, h.views, h.chain, fun k m u z => ?_⟩
  rw [put_lists] at z; split_ifs at z with w
  · obtain ⟨rfl, rfl⟩ := w; cases z
    exact ⟨rfl, a.listed, { a.paced with seeds := fun _ => nofun }, fun z => (z st).elim, fun v z s =>
      have b := a.last v z (s.trans a.coin); ⟨b.list, b.steps, fun u => (u (List.prefix_nil.1 (st ▸ b.steps))).elim⟩⟩
  · exact { h.opened k m u z with }
theorem step {count} {s : Step p} (t : B.Steps j n o s.numbers count) (len : s.picks.length = count) (fit : ∀ π ∈ s.picks, Fit π.chal)
    (q : Next C Cs Q G B (B.stepped j n o count s)) : (B.stepped j n o count s).Local Cs := by
  have a := h.opened j n o t.list
  have ca {k u} : u ∈ (B.stepped j n o count s).called k ↔ (k = j ∧ u = o.next s) ∨ u ∈ B.called k := send_called
  have li {k m} : (B.stepped j n o count s).lists k m = if k = j ∧ m = o.list.coin then some (o.next s) else B.lists k m := put_lists
  have nb {k l} (e : base l ∈ (B.stepped j n o count s).called k) : base l ∈ B.called k :=
    (ca.1 e).resolve_left fun z => by simpa using congrArg View.steps z.2
  have ow {k m} (e : (B.stepped j n o count s).Owns k m) : B.Owns k m := e.imp id fun ⟨l, e, u⟩ => ⟨l, nb e, u⟩
  have pc : (o.next s).Paced := ⟨by rw [View.next_told, List.length_append, t.told]; simp [View.picks],
    by rw [View.next_picks, List.length_append, len]; exact t.room,
    fun π e => (List.mem_append.1 (View.next_picks s ▸ e)).elim (a.paced.fit π) (fit π), fun _ => t.seeds⟩
  have last {v} (e : v ∈ B.called j) (z : v.list.coin = o.list.coin) : v.Before (o.next s) := (a.last v e (z.trans a.coin)).next s
  refine ⟨h.newest, fun j n e => (h.owns j n (ow e)).next q, fun j n n' e e' => h.salted j n n' (ow e) (ow e'), fun k l e => h.listed k l (nb e),
    fun k v e => ?_, fun k v e v' e' z => ?_, fun k m u e => ?_⟩
  · rcases ca.1 e with ⟨rfl, rfl⟩ | u
    · refine ⟨ca.2 (.inr a.listed), pc, fun z => by simp at z, fun i pos => ?_⟩
      by_cases lt : o.steps.length < i
      · rwa [show (o.next s).upTo i = o.next s by simp [View.upTo, View.next, List.take_of_length_le, Nat.succ_le_of_lt lt]]
      · have ne : o.steps ≠ [] := fun z => lt (by simpa [z] using pos)
        rw [show (o.next s).upTo i = o.upTo i by simp [View.upTo, View.next, List.take_append_of_le_length (not_lt.1 lt)]]
        exact ca.2 (.inr ((h.views _ o (a.called ne)).2.2.2 i pos))
    · obtain ⟨u₁, u₂, u₃, u₄⟩ := h.views k v u
      exact ⟨ca.2 (.inr u₁), u₂, u₃, fun i z => ca.2 (.inr (u₄ i z))⟩
  · rcases ca.1 e with ⟨rfl, rfl⟩ | e <;> rcases ca.1 e' with ⟨u, rfl⟩ | e'
    exacts [.inl .rfl, .inr (last e' z.symm), .inl (last (u ▸ e) z), h.chain k v e v' e' z]
  · rw [li] at e; split_ifs at e with w
    · obtain ⟨rfl, rfl⟩ := w; cases e
      exact ⟨rfl, ca.2 (.inr a.listed), pc, fun _ => ca.2 (.inl ⟨rfl, rfl⟩), fun v e z => (ca.1 e).elim (fun u => u.2 ▸ .rfl) (last · z)⟩
    · have := h.opened k m u e
      exact ⟨this.coin, ca.2 (.inr this.listed), this.paced, fun z => ca.2 (.inr (this.called z)),
        fun v z c => (ca.1 z).elim (fun y => (w ⟨y.1, by rw [← c, y.2]; rfl⟩).elim) fun y => this.last v y c⟩
/-- **Each move keeps the invariant.** -/
theorem next (q : Next C Cs Q G B B') : B'.Local Cs := by
  have lv {j n keep} (q : Next C Cs Q G B (B.leave j n keep)) : (B.leave j n keep).Local Cs :=
    h.fades q rfl (fun _ _ e => (mem_less.1 e).1) fun k m o e => by rw [leave_lists] at e; split_ifs at e; exact e
  have q' := q
  cases q with
  | quiet q => cases q with
    | take t => exact h.take t q'
    | seeds a b => exact h.seeds a b q'
    | close | free => exact lv q'
    | @restart j =>
      refine h.fades q' rfl (fun k n e => ?_) fun k n o e => ?_ <;> simp only [restarted, setMarks, update_apply] at e <;> split_ifs at e
      exacts [e.elim, e, e]
    | _ => exact h.fades q' (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (fun _ _ => id) fun _ _ _ => id
  | list t | complete t | voided t => refine h.list t q' ?_ ?_ ?_ <;> dsimp only [Book.listed, Book.completed, Book.voided, Book.note]
  | step t a b => exact h.step t a b q'
  | _ => exact h.fades q' (by dsimp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks]) (fun _ _ => id) fun _ _ _ => id
end Local
theorem Local.first : Local Cs ({} : Book p) := by constructor <;> simp [Owns]
end Book

end LargeFew
