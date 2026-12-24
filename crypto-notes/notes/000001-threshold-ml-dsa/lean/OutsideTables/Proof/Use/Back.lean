import OutsideTables.Proof.Use.Local

/-! # Where marks, lists and views after a move come from -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile}
namespace Book
variable {Cs : Finset p.Holder} {Q : ℕ} {G : Call p → Prop} {B B' : Book p} {j k : p.Holder} {n m : Name} {o : Open p} {y : Item} {l : Listing p}

theorem taken_mark {b w s} : (B.taken j b w s).mark k y = if k = j then (if ∃ x ∈ B.orders b, x.Has b y then .free else B.mark j y) else B.mark k y :=
  setMarks_mark (B := B.dropped j b) _
theorem restarted_mark : (B.restarted j).mark k y = if k = j then .spent else B.mark k y := setMarks_mark (B := B) _
theorem Next.unspent (h : B.Local Cs) (q : Next Cs Q G B B') (e : B'.mark k y ≠ .spent) :
    B.mark k y ≠ .spent ∨ ∃ b w s x, G (.take k b w s) ∧ B.orders b = some x ∧ x.Has b y := by
  have lst {j l} (t : B.Lists j l) (e : (B.listed j l).mark k y ≠ .spent) : B.mark k y ≠ .spent := by have := t.items y; rw [listed_mark] at e; grind
  have msk {j n o π} (ho : B.lists j n = some o) (lt : o.picks.length < o.list.positions.length) (e : (B.masked j n o π).mark k y ≠ .spent) : B.mark k y ≠ .spent := by
    have := (h.opened _ _ _ ho).next lt; rw [masked_mark] at e; grind
  cases q with
  | key | made | commit | ask => exact .inl e
  | @mask _ _ _ π ho _ lt | @masks _ _ _ π _ _ ho _ lt => exact .inl (msk (π := π) ho lt e)
  | complete t => exact .inl (lst t e)
  | quiet q =>
  cases q with
  | @take j b w s _ g =>
    rw [taken_mark] at e
    by_cases a : k = j ∧ ∃ x ∈ B.orders b, x.Has b y
    · obtain ⟨rfl, x, a⟩ := a; exact .inr ⟨b, w, s, x, g, a⟩
    · exact .inl (by grind)
  | list t => exact .inl (lst t e)
  | close => exact .inl (by rw [close, leave_mark] at e; grind [In])
  | free => exact .inl (by rw [freed, leave_mark] at e; grind [In])
  | answer => exact .inl (by rw [answered_mark] at e; grind)
  | spend => exact .inl (by simp only [setMarks_mark, update_apply] at e; grind)
  | restart => exact .inl (by rw [restarted_mark] at e; grind)
  | _ => exact .inl e
theorem Next.keeps (h : B.Local Cs) (q : Next Cs Q G B B') (e : B.In k m y) :
    B'.In k m y ∨ B'.mark k y = .spent ∨ ∃ o i i', B.lists k m = some o ∧ G (.show k m i true) ∧ i < i' ∧ o.list.At i' y := by
  have lst {j l} (t : B.Lists j l) : (B.listed j l).In k m y := by have := t.items y; have := t.coin; simp only [In, listed_mark] at e ⊢; grind
  have msk {j n o π} (ho : B.lists j n = some o) (lt : o.picks.length < o.list.positions.length) : (B.masked j n o π).In k m y := by
    have := (h.opened _ _ _ ho).next lt; simp only [In, masked_mark] at e ⊢; grind
  cases q with
  | key | made | commit | ask => exact .inl e
  | @mask _ _ _ π ho _ lt | @masks _ _ _ π _ _ ho _ lt => exact .inl (msk (π := π) ho lt)
  | complete t => exact .inl (lst t)
  | quiet q =>
  cases q with
  | @take j b w s hb =>
    have a := h.marks k y (by simp only [In] at e; grind)
    have : ¬ (k = j ∧ ∃ x ∈ B.orders b, x.Has b y) := by rintro ⟨rfl, _, -, z, -⟩; exact a.2.1 (z ▸ hb)
    exact .inl (by simp only [In, taken_mark] at e ⊢; grind)
  | list t => exact .inl (lst t)
  | close => simp only [In, close, leave_mark] at e ⊢; grind
  | @free j n o i ho _ _ g =>
    by_cases a : (k = j ∧ m = n) ∧ ∃ i', i < i' ∧ o.list.At i' y
    · obtain ⟨⟨rfl, rfl⟩, i', a⟩ := a; exact .inr (.inr ⟨o, i, i', ho, g, a⟩)
    · simp only [In, freed, leave_mark, Listing.mem_drop] at e ⊢; grind
  | answer => simp only [In, answered_mark] at e ⊢; grind
  | spend => simp only [In, setMarks_mark, update_apply] at e ⊢; grind
  | restart => simp only [In, restarted_mark] at e ⊢; grind
  | _ => exact .inl e
theorem Next.lists_back (q : Next Cs Q G B B') {o'} (e : B'.lists k m = some o') : (∃ l, B.Lists k l ∧ m = l.coin ∧ o' = { list := l }) ∨
    ∃ o, B.lists k m = some o ∧ o'.list = o.list ∧ (∀ e, o'.seeds = some e → o.seeds = some e ∨ G (.seeds k m e)) ∧
      ∀ i ∈ o'.refused, i ∈ o.refused ∨ G (.show k m i false) := by
  have same (e : B.lists k m = some o') : ∃ o, B.lists k m = some o ∧ o'.list = o.list ∧ (∀ e, o'.seeds = some e → o.seeds = some e ∨ G (.seeds k m e)) ∧
      ∀ i ∈ o'.refused, i ∈ o.refused ∨ G (.show k m i false) := ⟨o', e, rfl, fun _ => .inl, fun _ => .inl⟩
  have put {j n o u} (ho : B.lists j n = some o) (z : (if k = j ∧ m = n then some u else B.lists k m) = some o') (a : u.list = o.list)
      (b : ∀ e, u.seeds = some e → o.seeds = some e ∨ G (.seeds j n e)) (c : ∀ i ∈ u.refused, i ∈ o.refused ∨ G (.show j n i false)) :
      ∃ o, B.lists k m = some o ∧ o'.list = o.list ∧ (∀ e, o'.seeds = some e → o.seeds = some e ∨ G (.seeds k m e)) ∧
      ∀ i ∈ o'.refused, i ∈ o.refused ∨ G (.show k m i false) := by
    split_ifs at z with x
    · obtain ⟨rfl, rfl⟩ := x; cases z; exact ⟨o, ho, a, b, c⟩
    · exact same z
  have lst {j l} (t : B.Lists j l) (z : (B.listed j l).lists k m = some o') : (∃ l, B.Lists k l ∧ m = l.coin ∧ o' = { list := l }) ∨ B.lists k m = some o' := by
    rw [listed_lists] at z; split_ifs at z with x
    · obtain ⟨rfl, rfl⟩ := x; cases z; exact .inl ⟨l, t, rfl, rfl⟩
    · exact .inr z
  cases q with
  | key | made | commit | ask => exact .inr (same e)
  | mask ho | masks ho => exact .inr (put ho (masked_lists.symm.trans e) rfl (fun _ => .inl) fun _ => .inl)
  | complete t => exact (lst t e).imp id same
  | quiet q =>
  cases q with
  | list t => exact (lst t e).imp id same
  | seeds ho _ g => exact .inr (put ho (put_lists.symm.trans e) rfl (fun _ z => .inr (Option.some.inj z ▸ g)) fun _ => .inl)
  | told ho => exact .inr (put ho (put_lists.symm.trans e) rfl (fun _ => .inl) fun _ => .inl)
  | refuse ho _ _ g => exact .inr (put ho (put_lists.symm.trans e) rfl (fun _ => .inl) fun _ z => z.elim (fun z => .inr (z ▸ g)) .inl)
  | answer ho => exact .inr (put ho (answered_lists.symm.trans e) rfl (fun _ => .inl) fun _ => .inl)
  | close => rw [close, leave_lists] at e; split_ifs at e; exact .inr (same e)
  | free => rw [freed, leave_lists] at e; split_ifs at e; exact .inr (same e)
  | @restart j =>
    by_cases x : k = j
    · simp [restarted, x] at e
    · exact .inr (same (by simpa [restarted, setMarks, x] using e))
  | _ => exact .inr (same e)
theorem Next.called_back (q : Next Cs Q G B B') {v} (e : v ∈ B'.called k) : v ∈ B.called k ∨
    (∃ l, B.Lists k l ∧ v = .list l ∧ ∀ y ∈ l.items, B'.mark k y = .listed l.coin) ∨
    (∃ n o π, B.lists k n = some o ∧ o.seeds ≠ none ∧ v = .mask o.list o.picks.length π) ∨
    ∃ n o i π u, B.lists k n = some o ∧ (i = 0 ∨ i - 1 ∈ o.refused) ∧ v = .answer o.list i π u := by
  have lst {j l} (t : B.Lists j l) (e : v ∈ (B.listed j l).called k) :
      v ∈ B.called k ∨ ∃ l', B.Lists k l' ∧ v = .list l' ∧ ∀ y ∈ l'.items, (B.listed j l).mark k y = .listed l'.coin :=
    (listed_called.1 e).symm.imp id fun ⟨a, b⟩ => ⟨l, a ▸ t, b, fun y z => by rw [listed_mark, if_pos a, if_neg (fun e => Listing.not_coin (e ▸ z)), if_pos z]⟩
  cases q with
  | key | made | commit | ask => exact .inl e
  | mask ho hs | masks ho hs => exact (masked_called.1 e).symm.imp id fun ⟨a, b⟩ => .inr (.inl ⟨_, _, _, a ▸ ho, hs, b⟩)
  | complete t => exact (lst t e).imp id .inl
  | quiet q =>
  cases q with
  | list t => exact (lst t e).imp id .inl
  | answer ho _ _ _ c => exact (answered_called.1 e).symm.imp id fun ⟨a, b⟩ => .inr (.inr ⟨_, _, _, _, _, a ▸ ho, c, b⟩)
  | _ => exact .inl e
/-- An honest signer has left the list `l`, and did not answer at `i`, nor mask there if the item is the kit. -/
def Left (Cs : Finset p.Holder) (B : Book p) (y : Item) (l : Listing p) (i : ℕ) : Prop := ∃ j ∈ l.signers \ Cs, .list l ∈ B.called j ∧ B.lists j l.coin = none ∧
  (∀ π v, .answer l i π v ∉ B.called j) ∧ ∀ κ, y = .kit κ → ∀ π, .mask l i π ∉ B.called j
theorem Left.next {i} (a : Left Cs B y l i) (h : B.Local Cs) (q : Next Cs Q G B B') : Left Cs B' y l i := by
  obtain ⟨j, s, c, e, u, w⟩ := a
  have no {n o} (ho : B.lists j n = some o) : o.list ≠ l := fun z => by rw [← z, (h.opened _ _ _ ho).coin, ho] at e; cases e
  refine ⟨j, s, (h.next q).1.called _ _ c, by_contra fun z => ?_, fun π v z => ?_, fun κ x π z => ?_⟩
  · obtain ⟨o, z⟩ := Option.ne_none_iff_exists'.1 z
    rcases q.lists_back z with ⟨l', t, x, -⟩ | ⟨o, x, -⟩
    exacts [h.fresh t c x, by rw [e] at x; cases x]
  · rcases q.called_back z with z | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, ho, _, z⟩
    exacts [u π v z, no ho (by cases z; rfl)]
  · rcases q.called_back z with z | ⟨_, _, ⟨⟩, _⟩ | ⟨_, _, _, ho, _, z⟩ | ⟨_, _, _, _, _, _, _, ⟨⟩⟩
    exacts [w κ x π z, no ho (by cases z; rfl)]
end Book

end OutsideTables
