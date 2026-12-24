import OutsideTables.Proof.Wire.Ends.Inv

/-! # A step of the book keeps the invariant, and its message is allowed -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp)
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key} {H : Bytes → Out}
  {s : State R} {B B₂ : Board R} {B' : Book p} {V' : Vault p}

theorem jobOf_congr {s' : State R} {b x ν} (a : ∀ n, x.Has b (.attempt n) → s'.noise n = s.noise n ∧ s'.vault.items.nonces n = s.vault.items.nonces n)
    (k : ∀ n, x.Has b (.kit n) → s'.vault.items.kits n = s.vault.items.kits n) : jobOf key s' b x ν = jobOf key s b x ν := by
  simp only [jobOf, truth]
  congr 2 <;> funext n <;> split_ifs with h <;> first | rfl | simp only [a n h] | simp only [k n h]
/-- The signer holds the item, or has listed it. -/
def Had (B : Book p) (j : p.Holder) (y : Item) : Prop := B.mark j y ≠ .spent ∨ ∃ l, .list l ∈ B.called j ∧ (y = .coin l.coin ∨ y ∈ l.items)
theorem Had.held {B : Book p} (h : B.Local Cs) {j y} (a : Had B j y) : B.Held Cs j y := by
  rcases a with a | ⟨l, a, rfl | b⟩
  exacts [h.marks j y a, (h.listed j l a).coin, ((h.listed j l a).items y b).1]
/-- What a step beside the key and Commit leaves. -/
structure Left (B : Book p) (V : Vault p) (B' : Book p) (V' : Vault p) : Prop where
  (key : B'.key = B.key) (made : B.made ⊆ B'.made) (committed : B'.committed = B.committed) (tries : B'.tries = B.tries)
  (nonces : ∀ n, .attempt n ∈ B.made → V'.items.nonces n = V.items.nonces n) (kits : ∀ n, .kit n ∈ B.made → V'.items.kits n = V.items.kits n)
theorem Goes.left {ans gate x r} {B : Book p} {V} (h : Goes H key C Cs cap ans gate B V x r B' V') (a : x ≠ .key) (b : ∀ a u, x ≠ .commit a u) :
    Left B V B' V' := by
  have still {D : Book p} {W : Vault p} (e : Grown V W) (a : D.key = B.key) (b : D.made = B.made) (c : D.committed = B.committed) (d : D.tries = B.tries) :
      Left B V D W := ⟨a, b.ge, c, d, fun _ _ => by rw [e.1], fun _ _ => by rw [e.1]⟩
  cases h with
  | key | known => exact (a rfl).elim
  | commit => exact (b _ _ rfl).elim
  | nonce _ h => exact ⟨rfl, Set.subset_insert .., rfl, rfl, fun n m => update_of_ne (by rintro rfl; exact h m) .., fun _ _ => rfl⟩
  | kit _ h => exact ⟨rfl, Set.subset_insert .., rfl, rfl, fun _ _ => rfl, fun n m => update_of_ne (by rintro rfl; exact h m) ..⟩
  | plus _ e | failed _ e | mask _ _ _ e | masks _ _ _ e => refine still e ?_ ?_ ?_ ?_ <;> try dsimp only [Book.close, leave, masked, calls, Book.put, setMarks, note]
  | _ => refine still (.refl _) ?_ ?_ ?_ ?_ <;>
      try dsimp only [drawn, joined, taken, dropped, listed, completed, answered, freed, restarted, Book.close, leave, calls, Book.put, setMarks, note]
theorem Kept.after (k : Kept C Cs cap key s) (l : Left s.desk.book s.vault B' V') (st : s.desk.book.Stays Cs B') (loc : B'.Local Cs)
    (t : ∀ j y, Had B' j y → Had s.desk.book j y ∨
      ∀ x ∈ B'.orders (batch y), ∀ a ∉ C, s.given (batch y) a = some (own (B'.kept j (batch y)) (batch y) x a)) : Kept C Cs cap key (s.after B' V') := by
  refine ⟨fun z e => k.pub z (l.key ▸ e), loc, ?_, k.off, fun n e => ?_, fun b ν e => ⟨l.key ▸ (k.named b ν e).1, (k.named b ν e).2⟩, fun a b e => ?_,
    k.given, fun j y e => (t j y e).elim (fun e x hx a ha => ?_) id⟩
  · have := k.counted; simp only [Counted, State.after, l.committed, l.tries]; exact this
  · obtain ⟨a, b, x, c, d⟩ := k.committed n (l.committed ▸ e)
    exact ⟨l.made a, b, x, st.orders _ _ c, d⟩
  · obtain ⟨u, v, x, c, d, f, g⟩ := k.handed a b e
    exact ⟨u, v, x, st.orders _ _ c, d, fun n m => l.committed ▸ f n m, fun n m => l.made (g n m)⟩
  · have h := e.held k.loc
    obtain ⟨z, hz, -⟩ := h.2.2
    obtain rfl : z = x := Option.some.inj ((st.orders _ _ hz).symm.trans hx)
    exact (k.took j y e z hz a ha).trans (congrArg (fun c => some (own c _ z a)) (st.gone _ _ h.1 h.2.1).2.1.symm)
/-- The views of the board follow those of the book. -/
structure Views (B : Book p) (who : Label R → Finset p.Holder) : Prop where
  lists : ∀ j l, j ∈ who (.list l) ↔ .list l ∈ B.called j
  masks : ∀ j l i π, j ∈ who (.mask l i π) ↔ .mask l i π ∈ B.called j
  opens : (∀ j l i π v, j ∈ who (.open l i π v) → .mask l i π ∈ B.called j ∧ ∀ o ∈ B.lists j l.coin, o.told i = some v) ∧
    ∀ j n, ∀ o ∈ B.lists j n, ∀ i π v, o.picks[i]? = some π → o.told i = some v → j ∈ who (.open o.list i π v)
  answers : ∀ j l i π v, (∃ e, j ∈ who (.answer l i π v e)) ↔ .answer l i π v ∈ B.called j
theorem Follows.views (f : Follows key s B) : Views s.desk.book B.who := ⟨f.lists, f.masks, f.opens, f.answers⟩
theorem Follows.after (k : Kept C Cs cap key s) (f : Follows key s B) (l : Left s.desk.book s.vault B' V') (st : s.desk.book.Stays Cs B') {who}
    (v : Views B' who) : Follows key (s.after B' V') { B with who := who } := by
  refine ⟨f.stored.trans (by rw [← l.key]; rfl), f.handed, f.given, fun b => ⟨(f.jobs b).1, fun J e => ?_⟩, ?_, v.lists, v.masks, v.opens, v.answers⟩
  · obtain ⟨x, hx, rfl⟩ := (f.jobs b).2 J e
    obtain ⟨a, ha⟩ : ∃ a, (a, b) ∈ s.desk.handed := by
      by_contra n; rw [(f.jobs b).1.2 (by simpa using n)] at e; cases e
    obtain ⟨-, -, z, hz, -, c, d⟩ := k.handed a b ha
    obtain rfl : z = x := Option.some.inj (hz.symm.trans hx)
    exact ⟨z, st.orders _ _ hx, (jobOf_congr (s := s) (s' := s.after B' V') (fun n m => ⟨rfl, l.nonces n (k.committed n (c n m)).1⟩) fun n m => l.kits n (d n m)).symm⟩
  · exact f.count.trans (by simp only [State.after, l.committed])
/-- A move that adds no view and no told number. -/
theorem Views.same {B : Book p} {who : Label R → Finset p.Holder} (v : Views B who) (c : B'.called = B.called)
    (l : ∀ j n o', B'.lists j n = some o' → ∃ o, B.lists j n = some o ∧ o'.list = o.list ∧ o'.picks = o.picks ∧ o'.told = o.told) : Views B' who := by
  refine ⟨c ▸ v.lists, c ▸ v.masks, ⟨fun j k i π u e => ⟨c ▸ (v.opens.1 j k i π u e).1, fun o' ho => ?_⟩, fun j n o' ho i π u a b => ?_⟩, c ▸ v.answers⟩
  · obtain ⟨o, a, -, -, d⟩ := l j _ o' ho
    exact d ▸ (v.opens.1 j k i π u e).2 o a
  · obtain ⟨o, e, f, g, h⟩ := l j n o' ho
    exact f ▸ v.opens.2 j n o e i π u (g ▸ a) (h ▸ b)
theorem mem_joins {who : Label R → Finset p.Holder} {j k l l'} : k ∈ update who l (insert j (who l)) l' ↔ (k = j ∧ l' = l) ∨ k ∈ who l' := by
  by_cases e : l' = l
  · subst e; simp
  · simp [e]
theorem lists_put {B : Book p} {j n o o'} (ho : B.lists j n = some o) (a : o'.list = o.list) (b : o'.picks = o.picks) (c : o'.told = o.told) (k m u)
    (e : (B.put j n o').lists k m = some u) : ∃ w, B.lists k m = some w ∧ u.list = w.list ∧ u.picks = w.picks ∧ u.told = w.told := by
  rw [put_lists] at e; split_ifs at e with h
  · obtain ⟨rfl, rfl⟩ := h; cases e; exact ⟨o, ho, a, b, c⟩
  · exact ⟨u, e, rfl, rfl, rfl⟩
theorem lists_leave {B : Book p} {j n keep} (k m u) (e : (B.leave j n keep).lists k m = some u) :
    ∃ w, B.lists k m = some w ∧ u.list = w.list ∧ u.picks = w.picks ∧ u.told = w.told := by
  rw [leave_lists] at e; split_ifs at e; exact ⟨u, e, rfl, rfl, rfl⟩
theorem had_leave {B : Book p} {j n keep k y} (e : Had (B.leave j n keep) k y) : Had B k y :=
  e.imp (fun e => by rw [leave_mark] at e; grind [In]) id

/-- An item that a signer has was handed by all honest helpers. -/
theorem Inv.holds (i : Inv C Cs cap key s B) (hC : ∃ a, a ∉ C) {j y S} (h : Had s.desk.book j y) (e : s.desk.book.setOf y = some S) : B.Holds C S y := by
  obtain ⟨x, hx, has⟩ := (h.held i.1.loc).2.2
  have all (a) (ha : a ∉ C) : (a, batch y) ∈ s.desk.handed := (i.1.given a _).1 (by rw [i.1.took j y h x hx a ha]; nofun)
  obtain ⟨a, ha⟩ := hC
  obtain ⟨J, hJ⟩ := Option.ne_none_iff_exists'.1 fun n => (i.2.jobs _).1.1 n a (all a ha)
  obtain ⟨z, hz, rfl⟩ := (i.2.jobs _).2 J hJ
  obtain rfl : z = x := Option.some.inj (hz.symm.trans hx)
  exact ⟨_, hJ, has, show z.signers = S by simpa [Book.setOf, hx] using e, fun a ha => i.2.handed ▸ all a ha⟩
/-- The commitments of an honest keeper, as the signer keeps them. -/
theorem Inv.sealed (i : Inv C Cs cap key s B) {j y a} (h : Had s.desk.book j y) (ha : a ∉ C) : ∃ x, x.Has (batch y) y ∧
    B.sealed (batch y) a = own (s.desk.book.kept j (batch y)) (batch y) x a := by
  obtain ⟨x, hx, has⟩ := (h.held i.1.loc).2.2
  exact ⟨x, has, by rw [Board.sealed, i.2.given, i.1.took j y h x hx a ha]; rfl⟩

theorem inv_step (hC : ∃ a, a ∉ C) {gate x r} (e : R.L × R.K) (i : Inv C Cs cap key s B) (h₁ : x ≠ .key) (h₂ : ∀ a u, x ≠ .commit a u)
    (h₃ : ∀ n i, x ≠ .ask n i)
    (h₄ : ∀ j b w c, x = .take j b w c → gate → ∀ y ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b y a))
    (g : Goes H key C Cs cap (half key) gate s.desk.book s.vault x r B' V') : match sends B' e x r with
      | none => Inv C Cs cap key (s.after B' V') B
      | some (j, l) => B.Allows C Cs cap (.send j l) ∧ Inv C Cs cap key (s.after B' V') (joins B j l) := by
  have lf := g.left h₁ h₂
  obtain ⟨st, loc⟩ := i.1.loc.next g.next
  have v := i.2.views
  have L := i.1.loc
  have go {who} (t : ∀ j y, Had B' j y → Had s.desk.book j y) (w : Views B' who) : Inv C Cs cap key (s.after B' V') { B with who := who } :=
    ⟨i.1.after lf st loc fun j y e => .inl (t j y e), i.2.after i.1 lf st w⟩
  have quiet (t : ∀ j y, Had B' j y → Had s.desk.book j y) (c : B'.called = s.desk.book.called)
      (k : ∀ j n o', B'.lists j n = some o' → ∃ o, s.desk.book.lists j n = some o ∧ o'.list = o.list ∧ o'.picks = o.picks ∧ o'.told = o.told) :
      Inv C Cs cap key (s.after B' V') B := go t (v.same c k)
  have same : ∀ j n o', s.desk.book.lists j n = some o' → ∃ o, s.desk.book.lists j n = some o ∧ o'.list = o.list ∧ o'.picks = o.picks ∧ o'.told = o.told :=
    fun _ _ o e => ⟨o, e, rfl, rfl, rfl⟩
  have listing {j l} (t : s.desk.book.Lists j l) (hm : B'.mark = (s.desk.book.listed j l).mark) (c : B'.called = (s.desk.book.listed j l).called)
      (hl : B'.lists = (s.desk.book.listed j l).lists) :
      B.Allows C Cs cap (.send j (.list l)) ∧ Inv C Cs cap key (s.after B' V') (joins B j (.list l)) := by
    have hc : Had s.desk.book j (.coin l.coin) := .inl (by simp [t.coin])
    have hi (y) (a : y ∈ l.items) : Had s.desk.book j y := .inl (by simp [(t.items y a).1])
    have sg := (hc.held L).signs (L.joins t)
    have old {l' : Listing p} (a : .list l' ∈ s.desk.book.called j) : l'.coin ≠ l.coin := L.fresh t a
    refine ⟨⟨sg.1, sg.2, i.holds hC hc (L.joins t), fun y a => i.holds hC (hi y a) ((t.items y a).2.trans (L.joins t)), fun u ha => ?_,
      fun l' a b => old ((v.lists ..).1 b) a⟩, go (fun k y a => ?_) ⟨fun k l' => ?_, fun k l' n π => ?_, ⟨fun k l' n π u a => ?_, fun k n o a m π u b d => ?_⟩,
        fun k l' n π u => ?_⟩⟩
    · obtain ⟨x, has, a⟩ := i.sealed hc ha
      have b : nameOf (batch (.coin l.coin)) l.coin.unpair.2 = l.coin := Nat.pair_unpair _
      rw [t.sealed]; erw [a]
      simp only [own, b, show l.coin.unpair.2 < x.coins from has.2, true_and, if_true]
    · rcases a with a | ⟨l', a, b⟩
      · rw [hm, listed_mark] at a
        by_cases u : k = j ∧ y ∈ l.items
        · exact u.1 ▸ hi y u.2
        · exact .inl (by grind)
      · rcases listed_called.1 (c ▸ a) with ⟨rfl, ⟨⟩⟩ | a
        · exact b.elim (fun b => b ▸ hc) (hi y)
        · exact .inr ⟨l', a, b⟩
    · simp [mem_joins, c, listed_called, v.lists]
    · simp [mem_joins, c, listed_called, v.masks]
    · have a := v.opens.1 k l' n π u (by simpa [mem_joins] using a)
      refine ⟨c ▸ listed_called.2 (.inr a.1), fun o ho => ?_⟩
      rw [hl, Option.mem_def, listed_lists] at ho; split_ifs at ho with w
      · exact (old (w.1 ▸ (L.masked _ _ _ _ a.1).1) w.2).elim
      · exact a.2 o ho
    · rw [hl, Option.mem_def, listed_lists] at a; split_ifs at a with w
      · cases a; cases d
      · exact mem_joins.2 (.inr (v.opens.2 _ n o a m π u b d))
    · simp [mem_joins, c, listed_called, v.answers]
  have masking {j n o π} (ho : s.desk.book.lists j n = some o) (lt : o.picks.length < o.list.positions.length)
      (hm : B'.mark = (s.desk.book.masked j n o π).mark) (c : B'.called = (s.desk.book.masked j n o π).called) (hl : B'.lists = (s.desk.book.masked j n o π).lists) :
      B.Allows C Cs cap (.send j (.mask o.list o.picks.length π)) ∧ Inv C Cs cap key (s.after B' V') (joins B j (.mask o.list o.picks.length π)) := by
    have a := L.opened j n o ho
    have nx := a.next lt
    refine ⟨⟨(L.listed _ _ a.called).signs.1, (v.lists ..).2 a.called, lt, fun l' n' π' b d => ?_⟩, go (fun k y b => ?_)
      ⟨fun k l' => ?_, fun k l' n π => ?_, ⟨fun k l' n π u b => ?_, fun k n' o' b m π' u d f => ?_⟩, fun k l' n π u => ?_⟩⟩
    · have := (L.masked _ _ _ _ ((v.masks ..).1 d)).2.2; grind
    · exact b.imp (fun b => by rw [hm, masked_mark] at b; grind) fun ⟨l', b, d⟩ => ⟨l', by simpa [c, masked_called] using b, d⟩
    · simp [mem_joins, c, masked_called, v.lists]
    · simp [mem_joins, c, masked_called, v.masks]
    · have b := v.opens.1 k l' n π u (by simpa [mem_joins] using b)
      refine ⟨c ▸ masked_called.2 (.inr b.1), fun o' h' => ?_⟩
      rw [hl, Option.mem_def, masked_lists] at h'; split_ifs at h' with w
      · cases h'; exact b.2 o (by rw [w.1, w.2]; exact ho)
      · exact b.2 o' h'
    · rw [hl, Option.mem_def, masked_lists] at b; split_ifs at b with w
      · cases b; obtain ⟨rfl, rfl⟩ := w
        have := a.told m (by simp [show o.told m = _ from f])
        exact mem_joins.2 (.inr (v.opens.2 _ _ o ho m π' u (by rwa [List.getElem?_append_left this] at d) f))
      · exact mem_joins.2 (.inr (v.opens.2 _ n' o' b m π' u d f))
    · simp [mem_joins, c, masked_called, v.answers]
  cases g with
  | key | known => exact (h₁ rfl).elim
  | commit => exact (h₂ _ _ rfl).elim
  | ask => exact (h₃ _ _ rfl).elim
  | refused => cases x <;> simp only [sends, Call.refuse, if_false] <;> exact quiet (fun _ _ => id) rfl same
  | nonce | kit | plus | order | draw | join | untaken | drop => exact quiet (fun _ _ => id) rfl same
  | @take j b w c hb hg =>
    refine ⟨i.1.after lf st loc fun k y a => ?_, i.2.after i.1 lf st (v.same rfl same)⟩
    by_cases u : k = j ∧ batch y = b
    · obtain ⟨rfl, rfl⟩ := u
      refine .inr fun x hx a ha => (h₄ _ _ _ _ rfl hg x hx a ha).trans ?_
      simp only [taken, update_self]
    · refine .inl (a.imp (fun a => ?_) id)
      have : (s.desk.book.taken j b w c).mark k y = _ := setMarks_mark (B := s.desk.book.dropped j b) _
      rw [this] at a
      split_ifs at a with d f
      · obtain ⟨_, -, f, -⟩ := f; exact (u ⟨d, f⟩).elim
      exacts [d ▸ a, a]
  | @list j n _ _ _ l a t =>
    have : (s.desk.book.listed j l).lists j n = some { list := l } := listed_lists.trans (if_pos ⟨rfl, by rw [a]; rfl⟩)
    simp only [sends, this, Option.map_some]
    exact listing t rfl rfl rfl
  | @complete j n _ _ named l c a t =>
    have : (s.desk.book.completed j l c named.isSome).lists j n = some { list := l } := listed_lists.trans (if_pos ⟨rfl, by rw [a]; rfl⟩)
    simp only [sends, this, Option.map_some]
    exact listing t rfl rfl rfl
  | seeds ho | refuse ho => exact quiet (fun _ _ => id) rfl (lists_put ho rfl rfl rfl)
  | failed _ _ hx =>
    have := quiet (fun _ _ => had_leave) rfl lists_leave
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp only [sends, Call.refuse, if_false] <;> exact this
  | mask ho _ lt | masks ho _ lt =>
    simp only [sends, note, masked_lists, and_self, if_true, bind, Option.bind_some, List.getElem?_concat_length, pure]
    exact masking ho lt rfl rfl rfl
  | @told j n o m u ho lt nt =>
    have a := L.opened j n o ho
    obtain ⟨π, hπ⟩ : ∃ π, o.picks[m]? = some π := ⟨_, List.getElem?_eq_getElem lt⟩
    simp only [sends, put_lists, and_self, if_true, bind, Option.bind_some, hπ, update_self, pure]
    have mk := (a.masks ..).2 hπ
    have new {v'} (b : j ∈ B.who (.open o.list m π v')) : False := by
      have := (v.opens.1 _ _ _ _ _ b).2 o (a.coin ▸ ho); rw [nt] at this; cases this
    refine ⟨⟨(L.listed _ _ a.called).signs.1, (v.masks ..).2 mk, fun _ => new⟩, go (fun _ _ => id)
      ⟨fun k l' => ?_, fun k l' n π => ?_, ⟨fun k l' m' π' u' b => ?_, fun k n' o' b m' π' u' d f => ?_⟩, fun k l' n π u => ?_⟩⟩
    · exact Iff.trans (by simp [mem_joins]) (v.lists k l')
    · exact Iff.trans (by simp [mem_joins]) (v.masks k l' n π)
    · rcases mem_joins.1 b with ⟨rfl, ⟨⟩⟩ | b
      · exact ⟨mk, fun o' h' => by rw [Option.mem_def, put_lists, if_pos ⟨rfl, a.coin⟩] at h'; cases h'; exact update_self ..⟩
      · have b := v.opens.1 _ _ _ _ _ b
        refine ⟨b.1, fun o' h' => ?_⟩
        rw [Option.mem_def, put_lists] at h'; split_ifs at h' with w
        · cases h'
          have := b.2 o (by rw [w.1, w.2]; exact ho)
          exact (update_of_ne (by rintro rfl; rw [nt] at this; cases this) ..).trans this
        · exact b.2 o' h'
    · rw [Option.mem_def, put_lists] at b; split_ifs at b with w
      · cases b; obtain ⟨rfl, rfl⟩ := w
        by_cases z : m' = m
        · subst z
          obtain rfl : u = u' := by simpa using f
          obtain rfl : π = π' := Option.some.inj (hπ.symm.trans d)
          exact mem_joins.2 (.inl ⟨rfl, rfl⟩)
        · exact mem_joins.2 (.inr (v.opens.2 _ _ o ho m' π' u' d ((update_of_ne z ..).symm.trans f)))
      · exact mem_joins.2 (.inr (v.opens.2 _ n' o' b m' π' u' d f))
    · exact Iff.trans (by simp [mem_joins]) (v.answers k l' n π u)
  | @answer j n o m π u ho hπ hu na =>
    have a := L.opened j n o ho
    have lp : m < o.picks.length := (List.getElem?_eq_some_iff.1 hπ).1
    have mk := a.marks m (lp.trans_le a.length)
    rw [if_neg na, if_neg na, if_pos lp] at mk
    simp only [sends, answered_lists, and_self, if_true, bind, Option.bind_some, hπ, hu, pure]
    have w : Views (s.desk.book.put j n { o with answered := insert m o.answered }) B.who := v.same rfl (lists_put ho rfl rfl rfl)
    refine ⟨⟨(L.listed _ _ a.called).signs.1, v.opens.2 _ _ o ho _ _ _ hπ hu, fun l' m' π' u' e' b d => ?_⟩, go (fun k y b => ?_)
      ⟨fun k l' => ?_, fun k l' n π => ?_, ⟨fun k l' m' π' u' b => ?_, fun k n' o' b m' π' u' d f => ?_⟩, fun k l' m' π' u' => ?_⟩⟩
    · have := (L.answered _ _ _ _ _ ((v.answers ..).1 ⟨e', d⟩)).2; grind
    · exact b.imp (fun b => by rw [answered_mark] at b; grind) fun ⟨l', b, d⟩ => ⟨l', by simpa [answered_called] using b, d⟩
    · simp [mem_joins, answered_called, v.lists]
    · simp [mem_joins, answered_called, v.masks]
    · have b := w.opens.1 k l' m' π' u' (by simpa [mem_joins] using b)
      exact ⟨answered_called.2 (.inr b.1), b.2⟩
    · exact mem_joins.2 (.inr (w.opens.2 _ n' o' b m' π' u' d f))
    · simp only [mem_joins, answered_called, ← v.answers, exists_or]
      refine or_congr ⟨fun ⟨_, a, b⟩ => ⟨a, by cases b; rfl⟩, fun ⟨a, b⟩ => ⟨e, a, by cases b; rfl⟩⟩ Iff.rfl
  | @respond j n o m ho ha =>
    have a := L.opened j n o ho
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (a.answered m ha).1
    obtain ⟨π, hπ⟩ : ∃ π, o.picks[m]? = some π := ⟨_, List.getElem?_eq_getElem (a.told m (by simp [hu]))⟩
    simp only [sends, ho, if_true, bind, Option.bind_some, hπ, hu, pure]
    refine ⟨⟨(L.listed _ _ a.called).signs.1, (v.answers ..).2 ((a.answers ..).2 ⟨ha, hπ, hu⟩)⟩, go (fun _ _ => id) ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩⟩
    · simpa [mem_joins] using v.lists
    · simpa [mem_joins] using v.masks
    · simpa [mem_joins] using v.opens.1
    · simpa [mem_joins] using v.opens.2
    · simpa [mem_joins] using v.answers
  | free | close | spendIn => exact quiet (fun _ _ => had_leave) rfl lists_leave
  | spend => exact quiet (fun k y b => b.imp (fun b => by simp only [setMarks_mark, update_apply] at b; grind) id) rfl same
  | @restart j =>
    refine quiet (fun k y b => b.imp (fun b => ?_) id) rfl fun k n o b => ?_
    · have : (s.desk.book.restarted j).mark k y = _ := setMarks_mark (B := s.desk.book) _
      rw [this] at b; grind
    · by_cases u : k = j
      · simp [restarted, u] at b
      · exact ⟨o, by simpa [restarted, setMarks, u] using b, rfl, rfl, rfl⟩

end OutsideTables.Wire.Ends
