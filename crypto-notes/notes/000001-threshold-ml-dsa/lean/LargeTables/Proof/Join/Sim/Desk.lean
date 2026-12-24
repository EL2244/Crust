import LargeTables.Proof.Join.Sim.DeskSend

/-! # A move reads neither the drawn items nor the memory on items with no mark -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine Over
open LargeTables.Wire (Mine Desk Move With)
open MoulinTables (Name Item Shares)
variable {p : Profile} {R : Wire.Rings p} {X : Type} {Y : X → Type} (C : Finset p.Party) (Q : ℕ) (hashed : Bytes → With R X Y Out) (ν : Shares → PMF Pair)

theorem leaves_mono {Q α : Type} {A : Q → Type} {P P' : α → Prop} {x : Prog Q A α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  rw [← bind_pure x]; exact leaves_bind h i
theorem move_release (W : Desk R) (j n D c π) : W.move C Q hashed ν (.release j n D c π) = (W.book.next j n D c).elim (pure (none, W)) fun o =>
    (if j ∈ Wire.keepers o.view.list.signers ∧ o.view.counts.length = 1 then π.holds C o.view j ((W.mine j).numbers o.chals o.view) else pure True) >>= fun ok =>
      if ok then (fun u => (some u, { W with book := Wire.still C Q W.book (.release j n D c) })) <$> (W.mine j).send C j o.chals W.matrix 0 (.release o.view)
      else pure (none, W) := by
  simp only [Desk.move]
  congr 1; funext o
  by_cases h : j ∈ Wire.keepers o.view.list.signers ∧ o.view.counts.length = 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
theorem booked_adjust (W : Desk R) (made keyed) (mine : p.Party → Mine R) (hk : W.book.key ≠ none) {x : Call p} (hx : Late x) :
    (adjust W made keyed mine).booked C Q hashed x = (fun r => (r.1, adjust r.2 made keyed mine)) <$> W.booked C Q hashed x := by
  have := step_tw C Q made keyed hk hx
  simp only [Desk.booked, Functor.map_map]
  rw [show (adjust W made keyed mine).book = tw made keyed W.book from rfl, this, serve_map, Functor.map_map]; rfl
theorem booked_leaves (W : Desk R) {x : Call p} {P : x.Reply × Book p → Prop} (h : Leaves P (Book.step C Q x W.book)) :
    Leaves (fun r => P (r.1, r.2.book) ∧ r.2.mine = W.mine) (W.booked C Q hashed x) :=
  leaves_map (leaves_mono (leaves_serve h _ _) fun _ e => ⟨e, rfl⟩)
theorem Firm.still {W W' : Desk R} (h : Firm W.book W'.book) (e : W'.mine = W.mine) : Still W W' := ⟨e, h.key, h.made, h.mark, h.listed⟩

section
variable (W : Desk R) (made : Set Item) (keyed : Prop) (mine : p.Party → Mine R)
theorem adj_book : (adjust W made keyed mine).book = tw made keyed W.book := (rfl)
theorem adj_mine : (adjust W made keyed mine).mine = mine := (rfl)
theorem adj_committed : (adjust W made keyed mine).committed = W.committed := (rfl)
theorem adj_matrix : (adjust W made keyed mine).matrix = W.matrix := (rfl)
theorem adj_waits (j a) : (adjust W made keyed mine).Waits Q j a = W.Waits Q j a := (rfl)
theorem adj_shown (j n i) : (adjust W made keyed mine).shown j n i = W.shown j n i := (rfl)
theorem adj_commits (j a) : (adjust W made keyed mine).commits j a = adjust (W.commits j a) made keyed mine := by
  simp only [Desk.commits, adj_book, tw_committed]; split_ifs <;> rfl
end

theorem move_adjust (W : Desk R) (made keyed) (mine : p.Party → Mine R) (hk : W.book.key ≠ none) (hl : Listed W.book)
    (ha : ∀ j y, W.book.mark j y ≠ none → (mine j).key = (W.mine j).key ∧ SameAt (mine j) (W.mine j) y) (x : Move R) :
    (adjust W made keyed mine).move C Q hashed ν x = (fun r => (r.1, adjust r.2 made keyed mine)) <$> W.move C Q hashed ν x := by
  obtain ⟨k, ek⟩ := Option.ne_none_iff_exists'.1 hk
  have all {j n o} (h : W.book.lists j n = some o) : (mine j).key = (W.mine j).key ∧ ∀ y ∈ Listing.all o.view.list, SameAt (mine j) (W.mine j) y :=
    ⟨(ha j _ ((hl j n o h).2 _ List.mem_cons_self)).1, fun y hy => (ha j y ((hl j n o h).2 y hy)).2⟩
  have st {x : Call p} (hx : Late x) : ({ adjust W made keyed mine with book := Wire.still C Q (adjust W made keyed mine).book x } : Desk R) =
      adjust { W with book := Wire.still C Q W.book x } made keyed mine := by rw [adj_book, still_tw C Q made keyed hk hx]; rfl
  rcases x with z | ⟨j, a⟩ | ⟨j, n, D, c, π⟩ | ⟨j, n, i, y⟩ | x
  · simp only [Desk.move, Functor.map_map]
  · simp only [Desk.move, adj_waits, adj_mine, adj_matrix, adj_commits]
    split_ifs with h
    · have s := (ha j (.attempt a) (by simp [h.1])).2
      simp only [map_bind, Functor.map_map, shares_eq j s, send_commit C j s]
    · rfl
  · rw [move_release, move_release, st (x := .release j n D c) trivial, adj_mine, adj_matrix, adj_book, tw_next]
    rcases e : W.book.next j n D c with _ | o
    · rfl
    · obtain ⟨o₀, h₀, e₀, hs⟩ := next_some e
      have a := all h₀; rw [← e₀] at a
      simp only [Option.elim_some]
      rw [map_bind, numbers_eq a.1 a.2, send_release C j a.1 hs a.2]
      congr 1; funext ok
      by_cases h : ok
      · rw [if_pos h, if_pos h, Functor.map_map]
      · rw [if_neg h, if_neg h]; rfl
  · simp only [Desk.move, adj_shown]
    rcases W.shown j n i with _ | v
    · rfl
    · simp only [Option.elim, map_bind, map_pure]
      congr 1; funext u; split_ifs <;> rfl
  · cases x with
    | plus κ l i => exact booked_adjust C Q hashed W made keyed mine hk (x := .plus κ l i) trivial
    | list j l =>
      simp only [Desk.move, booked_adjust C Q hashed W made keyed mine hk (x := .list j l) trivial, map_bind, bind_map_left]
      refine bind_leaves (booked_leaves C Q hashed W (step_some C Q ek _ ▸ list_sent C Q W.book k j l)) fun r hr => ?_
      split_ifs with h
      · have s := (ha j _ (hr.1 h _ List.mem_cons_self)).2
        simp only [adj_mine, adj_matrix, hr.2, send_list C j s, Functor.map_map]
      · rfl
    | number j n toss =>
      simp only [Desk.move, booked_adjust C Q hashed W made keyed mine hk (x := .number j n toss) trivial, map_bind, bind_map_left]
      refine bind_leaves (booked_leaves C Q hashed W (step_some C Q ek _ ▸ number_sent C Q W.book k j n toss)) fun r hr => ?_
      rcases e : r.1 with _ | o
      · rfl
      · obtain ⟨o₀, h₀, e₀⟩ := hr.1 o e
        have a := all h₀; have b := (hl j n o₀ h₀).1; rw [← e₀] at a b
        simp only [Option.elim, adj_mine, adj_matrix, hr.2, send_number C j a.1 b a.2, Functor.map_map]
    | take j a w =>
      simp only [Desk.move, adj_committed, map_pure]
      split_ifs
      · exact congrArg (fun V => pure (none, V)) (st (x := .take j a w) trivial)
      · rfl
    | close j n => simp only [Desk.move, st (x := .close j n) trivial, map_pure]
    | spend j y => simp only [Desk.move, st (x := .spend j y) trivial, map_pure]
    | restart j => simp only [Desk.move, st (x := .restart j) trivial, map_pure]
    | _ => rfl

theorem move_still (W : Desk R) (hl : Listed W.book) (x : Move R) : Lands (fun r => Still W r.2) (W.move C Q hashed ν x) := by
  have same : Still W W := (Firm.refl hl).still rfl
  have st {x : Call p} (hx : Late x) : Still W { W with book := Wire.still C Q W.book x } := (firm_still C Q hl hx).still rfl
  have bk {x : Call p} (hx : Late x) : Leaves (fun r => Still W r.2) (W.booked C Q hashed x) :=
    leaves_mono (booked_leaves C Q hashed W (firm_step C Q hl hx)) fun r hr => hr.1.still hr.2
  refine Lands.of_leaves ?_
  rcases x with z | ⟨j, a⟩ | ⟨j, n, D, c, π⟩ | ⟨j, n, i, y⟩ | x
  · exact leaves_map (leaves_all _ fun _ => same)
  · simp only [Desk.move]
    split_ifs
    · refine leaves_after _ fun _ => leaves_map (leaves_all _ fun _ => Firm.still ?_ rfl)
      simp only [Desk.commits]; split_ifs
      exacts [.refl hl, (Firm.refl hl).of_eq rfl rfl rfl rfl]
    · exact same
  · rw [move_release]
    rcases W.book.next j n D c with _ | o
    · exact same
    · have s := st (x := .release j n D c) trivial
      simp only [Option.elim_some]
      generalize ({ W with book := Wire.still C Q W.book (.release j n D c) } : Desk R) = V at s ⊢
      generalize ((W.mine j).send C j o.chals W.matrix 0 (.release o.view) : With R X Y _) = S
      refine leaves_after _ fun ok => ?_
      by_cases h : ok
      · rw [if_pos h]; exact leaves_map (leaves_all S fun _ => s)
      · rw [if_neg h]; exact same
  · simp only [Desk.move]
    rcases W.shown j n i with _ | v
    · exact same
    · refine leaves_after _ fun u => ?_
      show Still W (ite _ _ _ : Prop × Desk R).2
      split_ifs
      exacts [(Firm.leave hl ..).still rfl, same]
  · cases x with
    | plus κ l i => exact bk (x := .plus κ l i) trivial
    | list j l =>
      refine leaves_bind (bk (x := .list j l) trivial) fun r hr => ?_
      dsimp only; split_ifs
      exacts [leaves_map (leaves_all _ fun _ => hr), hr]
    | number j n toss =>
      refine leaves_bind (bk (x := .number j n toss) trivial) fun r hr => ?_
      rcases r with ⟨_ | o, W'⟩
      exacts [hr, leaves_map (leaves_all _ fun _ => hr)]
    | take j a w =>
      show Still W (ite _ _ _)
      split_ifs
      exacts [st (x := .take j a w) trivial, same]
    | close j n => exact st (x := .close j n) trivial
    | spend j y => exact st (x := .spend j y) trivial
    | restart j => exact st (x := .restart j) trivial
    | _ => exact same

/-- Before the key each move but a call of Hash is refused. -/
theorem move_blank (x : Move R) (hx : ∀ z, x ≠ .hash z) : ∃ a : x.Reply, ∀ (X : Type) (Y : X → Type) (hashed : Bytes → With R X Y Out) ν (W : Desk R),
    W.book.key = none → (∀ j y, W.book.mark j y = none) → (∀ j n, W.book.lists j n = none) → W.move C Q hashed ν x = pure (a, W) := by
  have bk {X : Type} {Y : X → Type} (hashed : Bytes → With R X Y Out) (W : Desk R) (hk : W.book.key = none) {x : Call p} (hx : Late x) :
      W.booked C Q hashed x = pure (x.refuse, W) := by rw [Desk.booked, step_none C Q hk (late_ne hx)]; rfl
  rcases x with z | ⟨j, a⟩ | ⟨j, n, D, c, π⟩ | ⟨j, n, i, y⟩ | x
  · exact (hx z rfl).elim
  · exact ⟨none, fun _ _ _ _ W _ hm _ => by simp only [Desk.move]; rw [if_neg (by simp [Desk.Waits, hm])]⟩
  · exact ⟨none, fun _ _ _ _ W _ _ hl => by simp only [Desk.move, Book.next, hl]; rfl⟩
  · exact ⟨False, fun _ _ _ _ W _ _ hl => by simp only [Desk.move, Desk.shown, hl]; rfl⟩
  · cases x with
    | plus κ l i => exact ⟨0, fun _ _ h _ W hk _ _ => bk h W hk (x := .plus κ l i) trivial⟩
    | list j l => exact ⟨none, fun _ _ h _ W hk _ _ => by simp only [Desk.move, bk h W hk (x := .list j l) trivial]; rfl⟩
    | number j n t => exact ⟨none, fun _ _ h _ W hk _ _ => by simp only [Desk.move, bk h W hk (x := .number j n t) trivial]; rfl⟩
    | take j a w => exact ⟨none, fun _ _ _ _ W hk _ _ => by simp only [Desk.move, still_none C Q hk (late_ne (x := .take j a w) trivial), ite_self]⟩
    | close j n => exact ⟨none, fun _ _ _ _ W hk _ _ => by simp only [Desk.move, still_none C Q hk (late_ne (x := .close j n) trivial)]⟩
    | spend j y => exact ⟨none, fun _ _ _ _ W hk _ _ => by simp only [Desk.move, still_none C Q hk (late_ne (x := .spend j y) trivial)]⟩
    | restart j => exact ⟨none, fun _ _ _ _ W hk _ _ => by simp only [Desk.move, still_none C Q hk (late_ne (x := .restart j) trivial)]⟩
    | _ => exact ⟨none, fun _ _ _ _ _ _ _ _ => rfl⟩
/-- With a key, H₊ is a look at the table. -/
theorem move_plus (W : Desk R) (hk : W.book.key ≠ none) (κ l i) :
    W.move C Q hashed ν (.late (.plus κ l i)) = (fun r => (r.1, { W with shifts := r.2 })) <$> sample (MoulinTables.lookUp W.shifts (κ, l, i)) := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [Desk.move, Desk.booked, step_some C Q e, Book.act, serve_map, vault, serve_call, Functor.map_map]
/-- The book after a party has held new items. -/
theorem fold_hold (B : Book p) (hk : B.key ≠ none) {j : p.Party} (hj : j ∉ C) (L : List Item) (hm : ∀ y ∈ L, y ∈ B.made ∧ B.mark j y = none) :
    L.foldl (fun B y => Wire.still C Q B (.hold j y)) B = { B with mark := update B.mark j fun y => if y ∈ L then some (fresh y) else B.mark j y } :=
  fold_hold' C Q L B hk hj fun y hy => ⟨(hm y hy).1, .inl (hm y hy).2⟩

end LargeTables.Run.Sim
