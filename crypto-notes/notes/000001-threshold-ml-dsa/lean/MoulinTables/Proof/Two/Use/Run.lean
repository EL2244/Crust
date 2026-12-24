import MoulinTables.Proof.Two.Use.Sound
import MoulinCores.Proof.Fit

/-! # Frazil in two rounds: one use -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {α β : Type} {C C' : Finset p.Party} {Q : ℕ} {B : Book p} {u : Used}

/-- Each call is allowed, and `T` holds at each end. -/
def Stays (T : α → Used → Prop) : Code p α → Used → Prop
  | .ret a, u => T a u
  | .draw _ k, u => ∀ b, Stays T (k b) u
  | .ask (.inl _) k, u => ∀ r, Stays T (k r) u
  | .ask (.inr x) k, u => Allows u x ∧ ∀ r, Stays T (k r) (noted u x r)
namespace Stays
theorem obeys {T : α → Used → Prop} {c : Code p α} (h : Stays T c u) : Obeys c u := by
  induction c generalizing u with
  | ret => trivial
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem bind {S : α → Used → Prop} {T : β → Used → Prop} {c : Code p α} {k : α → Code p β} (h : Stays S c u)
    (hk : ∀ a u, S a u → Stays T (k a) u) : Stays T (c >>= k) u := by
  induction c generalizing u with
  | ret a => exact hk a u h
  | draw _ k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x; exacts [fun r => ih r (h r), ⟨h.1, fun r => ih r (h.2 r)⟩]
theorem vault {T : β → Used → Prop} {x : Ask p} {f : x.Reply → β} (h : Allows u x) (hk : ∀ r, T (f r) (noted u x r)) : Stays T (f <$> vault x) u := ⟨h, hk⟩
theorem ret {T : α → Used → Prop} {a} (h : T a u) : Stays T (pure a : Code p α) u := h
theorem hash {T : β → Used → Prop} {x} {k : Out → Code p β} (h : ∀ r, Stays T (k r) u) : Stays T (hash x >>= k) u := h
theorem plus {T : β → Used → Prop} {κ l i} {k : Plus → Code p β} (h : ∀ r, Stays T (k r) u) : Stays T (Two.vault (.plus κ l i) >>= k) u := ⟨trivial, h⟩
theorem each {S : α → Prop} (n : ℕ) {f : Fin n → Code p α} (h : ∀ i, Stays (fun a u' => S a ∧ u' = u) (f i) u) :
    Stays (fun a u' => (∀ i, S (a i)) ∧ u' = u) (each n f) u := by
  induction n with
  | zero => exact ⟨nofun, rfl⟩
  | succ n ih =>
    refine (h 0).bind fun a _ ⟨x, e⟩ => ?_
    subst e
    refine (ih fun i => h i.succ).bind fun v _ ⟨y, e⟩ => ⟨fun i => ?_, e⟩
    cases i using Fin.cases; exacts [x, y _]
theorem mapM {S : α → Prop} {f : ℕ → Code p α} (h : ∀ i, Stays (fun a u' => S a ∧ u' = u) (f i) u) (l : List ℕ) :
    Stays (fun a u' => (∀ x ∈ a, S x) ∧ u' = u) (l.mapM f) u := by
  induction l with
  | nil => exact ⟨nofun, rfl⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    refine (h i).bind fun a _ ⟨x, e⟩ => ?_
    subst e
    exact ih.bind fun v _ ⟨y, e⟩ => ⟨List.forall_mem_cons.2 ⟨x, y⟩, e⟩
end Stays

theorem fit_first {c : Fin 16 → Chal} (h : ∀ j, ∃ o, c j = sampleInBall o) {x} (e : firstAdmitted c = some x) : Fit x := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e)
  obtain ⟨o, z⟩ := h j
  exact ⟨by simpa using List.find?_some e, z ▸ sampleInBall_abs o, z ▸ sampleInBall_sum o⟩
theorem stays_chal (mu w) : Stays (fun c u' => (∃ o, c = sampleInBall o) ∧ u' = u) (Prod.snd <$> challengeOf (hash (p := p)) mu w) u := by
  simp only [challengeOf, map_bind, map_pure]
  exact .hash fun _ => .hash fun o => .ret ⟨⟨o, rfl⟩, rfl⟩
attribute [local irreducible] Stays in
theorem stays_pick (k : Public) (l : Listing p) (toss i) : Stays (fun c u' => (∀ x ∈ c, Fit x) ∧ u' = u) (pick k l toss i) u := by
  unfold pick; split
  · exact .ret ⟨nofun, rfl⟩
  · simp only [digest, bind_assoc, pure_bind, map_eq_pure_bind (f := firstAdmitted)]
    exact .plus fun y => .hash fun _ => .hash fun _ => (Stays.each (S := fun c => ∃ o, c = sampleInBall o) 16 fun _ => stays_chal _ _).bind
      fun c _ ⟨x, e⟩ => .ret ⟨fun _ z => fit_first x (Option.mem_def.1 z), e⟩

/-- The book and the record of calls. -/
structure Inv (C C' : Finset p.Party) (B : Book p) (u : Used) : Prop where
  sound : B.Sound C C'
  made : u.made = B.made
  held : ∀ j y, B.mark j y ≠ none → y ∈ B.made
  committed : u.committed = B.committed
  tossed : ∀ n ∈ u.tossed, B.records n ≠ none
  lists : ∀ n, u.lists n = (B.records n).map (·.list.positions)
  tested : ∀ a, a ∈ u.tested ↔ B.Asked a
  passed : ∀ n a, (n, a) ∈ u.passed ↔ ∃ r i, B.records n = some r ∧ r.passed ∧ r.asked = i + 1 ∧ At r.list a i
  began : ∀ n r, B.records n = some r → r.passed → r.asked ≠ 0
  latest : ∀ n r a i, B.records n = some r → At r.list a i → ¬ r.Dead i → u.latest a = n

theorem Book.Asked.note {a n r r'} (h : B.Asked a) (hr : B.records n = some r) {B' : Book p} (e : B'.records = (B.note n r').records)
    (h1 : r'.list = r.list) (h2 : r.asked ≤ r'.asked) : B'.Asked a := by
  obtain ⟨m, t, i, x, y, z⟩ := h
  by_cases w : m = n
  · subst w; obtain rfl := Option.some.inj (hr.symm.trans x)
    exact ⟨m, r', i, by simp [e, Book.note_records], y.trans_le h2, h1 ▸ z⟩
  · exact ⟨m, t, i, by simp [e, Book.note_records, w, x], y, z⟩
/-- A change that keeps what the records say of lists, asks and passes. -/
theorem Inv.keep (h : Inv C C' B u) {B' : Book p} {u' : Used} (s : B'.Sound C C') (hd : u'.made = B'.made)
    (hm : ∀ j y, B'.mark j y ≠ none → y ∈ B'.made) (hk : u'.committed = B'.committed)
    (hr : ∀ n, (B'.records n).map (fun r => (r.list, r.asked, r.passed)) = (B.records n).map fun r => (r.list, r.asked, r.passed))
    (e : u'.tossed = u.tossed ∧ u'.lists = u.lists ∧ u'.tested = u.tested ∧ u'.passed = u.passed ∧ u'.latest = u.latest) : Inv C C' B' u' := by
  have down {n r} (x : B'.records n = some r) : ∃ t, B.records n = some t ∧ t.list = r.list ∧ t.asked = r.asked ∧ t.passed = r.passed := by
    have := (hr n).symm; rw [x, Option.map_some, Option.map_eq_some_iff] at this
    obtain ⟨t, a, b⟩ := this; exact ⟨t, a, by simpa only [Prod.mk.injEq] using b⟩
  have up {n r} (x : B.records n = some r) : ∃ t, B'.records n = some t ∧ t.list = r.list ∧ t.asked = r.asked ∧ t.passed = r.passed := by
    have := hr n; rw [x, Option.map_some, Option.map_eq_some_iff] at this
    obtain ⟨t, a, b⟩ := this; exact ⟨t, a, by simpa only [Prod.mk.injEq] using b⟩
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  refine ⟨s, hd, hm, hk, fun n z w => ?_, fun n => ?_, fun a => ?_, fun n a => ?_, fun n r x y => ?_, fun n r a i x y z => ?_⟩
  · obtain ⟨r, x⟩ := Option.ne_none_iff_exists'.1 (h.tossed n (e₁ ▸ z))
    obtain ⟨t, y, -⟩ := up x; rw [w] at y; cases y
  · rw [e₂, h.lists]
    simpa only [Option.map_map, Function.comp_def] using (congrArg (Option.map fun y => y.1.positions) (hr n)).symm
  · rw [e₃, h.tested]
    exact ⟨fun ⟨n, r, i, x, y, z⟩ => let ⟨t, a, b, c, _⟩ := up x; ⟨n, t, i, a, c ▸ y, b ▸ z⟩,
      fun ⟨n, r, i, x, y, z⟩ => let ⟨t, a, b, c, _⟩ := down x; ⟨n, t, i, a, c ▸ y, b ▸ z⟩⟩
  · rw [e₄, h.passed]
    exact ⟨fun ⟨r, i, x, y, z, w⟩ => let ⟨t, a, b, c, d⟩ := up x; ⟨t, i, a, d ▸ y, c ▸ z, b ▸ w⟩,
      fun ⟨r, i, x, y, z, w⟩ => let ⟨t, a, b, c, d⟩ := down x; ⟨t, i, a, d ▸ y, c ▸ z, b ▸ w⟩⟩
  · obtain ⟨t, a, -, c, d⟩ := down x; exact c ▸ h.began n t a (d ▸ y)
  · obtain ⟨t, b, c, d, f⟩ := down x
    exact e₅ ▸ h.latest n t a i b (c ▸ y) fun w => z ⟨f ▸ w.1, d ▸ w.2⟩
theorem Inv.marks (h : Inv C C' B u) {B' : Book p} (s : B'.Sound C C') (hd : B'.made = B.made)
    (hm : ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none ∨ y ∈ B.made) (hk : B'.committed = B.committed) (hr : B'.records = B.records) : Inv C C' B' u :=
  h.keep s (hd ▸ h.made) (fun j y e => hd ▸ (hm j y e).elim (h.held j y) id) (hk ▸ h.committed) (fun _ => by rw [hr]) ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Inv.leave (h : Inv C C' B u) {j n keep} (s : (B.leave j n keep).Sound C C') : Inv C C' (B.leave j n keep) u :=
  h.marks s rfl (fun l y e => .inl fun z => by
    rw [Book.leave_mark, if_neg (fun w => by simp [← w.1, z] at w)] at e; exact e z) rfl rfl
theorem Inv.set (h : Inv C C' B u) {B' : Book p} {j y m} (s : B'.Sound C C') (hm : B'.mark = (B.setMarks j (update (B.mark j) y (some m))).mark)
    (hy : y ∈ B.made) (hd : B'.made = B.made) (hk : B'.committed = B.committed) (hr : B'.records = B.records) : Inv C C' B' u :=
  h.marks s hd (fun l z e => by
    rw [hm, Book.setMarks_mark] at e; split_ifs at e with w; swap; · exact .inl e
    rw [update_apply] at e; split_ifs at e with v
    exacts [.inr (v ▸ hy), .inl (w ▸ e)]) hk hr
theorem Inv.listing (h : Inv C C' B u) {j l} (f : Formed l) (hc : B.mark j (.coin l.coin) = some .free)
    (ha : ∀ x ∈ l.positions, B.mark j (.attempt x.attempt) = some .free) : Inv C C' (B.listing j l) u :=
  h.marks (h.sound.join f hc ha) rfl (fun k y e => .inl <| by
    change (B.setMarks j _).mark k y ≠ none at e
    rw [Book.setMarks_mark] at e; split_ifs at e with z; swap; · exact e
    subst z; dsimp only at e; split_ifs at e with v w
    · simp [v, hc]
    · obtain ⟨a, w, rfl⟩ := w; obtain ⟨x, w', rfl⟩ := List.mem_map.1 w; simp [ha x w']
    · exact e) rfl rfl

/-- A list completes. -/
theorem Inv.complete (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) (h : Inv C C' B u) {l} (f : Formed l) (no : B.records l.coin = none)
    (all : ∀ j ∈ l.signers \ C, B.Joined j l) (hc : .coin l.coin ∈ B.made) (ha : ∀ x ∈ l.positions, x.attempt ∈ B.committed) :
    Allows u (.complete l) ∧ ∀ κ sg, Inv C C' { B.note l.coin { list := l, toss := κ } with signed := sg } (noted u (.complete l) κ) := by
  have dead := h.sound.dead_before ok hs hC f no all
  refine ⟨⟨h.made ▸ hc, fun z => h.tossed _ z no, f.apart, fun x z => ⟨h.committed ▸ ha x z, fun t => ?_, fun n l' hl i y hy e => ?_⟩⟩, fun κ sg => ?_⟩
  · obtain ⟨n, r, i, a, b, c⟩ := (h.tested _).1 t
    obtain ⟨i', d⟩ := Book.at_mem.2 ⟨x, z, rfl⟩
    have := (dead i' _ n r i d a c).2; omega
  · rw [Option.mem_def, h.lists, Option.map_eq_some_iff] at hl
    obtain ⟨r, hr, rfl⟩ := hl
    obtain ⟨i', d⟩ := Book.at_mem.2 ⟨x, z, rfl⟩
    obtain ⟨a, b⟩ := dead i' _ n r i d hr ⟨y, hy, e⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (h.began n r hr a)
    have lt : k < r.list.positions.length := by have := (List.getElem?_eq_some_iff.1 hy).1; omega
    have g : r.list.positions[k]? = some r.list.positions[k] := List.getElem?_eq_getElem lt
    exact ⟨_, List.mem_of_getElem? ((List.getElem?_take_of_lt (by omega : k < i)).trans g), (h.passed _ _).2 ⟨r, k, hr, a, hk, _, g, rfl⟩⟩
  · have R (n) : Book.records { B.note l.coin { list := l, toss := κ } with signed := sg } n =
        if n = l.coin then some { list := l, toss := κ } else B.records n := Book.note_records ..
    have old {n r} (a : B.records n = some r) : n ≠ l.coin := fun w => by simp [w, no] at a
    refine ⟨(h.sound.complete ok hs hC f no all κ).same _ rfl rfl rfl rfl rfl le_rfl, h.made, h.held, h.committed, fun n z => ?_, fun n => ?_,
      fun a => ?_, fun n a => ?_, fun n r x y => ?_, fun n r a i x y z => ?_⟩
    · rw [R]; split_ifs with w
      exacts [by simp, h.tossed n (z.resolve_left w)]
    · show update u.lists l.coin _ n = _
      rw [R, update_apply]; split_ifs
      exacts [rfl, h.lists n]
    · refine (h.tested a).trans ⟨fun ⟨n, r, i, x, y⟩ => ⟨n, r, i, (R n).trans ((if_neg (old x)).trans x), y⟩, fun ⟨n, r, i, x, y, z⟩ => ?_⟩
      rw [R] at x; split_ifs at x
      · obtain rfl := Option.some.inj x; exact absurd y (Nat.not_lt_zero _)
      · exact ⟨n, r, i, x, y, z⟩
    · refine (h.passed n a).trans ⟨fun ⟨r, i, x, y⟩ => ⟨r, i, (R n).trans ((if_neg (old x)).trans x), y⟩, fun ⟨r, i, x, y, z⟩ => ?_⟩
      rw [R] at x; split_ifs at x
      · obtain rfl := Option.some.inj x; exact y.elim
      · exact ⟨r, i, x, y, z⟩
    · rw [R] at x; split_ifs at x
      · obtain rfl := Option.some.inj x; exact y.elim
      · exact h.began n r x y
    · show ite _ _ _ = _
      rw [R] at x; split_ifs at x with w
      · obtain rfl := Option.some.inj x; rw [if_pos (Book.at_mem.1 ⟨i, y⟩), w]
      · rw [if_neg fun v => let ⟨i', d⟩ := Book.at_mem.2 v; z (dead i' a n r i d x y)]
        exact h.latest n r a i x y z

/-- The next position is asked for. -/
theorem Inv.answer (h : Inv C C' B u) {n r x c} (hr : B.records n = some r) (e : ¬ r.passed) (hx : r.list.positions[r.asked]? = some x)
    (hc : Fit c) : Allows u (.answer (p := p) x.attempt c) ∧ ∀ z : Fm p.seeds × Option (Vec 5 Fq),
      Inv C C' { B.note n { r with asked := r.asked + 1, passed := z.2.isSome } with
        passed := if z.2.isSome then insert x.attempt B.passed else B.passed } (noted u (.answer (p := p) x.attempt c) z) := by
  have s := h.sound
  have at' : At r.list x.attempt r.asked := ⟨x, hx, rfl⟩
  have la : u.latest x.attempt = n := h.latest n r _ _ hr at' fun d => e d.1
  have none' (a) : (n, a) ∉ u.passed := fun w => by
    obtain ⟨t, i, a, b, -⟩ := (h.passed _ _).1 w; exact e (Option.some.inj (a.symm.trans hr) ▸ b)
  refine ⟨⟨fun t => s.unasked hr e at' ((h.tested _).1 t), hc, r.list.positions, by rw [la, Option.mem_def, h.lists, hr]; rfl, r.asked, x, hx, rfl,
    fun y hy => ⟨?_, la ▸ none' _⟩⟩, fun z => ?_⟩
  · obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    have lt : k < r.asked := by have := (List.getElem?_eq_some_iff.1 hk).1; simp only [List.length_take] at this; omega
    exact (h.tested _).2 ⟨n, r, k, hr, lt, y, (List.getElem?_take_of_lt lt).symm.trans hk, rfl⟩
  have R (m) : Book.records { B.note n { r with asked := r.asked + 1, passed := z.2.isSome } with
      passed := if z.2.isSome then insert x.attempt B.passed else B.passed } m =
      if m = n then some { r with asked := r.asked + 1, passed := z.2.isSome } else B.records m := Book.note_records ..
  have one {a i} (y : At r.list a i) (w : i = r.asked) : a = x.attempt := by
    obtain ⟨v, y, rfl⟩ := y; rw [w, hx] at y; rw [Option.some.inj y]
  refine ⟨s.note hr _ rfl rfl rfl rfl rfl rfl (s.records n r hr).2.2.2 (absurd · e) (fun a w => ?_) fun a w => ?_, h.made, h.held, h.committed,
    fun m w => ?_, fun m => ?_, fun a => ?_, fun m a => ?_, fun m t y w => ?_, fun m t a i y v w => ?_⟩
  · show a ∈ ite _ _ _; split_ifs; exacts [.inr w, w]
  · change a ∈ ite _ _ _ at w; split_ifs at w with y
    exacts [w.elim (fun w => .inr ⟨y, _, rfl, w ▸ at'⟩) .inl, .inl w]
  · rw [R]; split_ifs; exacts [by simp, h.tossed m w]
  · rw [R]; split_ifs with w
    exacts [(h.lists m).trans (by rw [w, hr]; rfl), h.lists m]
  · refine ⟨fun w => ?_, fun ⟨m, t, i, y, v, w⟩ => ?_⟩
    · rcases w with rfl | w
      · exact ⟨n, _, r.asked, (R n).trans (if_pos rfl), Nat.lt_succ_self _, at'⟩
      · obtain ⟨m, t, i, y, v, w⟩ := (h.tested a).1 w
        by_cases g : m = n
        · subst g; obtain rfl := Option.some.inj (hr.symm.trans y)
          exact ⟨m, _, i, (R m).trans (if_pos rfl), Nat.lt_succ_of_lt v, w⟩
        · exact ⟨m, t, i, (R m).trans ((if_neg g).trans y), v, w⟩
    · rw [R] at y; split_ifs at y with g
      · obtain rfl := Option.some.inj y
        rcases Nat.lt_succ_iff_lt_or_eq.1 v with v | v
        exacts [.inr ((h.tested a).2 ⟨n, r, i, hr, v, w⟩), .inl (one w v)]
      · exact .inr ((h.tested a).2 ⟨m, t, i, y, v, w⟩)
  · show (m, a) ∈ ite _ _ _ ↔ _
    rw [R, la]
    by_cases g : m = n
    · subst g; rw [if_pos rfl]
      refine ⟨fun w => ?_, fun ⟨t, i, y, v, w, k⟩ => ?_⟩
      · split_ifs at w with b
        · exact (none' a w).elim
        · obtain rfl := (Prod.mk.inj (w.resolve_right (none' a))).2
          exact ⟨_, r.asked, rfl, Option.isSome_iff_ne_none.2 b, rfl, at'⟩
      · obtain rfl := Option.some.inj y
        rw [if_neg (Option.isSome_iff_ne_none.1 v), one k (Nat.succ.inj w).symm]
        exact .inl rfl
    · rw [if_neg g, ← h.passed]
      split_ifs
      exacts [.rfl, ⟨fun w => w.resolve_left fun v => g (Prod.mk.inj v).1, .inr⟩]
  · rw [R] at y; split_ifs at y
    · obtain rfl := Option.some.inj y; exact Nat.succ_ne_zero _
    · exact h.began m t y w
  · rw [R] at y; split_ifs at y with g
    · obtain rfl := Option.some.inj y; exact g ▸ h.latest n r a i hr v fun d => e d.1
    · exact h.latest m t a i y v w

theorem Inv.act (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) (h : Inv C C' B u) (k : Public) (x : Call p) :
    Stays (fun o u => Inv C C' o.2 u) (B.act C C' Q k x) u := by
  have s := h.sound
  have make (y : Item) : Inv C C' { B with made := insert y B.made } { u with made := insert y u.made } :=
    h.keep (s.same _ rfl rfl rfl rfl rfl le_rfl) (congrArg (insert y) h.made) (fun j z e => .inr (h.held j z e)) h.committed (fun _ => rfl)
      ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases x <;> simp only [Book.act]
  case key => exact h
  case attempt a known => split_ifs with e; exacts [h, .vault (show _ ∉ u.made from h.made ▸ e) fun _ => make _]
  case coin n => split_ifs with e; exacts [h, .vault (show _ ∉ u.made from h.made ▸ e) fun _ => make _]
  case commit a split =>
    split_ifs with e
    · exact .vault ⟨h.made ▸ e.1, h.committed ▸ e.2.1⟩ fun _ => h.keep (s.same _ rfl rfl rfl rfl rfl (Set.subset_insert _ _)) h.made h.held
        (congrArg (insert a) h.committed) (fun _ => rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact h
  case plus => exact .vault trivial fun _ => h
  case hold j y =>
    show Inv _ _ _ _; split_ifs with e
    · refine h.set (s.mark _ rfl rfl rfl rfl rfl rfl (mem_sdiff.1 e.1).2 (by simp [e.2.2]) (by simp [e.2.2]) ?_ ?_) rfl e.2.1 rfl rfl rfl
      · cases y <;> simp
      · rintro a rfl; simp
    · exact h
  case take j a w =>
    show Inv _ _ _ _; split_ifs with e
    · exact h.set (s.mark (j := j) (y := .attempt a) (m := .free) _ rfl rfl rfl rfl rfl rfl (s.honest j _ (e.1 ▸ Option.some_ne_none _))
        (by simp [e.1]) (by simp [e.1]) (by simp) fun _ z _ => Item.attempt.inj z ▸ e.2) rfl (h.held j _ (e.1 ▸ Option.some_ne_none _)) rfl rfl rfl
    · exact h
  case list j l =>
    generalize hB : Book.send _ j l.coin _ = B'
    obtain rfl : B' = B.listing j l := by rw [← hB]; unfold Book.listing; congr!
    split_ifs with e all
    · obtain ⟨e₁, e₂, e₃, -, e₅, e₆, e₇, e₈⟩ := e
      have f : Formed l := ⟨e₁, e₂, by simpa using e₅, e₆, fun x z => (e₈ x z).1⟩
      obtain ⟨a, b⟩ := (h.listing f e₇ fun x z => (e₈ x z).2.1).complete ok hs hC f (s.no_record ok hs hC f e₃ e₇ all) all
        (h.held j _ (e₇ ▸ Option.some_ne_none _)) fun x z => s.free j _ (e₈ x z).2.1
      exact .vault a fun κ => b κ _
    · obtain ⟨e₁, e₂, e₃, -, e₅, e₆, e₇, e₈⟩ := e
      exact h.listing ⟨e₁, e₂, by simpa using e₅, e₆, fun x z => (e₈ x z).1⟩ e₇ fun x z => (e₈ x z).2.1
    · exact h
  case step j n toss more =>
    cases ho : B.lists j n with | none => exact h | some o => ?_
    simp only [Option.elim_some]
    generalize (if o.view.steps = [] then toss else o.view.toss) = τ
    split_ifs with e; swap; · exact h
    · refine (Stays.mapM (stays_pick k _ _) _).bind fun picks _ ⟨fit, z⟩ => ?_
      subst z; split_ifs; · exact h.leave (s.close j n)
      show Inv _ _ _ _
      generalize hB : B.send j n _ = B'
      have h' := hB ▸ h.marks (B' := B.send j n ⟨⟨_, τ, _⟩, _⟩) (s.step ho (by rfl) (by simp)) rfl (fun _ _ => .inl) rfl rfl
      cases hr : B'.records n with | none => exact h' | some r => ?_
      simp only [Option.elim_some]; split_ifs; swap; · exact h'
      refine h'.keep (h'.sound.note hr _ rfl rfl rfl rfl rfl rfl (fun c x => ?_) (fun x => ⟨x, rfl⟩) le_rfl fun _ => .inl) h'.made h'.held
        h'.committed (fun m => ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rcases List.mem_append.1 x with x | x
        exacts [(h'.sound.records n r hr).2.2.2 c x, let ⟨y, a, b⟩ := List.mem_filterMap.1 x; fit y a c b]
      · rw [Book.note_records]; split_ifs with w
        exacts [by rw [w, hr]; rfl, rfl]
  case ask n =>
    cases hr : B.records n with | none => exact h | some r => ?_
    simp only [Option.elim]; split; swap; · exact h
    next x c hx hc =>
    split_ifs with e; · exact h
    obtain ⟨a, b⟩ := h.answer hr e hx ((s.records n r hr).2.2.2 c (List.mem_of_getElem? hc))
    exact .vault a b
  case reclaim j n i =>
    show Inv _ _ _ _; split; swap; · exact h
    next o ho => split_ifs with e; exacts [h.leave (s.reclaim ho e.2), h]
  case close j n => exact h.leave (s.close j n)
  case spend j y =>
    show Inv _ _ _ _; split
    · exact h.leave (s.close j _)
    · next m no e => exact h.set (s.mark _ rfl rfl rfl rfl rfl rfl (s.honest j y (e ▸ Option.some_ne_none _)) (fun _ => rfl)
        (fun n z => no n (Option.some.inj (e.symm.trans z))) (by simp) (by simp)) rfl (h.held j y (e ▸ Option.some_ne_none _)) rfl rfl rfl
    · exact h
  case restart j =>
    refine h.marks (s.restart j) rfl (fun l y e => .inl ?_) rfl rfl
    change (B.setMarks j _).mark l y ≠ none at e
    rw [Book.setMarks_mark] at e; split_ifs at e with w
    exacts [w ▸ by simpa using e, e]

theorem Inv.step (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) (h : Inv C C' B u) (x : Call p) :
    Stays (fun o u => Inv C C' o.2 u) (Book.step C C' Q x B) u := by
  unfold Book.step; split
  · exact h.act ok hs hC _ x
  · split
    · split_ifs; exacts [h, .vault trivial fun _ => h.marks (h.sound.same _ rfl rfl rfl rfl rfl le_rfl) rfl (fun _ _ => .inl) rfl rfl]
    · exact h

theorem oneUse : OneUse := fun p C C' Q α A ok hs hC => by
  have key (B : Book p) (u : Used) (h : Inv C C' B u) : Stays (fun _ _ => True)
      (A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C C' Q x B) B) u := by
    induction A generalizing B u with
    | ret => trivial
    | draw _ k ih => exact fun b => ih b B u h
    | ask x k ih =>
      cases x with
      | inl x => exact fun r => ih r B u h
      | inr x => exact (h.step ok hs hC x).bind fun o u h => ih o.1 o.2 u h
  exact (key {} {} ⟨.first, rfl, by simp, rfl, nofun, fun _ => rfl, by simp [Book.Asked], by simp, nofun, nofun⟩).obeys

end MoulinTables.Two
