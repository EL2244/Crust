import MoulinTables.Proof.Two.Use.Views
import MoulinTables.Proof.Two.Use.Run
import MoulinTables.Proof.Two.Plan

/-! # Frazil in two rounds: the strong rules of use -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {α β : Type} {C C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {k : Public} {B : Book p} {s : Seen₂ p}

variable (Q H k) in
/-- Each call keeps the rules, and `T` holds at each end. -/
def Along (T : α → Seen₂ p → Prop) : Code p α → Seen₂ p → Prop
  | .ret a, s => T a s
  | .draw _ f, s => ∀ b, Along T (f b) s
  | .ask (.inl x) f, s => Along T (f (H x)) s
  | .ask (.inr x) f, s => Rules s Q x ∧ ∀ r o, Gives s H k x r o → Along T (f r) (noteBoth s x r o)
namespace Along
theorem keeps {T : α → Seen₂ p → Prop} {c : Code p α} (h : Along Q H k T c s) : Keeps Q H k c s := by
  induction c generalizing s with
  | ret => trivial
  | draw _ f ih => exact fun b => ih b (h b)
  | ask x f ih => cases x; exacts [ih _ h, ⟨h.1, fun r o g => ih r (h.2 r o g)⟩]
theorem bind {S : α → Seen₂ p → Prop} {T : β → Seen₂ p → Prop} {c : Code p α} {f : α → Code p β} (h : Along Q H k S c s)
    (hk : ∀ a s, S a s → Along Q H k T (f a) s) : Along Q H k T (c >>= f) s := by
  induction c generalizing s with
  | ret a => exact hk a s h
  | draw _ f ih => exact fun b => ih b (h b)
  | ask x f ih => cases x; exacts [ih _ h, ⟨h.1, fun r o g => ih r (h.2 r o g)⟩]
theorem vault {T : β → Seen₂ p → Prop} {x : Ask p} {f : x.Reply → β} (h : Rules s Q x)
    (hk : ∀ r o, Gives s H k x r o → T (f r) (noteBoth s x r o)) : Along Q H k T (f <$> vault x) s := ⟨h, hk⟩
theorem ret {T : α → Seen₂ p → Prop} {a} (h : T a s) : Along Q H k T (pure a) s := h
theorem hash {T : β → Seen₂ p → Prop} {x} {f : Out → Code p β} (h : Along Q H k T (f (H x)) s) : Along Q H k T (hash x >>= f) s := h
theorem plus {T : β → Seen₂ p → Prop} {κ l i} {f : Plus → Code p β}
    (h : ∀ y, (∀ y' ∈ s.shifts (κ, l, i), y = y') → Along Q H k T (f y) (s.note (.plus κ l i) y)) :
    Along Q H k T (Two.vault (.plus κ l i) >>= f) s := ⟨trivial, fun y _ => h y⟩
theorem each (n : ℕ) {f : Fin n → Code p α} {g : Fin n → α} (h : ∀ i, Along Q H k (fun a s' => a = g i ∧ s' = s) (f i) s) :
    Along Q H k (fun a s' => a = g ∧ s' = s) (each n f) s := by
  induction n with
  | zero => exact ⟨funext nofun, rfl⟩
  | succ n ih =>
    refine (h 0).bind fun a _ ⟨x, e⟩ => ?_
    subst e
    exact (ih fun i => h i.succ).bind fun v _ ⟨y, e⟩ => ⟨by rw [x, y]; exact Fin.cons_self_tail g, e⟩
end Along

/-- Only the table of shifts and the count of calls change, and the table keeps its entries. -/
def Grows (s s' : Seen₂ p) : Prop :=
  s' = { s with shifts := s'.shifts, calls := s'.calls } ∧ ∀ z y, s.shifts z = some y → s'.shifts z = some y
theorem Grows.trans {s' s'' : Seen₂ p} (h : Grows s s') (h' : Grows s' s'') : Grows s s'' :=
  ⟨by rw [h'.1, h.1], fun z y e => h'.2 z y (h.2 z y e)⟩
theorem grows_plus {κ l i y} (h : ∀ y' ∈ s.shifts (κ, l, i), y = y') : Grows s (s.note (.plus κ l i) y) := ⟨rfl, fun z y' e => by
  show update _ _ _ z = _
  rw [update_apply]; split_ifs with u
  exacts [by rw [h y' (u ▸ e)], e]⟩
/-- The pick is fit, and it is that of `H` on a shift that the table holds. -/
def Picked (H : Bytes → Out) (k : Public) (s : Seen₂ p) (l : Listing p) (toss : Toss) (i : ℕ) (c : Option Chal) : Prop :=
  (∀ x ∈ c, Fit x) ∧ ∀ x y, l.positions[i]? = some x → s.shifts (toss, l, i) = some y → c = pickAt (p := p.toProfile) H k l.msg x.commit y
theorem along_chal (mu w) : Along Q H k (fun c s' => c = sampleInBall (H (take 48 (H (mu ++ w1Encode w)))) ∧ s' = s)
    (Prod.snd <$> challengeOf (hash (p := p)) mu w) s := by
  simp only [challengeOf, map_bind, map_pure]
  exact .hash (.hash (.ret ⟨rfl, rfl⟩))
attribute [local irreducible] Along in
theorem along_pick (l : Listing p) (toss i) : Along Q H k (fun c s' => Picked H k s l toss i c ∧ Grows s s') (pick k l toss i) s := by
  unfold pick; split
  · next e => exact .ret ⟨⟨nofun, fun x y z => by simp [e] at z⟩, rfl, fun _ _ => id⟩
  · next x e =>
    simp only [digest, bind_assoc, pure_bind, map_eq_pure_bind (f := firstAdmitted)]
    refine .plus fun y g => .hash (.hash ((Along.each 16 fun _ => along_chal _ _).bind fun c _ ⟨u, v⟩ => .ret
      ⟨⟨fun _ z => fit_first (fun j => ⟨_, congrFun u j⟩) (Option.mem_def.1 z), fun x' y' a b => ?_⟩, v ▸ grows_plus g⟩))
    rw [u, ← g y' b, ← Option.some.inj (e.symm.trans a), pickAt]
theorem along_picks (l : Listing p) (toss) (n : ℕ) : ∀ (i : ℕ) (s : Seen₂ p), Along Q H k (fun (v : List (Option Chal)) s' => v.length = n ∧
    (∀ (t : ℕ) x, v[t]? = some x → Picked H k s l toss (i + t) x) ∧ Grows s s') ((List.range' i n).mapM (pick k l toss)) s := by
  induction n with
  | zero => exact fun _ _ => ⟨rfl, by simp, rfl, fun _ _ => id⟩
  | succ n ih =>
    intro i s
    rw [List.range'_succ, List.mapM_cons]
    refine (along_pick l toss i).bind fun c s' ⟨a, b⟩ => (ih (i + 1) s').bind fun v _ ⟨x, y, z⟩ => ⟨by simp [x], fun t w e => ?_, b.trans z⟩
    cases t with
    | zero => exact Option.some.inj e ▸ a
    | succ t => exact ⟨(y t w e).1, fun x' y' u v => (y t w e).2 x' y' (by rwa [Nat.add_assoc, Nat.add_comm 1]) (b.2 _ _ (by rwa [Nat.add_assoc, Nat.add_comm 1])) ⟩

/-- A record of the book and the entry of its list. -/
structure Match (H : Bytes → Out) (k : Public) (s : Seen₂ p) (r : Record p) (e : Entry p.toProfile) : Prop where
  list : e.list = r.list
  asked : e.asked = r.asked
  open' : ¬ r.passed → e.passed = none
  passed : r.passed → ∃ i, r.asked = i + 1 ∧ e.passed = some i
  picks : ∀ (i : ℕ) x, r.list.positions[i]? = some x →
    ∃ y, s.shifts (r.toss, r.list, i) = some y ∧ e.picks[i]? = some (pickAt (p := p.toProfile) H k r.list.msg x.commit y)
  ready : ∀ (i : ℕ) c, r.ready[i]? = some c → e.picks[i]? = some (some c)
/-- The book and the record of calls. -/
structure Link (H : Bytes → Out) (k : Public) (B : Book p) (s : Seen₂ p) : Prop where
  key : ∀ k' ∈ B.key, k' = k
  covers : ∀ a, s.covers a ≠ none ↔ .attempt a ∈ B.made
  faces : ∀ a, s.faces a ≠ none ↔ .attempt a ∈ B.made
  coins : ∀ n, n ∈ s.coins ↔ .coin n ∈ B.made
  commits : ∀ a, s.commits a ≠ none ↔ a ∈ B.committed
  tries : s.tries = B.tries
  lists : ∀ n e, s.lists n = some e → B.records n ≠ none
  records : ∀ n r, B.records n = some r → ∃ e, s.lists n = some e ∧ Match H k s r e
  masks : ∀ a, s.masks a ≠ none → B.Asked a
  home : ∀ n r a i, B.records n = some r → At r.list a i → ¬ r.Dead i → s.home a = some (n, i)

theorem Link.grow (h : Link H k B s) {s'} (g : Grows s s') : Link H k B s' := by
  rw [g.1]
  exact { h with records := fun n r e => let ⟨t, x, y⟩ := h.records n r e
    ⟨t, x, { y with picks := fun i z w => let ⟨u, a, b⟩ := y.picks i z w; ⟨u, g.2 _ _ a, b⟩ }⟩ }
theorem Link.same (h : Link H k B s) {B' : Book p} (h1 : B'.key = B.key) (h2 : B'.made = B.made) (h3 : B'.committed = B.committed)
    (h4 : B'.tries = B.tries) (h5 : B'.records = B.records) : Link H k B' s :=
  ⟨h1 ▸ h.key, h2 ▸ h.covers, h2 ▸ h.faces, h2 ▸ h.coins, h3 ▸ h.commits, h4 ▸ h.tries, h5 ▸ h.lists, h5 ▸ h.records,
    fun a e => by simpa [Book.Asked, h5] using h.masks a e, h5 ▸ h.home⟩

theorem wide (ok : p.Ok) (hC : #C ≤ p.f) (v : Split p) (a : Name) : (v.moves C a).Wide p.row := by
  obtain ⟨w₁, w₂, w₃, w₄⟩ := ok.widths
  have key {S : Finset p.Party} {T : ℕ} {d b : ℝ} (hS : #S = T) (hd : 0 ≤ d) (hb : b ≤ (T - p.f : ℕ) * d ^ 2) :
      0 ≤ √(#(S \ C)) * d ∧ b ≤ (√(#(S \ C)) * d) ^ 2 := by
    have := le_card_sdiff C S
    refine ⟨by positivity, hb.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    gcongr; omega
  exact ⟨fun i => key ((ok.panels a).1 i) w₁ w₃, fun i => key ((ok.panels a).2 i) w₂ w₄⟩
theorem Formed.items {l : Listing p} (h : Formed l) : l.items.Nodup := by
  refine List.nodup_flatMap.2 ⟨by simp, ?_⟩
  have := List.pairwise_map.1 h.apart
  refine (List.Pairwise.and_mem.1 this).imp fun ⟨a, b, c⟩ => ?_
  simp [onFun, h.own _ a, h.own _ b, c, c.symm]
theorem Formed.idx {l : Listing p} (h : Formed l) (a : Name) (i : ℕ) : (l.positions.map (·.kit)).idxOf? a = some i ↔ At l a i := by
  rw [List.map_congr_left h.own]
  have at' {j} : At l a j ↔ (l.positions.map (·.attempt))[j]? = some a := by simp [At]
  have fwd {j} (e : (l.positions.map (·.attempt)).idxOf? a = some j) : At l a j :=
    let ⟨x, y, _⟩ := List.idxOf?_eq_some_iff.1 e; at'.2 (List.getElem?_eq_some_iff.2 ⟨x, y⟩)
  refine ⟨fwd, fun e => ?_⟩
  cases u : (l.positions.map (·.attempt)).idxOf? a with
  | none => exact absurd (List.mem_of_getElem? (at'.1 e)) (List.idxOf?_eq_none_iff.1 u)
  | some j => rw [h.unique e (fwd u)]

theorem Link.complete (h : Link H k B s) (b : B.Sound C C') (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) {l} (f : Formed l)
    (no : B.records l.coin = none) (all : ∀ j ∈ l.signers \ C, B.Joined j l) {κ o} (g : Gives s H k (.complete l) κ o) {B' : Book p}
    (h1 : B'.key = B.key) (h2 : B'.made = B.made) (h3 : B'.committed = B.committed) (h4 : B'.tries = B.tries)
    (h5 : B'.records = (B.note l.coin { list := l, toss := κ }).records) : Link H k B' (noteBoth s (.complete l) κ o) := by
  have up {n r} (e : B.records n = some r) : n ≠ l.coin ∧ B'.records n = some r :=
    have z : n ≠ l.coin := fun z => by simp [z, no] at e
    ⟨z, by rw [h5, Book.note_records, if_neg z, e]⟩
  refine ⟨h1 ▸ h.key, h2 ▸ h.covers, h2 ▸ h.faces, h2 ▸ h.coins, h3 ▸ h.commits, h4 ▸ h.tries, fun n e x => ?_, fun n r e => ?_, fun a e => ?_,
    fun n r a i e x y => ?_⟩
  · rw [h5, Book.note_records]; split_ifs with z; · simp
    exact h.lists n e ((update_of_ne z ..).symm.trans x)
  · rw [h5, Book.note_records] at e; split_ifs at e with z
    · obtain rfl := Option.some.inj e; subst z
      refine ⟨_, update_self .., rfl, rfl, fun _ => rfl, False.elim, fun i x w => ?_, by simp⟩
      have lt : i < o.length := g.1 ▸ (List.getElem?_eq_some_iff.1 w).1
      have d := List.getElem?_eq_getElem lt
      exact ⟨o[i].1, by simp [noteBoth, Seen.note, Seen.after, d], by simp [d, (g.2 i x _ w d).1]⟩
    · obtain ⟨t, x, y⟩ := h.records n r e
      refine ⟨t, (update_of_ne z ..).trans x, { y with picks := fun i u w => ?_ }⟩
      obtain ⟨v, a, c⟩ := y.picks i u w
      exact ⟨v, (if_neg fun q => z (by rw [← (b.records n r e).1]; exact congrArg _ q.2)).trans a, c⟩
  · obtain ⟨n, r, i, x, y⟩ := h.masks a e; exact ⟨n, r, i, (up x).2, y⟩
  · show ((l.positions.map (·.kit)).idxOf? a).elim (s.home a) (fun i => some (l.coin, i)) = _
    rw [h5, Book.note_records] at e; split_ifs at e with z
    · obtain rfl := Option.some.inj e; rw [(f.idx a i).2 x, z]; rfl
    · cases u : (l.positions.map (·.kit)).idxOf? a with
      | none => exact h.home n r a i e x y
      | some j => exact (y (b.dead_before ok hs hC f no all j a n r i ((f.idx a j).1 u) e x)).elim

/-- One record changes with its entry. -/
theorem Link.note (h : Link H k B s) {n r r'} (hr : B.records n = some r) {B' : Book p} {s' : Seen₂ p} (h1 : B'.key = B.key) (h2 : B'.made = B.made)
    (h3 : B'.committed = B.committed) (h4 : B'.tries = B.tries) (h5 : B'.records = (B.note n r').records) (hl : r'.list = r.list)
    (ha : r.asked ≤ r'.asked) (hd : ∀ i, r.Dead i → r'.Dead i) (e₁ : s' = { s with lists := s'.lists, masks := s'.masks, calls := s'.calls })
    (e₂ : ∀ m, m ≠ n → s'.lists m = s.lists m) (e₃ : ∃ e, s'.lists n = some e ∧ Match H k s r' e)
    (e₄ : ∀ a, s'.masks a ≠ none → s.masks a ≠ none ∨ B'.Asked a) : Link H k B' s' := by
  rw [e₁]
  refine ⟨h1 ▸ h.key, h2 ▸ h.covers, h2 ▸ h.faces, h2 ▸ h.coins, h3 ▸ h.commits, h4 ▸ h.tries, fun m e x => ?_, fun m t e => ?_,
    fun a e => (e₄ a e).elim (fun x => (h.masks a x).note hr h5 hl ha) id, fun m t a i e x y => ?_⟩
  · rw [h5, Book.note_records]; split_ifs with z; · simp
    exact h.lists m e ((e₂ m z).symm.trans x)
  · rw [h5, Book.note_records] at e; split_ifs at e with z
    · obtain rfl := Option.some.inj e; obtain ⟨u, x, y⟩ := e₃; exact ⟨u, z ▸ x, { y with }⟩
    · obtain ⟨u, x, y⟩ := h.records m t e; exact ⟨u, (e₂ m z).trans x, { y with }⟩
  · rw [h5, Book.note_records] at e; split_ifs at e with z
    · obtain rfl := Option.some.inj e; exact z ▸ h.home n r a i hr (hl ▸ x) fun d => y (hd i d)
    · exact h.home m t a i e x y

/-- All that holds along a run. -/
structure Strong (C C' : Finset p.Party) (H : Bytes → Out) (k : Public) (B : Book p) (s : Seen₂ p) : Prop where
  sound : B.Sound C C'
  views : B.Views C
  link : Link H k B s
  made : ∀ a ∈ B.committed, .attempt a ∈ B.made

theorem Strong.act (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) (h : Strong C C' H k B s) (x : Call p) :
    Along Q H k (fun o s => Strong C C' H k o.2 s) (B.act C C' Q k x) s := by
  obtain ⟨b, w, g, m⟩ := id h
  have close (j n) {s'} (g : Link H k B s') : Strong C C' H k (B.leave j n fun _ => False) s' :=
    ⟨b.close j n, w.leave .., g.same rfl rfl rfl rfl rfl, m⟩
  have more {y} : B.Views C → Book.Views C { B with made := insert y B.made } := fun w =>
    w.change _ rfl (fun _ _ _ => id) (fun j z e => .inr (w.made j z e)) fun _ => rfl
  have marked {j y u} (e : y ∈ B.made) (l z) (x : (B.setMarks j (update (B.mark j) y u)).mark l z ≠ none) : z ∈ B.made := by
    rw [Book.setMarks_mark] at x; split_ifs at x; swap; · exact w.made l z x
    rw [update_apply] at x; split_ifs at x with v; exacts [v ▸ e, w.made j z x]
  cases x <;> simp only [Book.act]
  case key => exact h
  case attempt a known =>
    split_ifs with e; · exact h
    refine .vault ⟨not_not.1 (mt (g.covers a).1 e), not_not.1 (mt (g.faces a).1 e)⟩ fun r _ _ =>
      ⟨b.same _ rfl rfl rfl rfl rfl le_rfl, more w, { g with covers := fun c => ?_, faces := fun c => ?_, coins := fun n => ?_, records := fun n t z => ?_ },
        fun c z => .inr (m c z)⟩
    · show update s.covers a _ c ≠ none ↔ _
      by_cases z : c = a <;> simp [z, g.covers]
    · show update s.faces a _ c ≠ none ↔ _
      by_cases z : c = a <;> simp [z, g.faces]
    · exact (g.coins n).trans (by simp)
    · obtain ⟨u, x, y⟩ := g.records n t z; exact ⟨u, x, { y with }⟩
  case coin n =>
    split_ifs with e; · exact h
    refine .vault (mt (g.coins n).1 e) fun r _ _ => ⟨b.same _ rfl rfl rfl rfl rfl le_rfl, more w,
      { g with covers := fun c => ?_, faces := fun c => ?_, coins := fun c => ?_, records := fun n t z => ?_ }, fun c z => .inr (m c z)⟩
    · exact (g.covers c).trans (by simp)
    · exact (g.faces c).trans (by simp)
    · show c ∈ insert n s.coins ↔ _
      simp [g.coins]
    · obtain ⟨u, x, y⟩ := g.records n t z; exact ⟨u, x, { y with }⟩
  case commit a split =>
    split_ifs with e; swap; · exact h
    have c := (card_le_card hs).trans hC
    refine .vault ⟨(g.covers a).2 e.1, not_not.1 (mt (g.commits a).1 e.2.1), g.tries ▸ e.2.2.1, ⟨c, e.2.2.2⟩, wide ok c split a⟩ fun r _ _ =>
      ⟨b.same _ rfl rfl rfl rfl rfl (Set.subset_insert _ _), w.change _ rfl (fun _ _ _ => id) w.made fun _ => rfl,
        { g with commits := fun c => ?_, tries := congrArg (· + 1) g.tries, records := fun n t z => ?_ }, fun c z => z.elim (· ▸ e.1) (m c)⟩
    · show update s.commits a _ c ≠ none ↔ c ∈ insert a B.committed
      by_cases z : c = a <;> simp [z, g.commits]
    · obtain ⟨u, x, y⟩ := g.records n t z; exact ⟨u, x, { y with }⟩
  case plus => exact .vault trivial fun y _ e => ⟨b, w, g.grow (grows_plus e), m⟩
  case hold j y =>
    show Strong _ _ _ _ _ _; split_ifs with e; swap; · exact h
    refine ⟨b.mark _ rfl rfl rfl rfl rfl rfl (mem_sdiff.1 e.1).2 (by simp [e.2.2]) (by simp [e.2.2]) ?_ ?_,
      w.change _ rfl (fun _ _ _ => id) (marked e.2.1) fun _ => rfl, g.same rfl rfl rfl rfl rfl, m⟩
    · cases y <;> simp
    · rintro a rfl; simp
  case take j a v =>
    show Strong _ _ _ _ _ _; split_ifs with e; swap; · exact h
    exact ⟨b.mark (j := j) (y := .attempt a) (m := .free) _ rfl rfl rfl rfl rfl rfl (b.honest j _ (e.1 ▸ Option.some_ne_none _))
      (by simp [e.1]) (by simp [e.1]) (by simp) fun _ z _ => Item.attempt.inj z ▸ e.2,
      w.change _ rfl (fun _ _ _ => id) (marked (m a e.2)) fun _ => rfl, g.same rfl rfl rfl rfl rfl, m⟩
  case list j l =>
    generalize hB : Book.send _ j l.coin _ = B'
    obtain rfl : B' = B.listing j l := by rw [← hB]; unfold Book.listing; congr!
    split_ifs with e all; rotate_left 2; · exact h
    all_goals
      obtain ⟨e₁, e₂, e₃, -, e₅, e₆, e₇, e₈⟩ := e
      have f : Formed l := ⟨e₁, e₂, by simpa using e₅, e₆, fun x z => (e₈ x z).1⟩
      have fr (x) (z : x ∈ l.positions) := (e₈ x z).2.1
      have b' := b.join f e₇ fr
      have g' : Link H k (B.listing j l) s := g.same rfl rfl rfl rfl rfl
    swap; · exact ⟨b', w.listed b e₃ e₇ fr rfl rfl rfl rfl (.inl ⟨all, rfl⟩), g', m⟩
    have no := b.no_record ok hs hC f e₃ e₇ all
    refine .vault ⟨(g.coins _).2 (w.made j _ (e₇ ▸ Option.some_ne_none _)), by_contra fun z => ?_, f.short, f.items, fun x z => ?_⟩ fun κ o y =>
      ⟨(b'.complete ok hs hC f no all κ).same _ rfl rfl rfl rfl rfl le_rfl, w.listed b e₃ e₇ fr rfl rfl rfl rfl (.inr ⟨all, no, κ, rfl⟩),
        g'.complete b' ok hs hC f no all y rfl rfl rfl rfl rfl, m⟩
    · obtain ⟨t, z⟩ := Option.ne_none_iff_exists'.1 z; exact g.lists _ t z no
    · obtain ⟨i, d⟩ := Book.at_mem.2 ⟨x, z, rfl⟩
      have dead := fun n r i' => b'.dead_before ok hs hC f no all i _ n r i' d
      have c := b.free j _ (fr x z)
      rw [f.own x z]
      refine ⟨(g.commits _).2 c, (g.faces _).2 (m _ c), by_contra fun u => ?_, fun n t i' y u v q => ?_⟩
      · obtain ⟨n, r, i', a₁, a₂, a₃⟩ := g.masks _ u
        have := (dead n r i' a₁ a₃).2; omega
      · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (g.lists n t u)
        obtain ⟨t', u', mt⟩ := g.records n r hr
        obtain rfl := Option.some.inj (u.symm.trans u')
        rw [mt.list] at v
        obtain ⟨d₁, d₂⟩ := dead n r i' hr ⟨y, v, q.elim id fun q => (b.records n r hr).2.1.own y (List.mem_of_getElem? v) ▸ q⟩
        obtain ⟨i₀, a₁, a₂⟩ := mt.passed d₁
        exact ⟨i₀, by omega, a₂⟩
  case step j n toss more =>
    cases ho : B.lists j n with | none => exact h | some o => ?_
    simp only [Option.elim_some]
    by_cases e : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more; swap; · rw [if_neg e]; exact h
    rw [if_pos e]
    refine (along_picks _ _ _ _ s).bind fun picks s' ⟨len, pk, gr⟩ => ?_
    have g' := g.grow gr
    by_cases np : none ∈ picks; · rw [if_pos np]; exact close j n g'
    rw [if_neg np]
    have b' : (B.send j n ⟨Book.next o toss more, o.sent + more⟩).Sound C C' := b.step ho rfl (by simp [Book.next])
    show Strong _ _ _ _ ((B.records n).elim _ _) _
    cases hr : B.records n with
    | none => exact ⟨b', w.step b ho toss more rfl rfl rfl rfl (.inl ⟨by simp [hr], rfl⟩), g'.same rfl rfl rfl rfl rfl, m⟩
    | some r =>
      rw [Option.elim_some]
      by_cases ag : (B.send j n ⟨Book.next o toss more, o.sent + more⟩).Agreed C (Book.next o toss more) ∧ (Book.next o toss more).toss = r.toss
      swap
      · erw [if_neg ag]
        exact ⟨b', w.step b ho toss more rfl rfl rfl rfl (.inl ⟨fun t z => Option.some.inj (hr.symm.trans z) ▸ ag, rfl⟩), g'.same rfl rfl rfl rfl rfl, m⟩
      erw [if_pos ag]
      obtain ⟨rl, rn⟩ := w.aligned b ho toss more hr ag.1 ag.2
      obtain ⟨c, rfl⟩ : ∃ c : List Chal, picks = c.map some :=
        ⟨picks.filterMap id, by
          rw [List.map_filterMap_some_eq_filter_map_isSome, List.map_id, List.filter_eq_self.2 fun a z => by
            cases a; exacts [(np z).elim, rfl]]⟩
      have fm : (c.map some).filterMap id = c := by simp [List.filterMap_map]
      rw [fm]
      have pk' (t : ℕ) (x) (z : (c)[t]? = some x) := pk t (some x) (by simp [z])
      obtain ⟨t, u, mt⟩ := g.records n r hr
      refine ⟨b'.note hr _ rfl rfl rfl rfl rfl rfl (fun x z => ?_) (fun x => ⟨x, rfl⟩) le_rfl fun _ => .inl,
        w.step b ho toss more rfl rfl rfl rfl (.inr ⟨r, c, hr, ag.1, ag.2, by simpa using len, rfl⟩),
        (g.note hr (s' := s) (r' := { r with ready := r.ready ++ c }) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (fun _ => id) rfl (fun _ _ => rfl)
          ⟨t, u, { mt with ready := fun i x z => ?_ }⟩ fun _ => .inl).grow gr, m⟩
      · rcases List.mem_append.1 z with z | z
        exacts [(b.records n r hr).2.2.2 x z, let ⟨i, z⟩ := List.getElem?_of_mem z; (pk' i x z).1 x rfl]
      · change (r.ready ++ c)[i]? = _ at z
        by_cases lt : i < r.ready.length
        · exact mt.ready i x (by rwa [List.getElem?_append_left lt] at z)
        · rw [List.getElem?_append_right (not_lt.1 lt)] at z
          have hi : i - r.ready.length < more := by simpa [← len] using (List.getElem?_eq_some_iff.1 z).1
          have li : i < r.list.positions.length := by rw [rl]; omega
          obtain ⟨y, a₁, a₂⟩ := mt.picks i _ (List.getElem?_eq_getElem li)
          have := (pk' _ x z).2
          rw [show o.sent + (i - r.ready.length) = i by omega, ← rl] at this
          rw [a₂, ← this _ y (List.getElem?_eq_getElem li) ((congrArg (fun τ => s.shifts (τ, r.list, i)) ag.2).trans a₁)]
  case ask n =>
    cases hr : B.records n with | none => exact h | some r => ?_
    simp only [Option.elim]; split; swap; · exact h
    next x c hx hc =>
    split_ifs with e; · exact h
    have at' : At r.list x.attempt r.asked := ⟨x, hx, rfl⟩
    obtain ⟨t, u, mt⟩ := g.records n r hr
    obtain ⟨r₁, r₂, -, r₄⟩ := b.records n r hr
    have hm := g.home n r _ _ hr at' fun d => e d.1
    refine .vault ⟨r₄ c (List.mem_of_getElem? hc), not_not.1 fun z => b.unasked hr e at' (g.masks _ z), t,
      ⟨by rw [mt.list, mt.asked, r₁, hm], by rw [mt.list, r₁, u], x, by rw [mt.list, mt.asked]; exact hx, rfl, r₂.own x (List.mem_of_getElem? hx)⟩,
      mt.open' e, mt.asked ▸ mt.ready _ c hc⟩ fun z _ _ =>
      ⟨b.note hr _ rfl rfl rfl rfl rfl rfl r₄ (absurd · e) (fun a y => ?_) fun a y => ?_, w.change _ rfl (fun _ _ _ => id) w.made fun l => ?_,
        g.note hr rfl rfl rfl rfl rfl rfl (Nat.le_succ _) (fun _ d => absurd d.1 e) rfl (fun l y => ?_) ?_ fun a y => ?_, m⟩
    · show a ∈ ite _ _ _; split_ifs; exacts [.inr y, y]
    · change a ∈ ite _ _ _ at y; split_ifs at y with v
      exacts [y.elim (fun y => .inr ⟨v, _, rfl, y ▸ at'⟩) .inl, .inl y]
    · refine (congrArg _ (Book.note_records ..)).trans ?_
      split_ifs with y; exacts [by simp [y, hr], rfl]
    · exact if_neg (show ¬ (s.home x.attempt).map (·.1) = some l by simp [hm, Ne.symm y])
    · refine ⟨{ t with asked := t.asked + 1, passed := z.2.map fun _ => t.asked },
        (if_pos (show (s.home x.attempt).map (·.1) = some n by simp [hm])).trans (congrArg _ u), mt.list, congrArg (· + 1) mt.asked,
        fun y => ?_, fun y => ⟨r.asked, rfl, ?_⟩, mt.picks, mt.ready⟩ <;> cases v : z.2 <;> simp_all [mt.asked]
    · change update s.masks x.attempt _ a ≠ none at y
      rw [update_apply] at y; split_ifs at y with v
      exacts [.inr ⟨n, _, r.asked, (Book.note_records ..).trans (if_pos rfl), Nat.lt_succ_self _, v ▸ at'⟩, .inl y]
  case reclaim j n i =>
    show Strong _ _ _ _ _ _; split; swap; · exact h
    next o ho => split_ifs with e; exacts [⟨b.reclaim ho e.2, w.leave .., g.same rfl rfl rfl rfl rfl, m⟩, h]
  case close j n => exact close j n g
  case spend j y =>
    show Strong _ _ _ _ _ _; split
    · exact close j _ g
    · next u no e => exact ⟨b.mark _ rfl rfl rfl rfl rfl rfl (b.honest j y (e ▸ Option.some_ne_none _)) (fun _ => rfl)
        (fun n z => no n (Option.some.inj (e.symm.trans z))) (by simp) (by simp),
        w.change _ rfl (fun _ _ _ => id) (marked (w.made j y (e ▸ Option.some_ne_none _))) fun _ => rfl, g.same rfl rfl rfl rfl rfl, m⟩
    · exact h
  case restart j =>
    refine ⟨b.restart j, w.change _ rfl (fun l n o e => ?_) (fun l y e => w.made l y ?_) fun _ => rfl, g.same rfl rfl rfl rfl rfl, m⟩
    · by_cases x : l = j <;> simp_all
    · by_cases x : l = j <;> simp_all [Book.setMarks]

theorem Strong.step (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) (h : Strong C C' H k B s) (x : Call p) :
    Along Q H k (fun o s => Strong C C' H k o.2 s) (Book.step C C' Q x B) s := by
  unfold Book.step; split
  · next k' e => rw [h.link.key k' e]; exact h.act ok hs hC x
  · split; swap; · exact h
    split_ifs; · exact h
    refine .vault trivial fun r _ e => ⟨h.sound.same _ rfl rfl rfl rfl rfl le_rfl, h.views.change _ rfl (fun _ _ _ => id) h.views.made fun _ => rfl,
      { h.link with key := fun k' z => ?_, records := fun n t z => ?_ }, h.made⟩
    · rcases e with rfl | rfl
      · cases z
      · exact (Option.some.inj z).symm
    · obtain ⟨u, x, y⟩ := h.link.records n t z; exact ⟨u, x, { y with }⟩

theorem strongUse : StrongUse := fun p C C' Q α A H k ok hs hC => by
  have key (B : Book p) (s : Seen₂ p) (h : Strong C C' H k B s) : Along Q H k (fun _ _ => True)
      (A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C C' Q x B) B) s := by
    induction A generalizing B s with
    | ret => trivial
    | draw _ f ih => exact fun b => ih b B s h
    | ask x f ih =>
      cases x with
      | inl x => exact ih _ B s h
      | inr x => exact (h.step ok hs hC x).bind fun o s h => ih o.1 o.2 s h
  exact (key {} {} ⟨.first, .first ok hs hC, by constructor <;> simp, nofun⟩).keeps

end MoulinTables.Two
