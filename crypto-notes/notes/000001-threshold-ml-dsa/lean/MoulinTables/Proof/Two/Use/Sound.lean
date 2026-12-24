import MoulinTables.Statement.Two.Claims

/-! # Frazil in two rounds: the invariant of the book -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

/-- The attempt `a` stands at position `i` of the list. -/
def At (l : Listing p) (a : Name) (i : ℕ) : Prop := ∃ x, l.positions[i]? = some x ∧ x.attempt = a
/-- The tests on the form of a list. -/
structure Formed (l : Listing p) : Prop where
  within : l.signers ⊆ p.preparers
  size : #l.signers = p.T
  short : l.positions.length ≤ 16
  apart : (l.positions.map (·.attempt)).Nodup
  own : ∀ x ∈ l.positions, x.kit = x.attempt
theorem Formed.unique {l : Listing p} (h : Formed l) {a i i'} (e : At l a i) (e' : At l a i') : i = i' := by
  obtain ⟨x, hx, rfl⟩ := e; obtain ⟨y, hy, e⟩ := e'
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hx; obtain ⟨b', rfl⟩ := List.getElem?_eq_some_iff.1 hy
  exact (List.Nodup.getElem_inj_iff h.apart (i := i) (j := i') (hi := by simpa) (hj := by simpa)).1 (by simpa using e.symm)
/-- An earlier position has passed. -/
def Record.Dead (r : Record p) (i : ℕ) : Prop := r.passed ∧ r.asked ≤ i

namespace Book
variable (B : Book p)
/-- The party has sent List on this list. -/
def Joined (j : p.Party) (l : Listing p) : Prop := ({ list := l } : View p) ∈ B.called j
/-- An attempt at an earlier position has passed in some list. -/
def Behind (l : Listing p) (i : ℕ) : Prop := ∃ i' < i, ∃ a ∈ B.passed, At l a i'
/-- The attempt was asked for. -/
def Asked (a : Name) : Prop := ∃ n r i, B.records n = some r ∧ i < r.asked ∧ At r.list a i

structure Sound (C C' : Finset p.Party) : Prop where
  honest : ∀ j y, B.mark j y ≠ none → j ∉ C
  free : ∀ j a, B.mark j (.attempt a) = some .free → a ∈ B.committed
  listed : ∀ j a n, B.mark j (.attempt a) = some (.listed n) → a ∈ B.committed
  joined : ∀ j l, B.Joined j l → B.mark j (.coin l.coin) = some .spent ∧ Formed l
  once : ∀ j l l', B.Joined j l → B.Joined j l' → l.coin = l'.coin → l = l'
  lists : ∀ j n o, B.lists j n = some o → o.view.list.coin = n ∧ B.Joined j o.view.list
  held : ∀ j l a i, j ∉ C' → B.Joined j l → At l a i →
    B.mark j (.attempt a) = some (.listed l.coin) ∨ B.mark j (.attempt a) = some .spent ∨ B.Behind l i
  pair : ∀ j l l' a i i', j ∉ C' → B.Joined j l → B.Joined j l' → l ≠ l' → At l a i → At l' a i' → B.Behind l i ∨ B.Behind l' i'
  records : ∀ n r, B.records n = some r → r.list.coin = n ∧ Formed r.list ∧ (∀ j ∈ r.list.signers \ C, B.Joined j r.list) ∧ ∀ c ∈ r.ready, Fit c
  passed : ∀ a ∈ B.passed, ∃ n r i, B.records n = some r ∧ r.passed ∧ r.asked = i + 1 ∧ At r.list a i
  dead : ∀ n n' r r' a i i', B.records n = some r → B.records n' = some r' → n ≠ n' → At r.list a i → At r'.list a i' → r.Dead i ∨ r'.Dead i'

@[simp] theorem setMarks_mark (j f l) : (B.setMarks j f).mark l = if l = j then f else B.mark l := by
  by_cases e : l = j <;> simp [setMarks, e]
theorem leave_mark (j n keep l y) : (B.leave j n keep).mark l y =
    if l = j ∧ B.mark j y = some (.listed n) then some (if keep y then .free else .spent) else B.mark l y := by
  by_cases e : l = j <;> simp [leave, setMarks, e]
theorem leave_lists {j n keep l m o} (h : (B.leave j n keep).lists l m = some o) : B.lists l m = some o := by
  simp only [leave, update_apply] at h
  split_ifs at h with e
  · subst e; rw [update_apply] at h; split_ifs at h; exact h
  · exact h

variable {B} {C C' : Finset p.Party}
theorem Sound.first : ({} : Book p).Sound C C' := by constructor <;> simp [Joined]

/-- A change of marks that keeps the views and the records. -/
theorem Sound.change (h : B.Sound C C') (B' : Book p) (hc : B'.called = B.called) (hr : B'.records = B.records) (hp : B'.passed = B.passed)
    (hl : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) (h1 : ∀ j y, B'.mark j y ≠ none → j ∉ C)
    (h2 : ∀ j y, B.mark j y = some .spent → B'.mark j y = some .spent)
    (h3 : ∀ j a l i, j ∉ C' → B.Joined j l → At l a i → B.mark j (.attempt a) = some (.listed l.coin) →
      B'.mark j (.attempt a) = some (.listed l.coin) ∨ B'.mark j (.attempt a) = some .spent ∨ B.Behind l i)
    (h4 : ∀ j a, B'.mark j (.attempt a) = some .free → a ∈ B'.committed)
    (h5 : ∀ j a n, B'.mark j (.attempt a) = some (.listed n) → a ∈ B'.committed) : B'.Sound C C' := by
  have J : B'.Joined = B.Joined := by funext j l; simp [Joined, hc]
  have K : B'.Behind = B.Behind := by funext l i; simp [Behind, hp]
  refine ⟨h1, h4, h5, fun j l e => ?_, J ▸ h.once, fun j n o e => J ▸ h.lists j n o (hl j n o e), fun j l a i c e x => ?_,
    by rw [J, K]; exact h.pair, by rw [J, hr]; exact h.records, by rw [hp, hr]; exact h.passed, by rw [hr]; exact h.dead⟩
  · rw [J] at e; exact ⟨h2 _ _ (h.joined j l e).1, (h.joined j l e).2⟩
  · rw [J] at e; rw [K]
    rcases h.held j l a i c e x with y | y | y
    exacts [h3 j a l i c e x y, .inr (.inl (h2 _ _ y)), .inr (.inr y)]

/-- A change outside marks, lists, views and records. -/
theorem Sound.same (h : B.Sound C C') (B' : Book p) (hm : B'.mark = B.mark) (hl : B'.lists = B.lists) (hc : B'.called = B.called)
    (hr : B'.records = B.records) (hp : B'.passed = B.passed) (hk : B.committed ⊆ B'.committed) : B'.Sound C C' :=
  h.change B' hc hr hp (by simp [hl]) (hm ▸ h.honest) (by simp [hm]) (fun _ _ _ _ _ _ _ e => .inl (hm ▸ e))
    (fun j a e => hk (h.free j a (hm ▸ e))) fun j a n e => hk (h.listed j a n (hm ▸ e))

theorem Sound.leave (h : B.Sound C C') (j n keep) (hk : j ∉ C' → ∀ a l i, B.Joined j l → l.coin = n → At l a i → keep (.attempt a) → B.Behind l i) :
    (B.leave j n keep).Sound C C' := by
  refine h.change _ rfl rfl rfl (fun _ _ _ => leave_lists B) (fun l y e => ?_) (fun l y e => ?_) (fun l a L i c x y e => ?_) (fun l a e => ?_) fun l a m e => ?_
  all_goals rw [leave_mark] at *
  · split_ifs at e with z z'
    exacts [z.1 ▸ h.honest j y (by simp [z.2]), z.1 ▸ h.honest j y (by simp [z.2]), h.honest l y e]
  · rw [if_neg]; exact e
    rintro ⟨rfl, z⟩; simp [z] at e
  · by_cases z : l = j ∧ B.mark j (.attempt a) = some (.listed n)
    · obtain ⟨rfl, z⟩ := z
      by_cases k : keep (.attempt a)
      · exact .inr (.inr (hk c a L i x (by simpa [z] using e.symm) y k))
      · simp [z, k]
    · rw [if_neg z]; exact .inl e
  · split_ifs at e with z z'
    exacts [h.listed j a n z.2, by simp at e, h.free l a e]
  · split_ifs at e with z z'
    exacts [by simp at e, by simp at e, h.listed l a m e]

theorem Sound.close (h : B.Sound C C') (j n) : (B.leave j n fun _ => False).Sound C C' := h.leave j n _ (by simp)

theorem Sound.reclaim (h : B.Sound C C') {j n i o} (ho : B.lists j n = some o) (hi : j ∈ C' ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ B.passed) :
    (B.leave j n fun y => ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt).Sound C C' := by
  refine h.leave j n _ fun c a l k x e y ⟨z, hz, ez⟩ => ?_
  obtain ⟨u, v⟩ := h.lists j n o ho
  obtain rfl := h.once j _ _ x v (e.trans u.symm)
  obtain ⟨w, hw, pw⟩ := hi.resolve_left c
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hz
  rw [List.getElem?_drop] at hm
  obtain rfl := (h.joined j _ x).2.unique y ⟨z, hm, (Item.attempt.inj ez).symm⟩
  exact ⟨i, by omega, _, pw, w, hw, rfl⟩

/-- One mark changes, from a mark that no list holds. -/
theorem Sound.mark (h : B.Sound C C') {j y m} (B' : Book p) (hm : B'.mark = (B.setMarks j (update (B.mark j) y (some m))).mark) (hl : B'.lists = B.lists)
    (hc : B'.called = B.called) (hr : B'.records = B.records) (hp : B'.passed = B.passed) (hk : B'.committed = B.committed) (hj : j ∉ C)
    (h1 : B.mark j y = some .spent → m = .spent) (h2 : ∀ n, B.mark j y ≠ some (.listed n)) (h3 : ∀ n, m ≠ .listed n)
    (h4 : ∀ a, y = .attempt a → m = .free → a ∈ B.committed) : B'.Sound C C' := by
  have M (l z) : B'.mark l z = if l = j ∧ z = y then some m else B.mark l z := by
    rw [hm, setMarks_mark]; by_cases e : l = j <;> simp [e, update_apply]
  refine h.change _ hc hr hp (by simp [hl]) (fun l z e => ?_) (fun l z e => ?_) (fun l a L i _ _ _ e => ?_) (fun l a e => ?_) fun l a n e => ?_
  all_goals rw [M] at *
  · split_ifs at e with x; exacts [x.1 ▸ hj, h.honest l z e]
  · split_ifs with x
    · obtain ⟨rfl, rfl⟩ := x; rw [h1 e]
    · exact e
  · refine .inl ?_
    rw [if_neg]; exact e
    rintro ⟨rfl, rfl⟩; exact h2 _ e
  · rw [hk]; split_ifs at e with x; exacts [h4 a x.2.symm (Option.some.inj e), h.free l a e]
  · rw [hk]; split_ifs at e with x; exacts [absurd (Option.some.inj e) (h3 n), h.listed l a n e]

theorem Sound.restart (h : B.Sound C C') (j) :
    Sound { B.setMarks j fun y => (B.mark j y).map fun _ => .spent with lists := update B.lists j fun _ => none } C C' := by
  have M (l z) : (B.setMarks j fun y => (B.mark j y).map fun _ => Mark.spent).mark l z =
      if l = j then (B.mark j z).map fun _ => .spent else B.mark l z := by
    rw [setMarks_mark]; split_ifs <;> rfl
  refine h.change _ rfl rfl rfl (fun l n o e => ?_) (fun l z e => ?_) (fun l z e => ?_) (fun l a L i _ _ _ e => ?_) (fun l a e => ?_) fun l a n e => ?_
  · by_cases x : l = j <;> simp_all
  all_goals simp only [M] at *
  · split_ifs at e with x; exacts [x ▸ h.honest j z (by simpa using e), h.honest l z e]
  · split_ifs with x; exacts [by subst x; simp [e], e]
  · split_ifs with x; exacts [by subst x; simp [e], .inl e]
  · split_ifs at e with x; exacts [by simp at e, h.free l a e]
  · split_ifs at e with x; exacts [by simp at e, h.listed l a n e]

theorem send_joined (B : Book p) (j n o l L) : (B.send j n o).Joined l L ↔ B.Joined l L ∨ l = j ∧ o.view = { list := L } := by
  by_cases e : l = j <;> simp [Joined, send, e, eq_comm, or_comm]
theorem send_lists (B : Book p) (j n o l m) : (B.send j n o).lists l m = if l = j ∧ m = n then some o else B.lists l m := by
  by_cases e : l = j <;> simp [send, e, update_apply]

/-- A later request on a list that the party holds. -/
theorem Sound.step (h : B.Sound C C') {j n o o'} (ho : B.lists j n = some o) (hl : o'.view.list = o.view.list) (hs : o'.view.steps ≠ []) :
    (B.send j n o').Sound C C' := by
  have J : (B.send j n o').Joined = B.Joined := by
    funext l L; rw [send_joined, or_iff_left]; rintro ⟨-, e⟩; exact hs (by rw [e])
  refine ⟨h.honest, h.free, h.listed, J ▸ h.joined, J ▸ h.once, fun l m x e => ?_, J ▸ h.held, J ▸ h.pair, J ▸ h.records, h.passed, h.dead⟩
  rw [send_lists] at e; rw [J]
  split_ifs at e with z
  · obtain ⟨rfl, rfl⟩ := z; obtain rfl := Option.some.inj e; rw [hl]; exact h.lists _ _ o ho
  · exact h.lists l m x e

/-- The book after a party has sent List. -/
def listing (B : Book p) (j : p.Party) (l : Listing p) : Book p := (B.setMarks j fun y => if y = .coin l.coin then some .spent else
  if ∃ a ∈ l.positions.map (·.attempt), y = .attempt a then some (.listed l.coin) else B.mark j y).send j l.coin { view := { list := l } }
theorem at_mem {l : Listing p} {a} : (∃ i, At l a i) ↔ ∃ x ∈ l.positions, x.attempt = a :=
  ⟨fun ⟨_, x, e, z⟩ => ⟨x, List.mem_of_getElem? e, z⟩, fun ⟨x, e, z⟩ => let ⟨i, e⟩ := List.getElem?_of_mem e; ⟨i, x, e, z⟩⟩

theorem Sound.join (h : B.Sound C C') {j l} (hf : Formed l) (hc : B.mark j (.coin l.coin) = some .free)
    (ha : ∀ x ∈ l.positions, B.mark j (.attempt x.attempt) = some .free) : (B.listing j l).Sound C C' := by
  have hj := h.honest j (.coin l.coin) (by simp [hc])
  have J (k L) : (B.listing j l).Joined k L ↔ B.Joined k L ∨ k = j ∧ L = l := by
    rw [listing, send_joined]; simp [Joined, setMarks, eq_comm]
  have M (k a) : (B.listing j l).mark k (.attempt a) = if k = j ∧ ∃ i, At l a i then some (.listed l.coin) else B.mark k (.attempt a) := by
    show (B.setMarks j _).mark k _ = _
    rw [setMarks_mark, at_mem]; by_cases e : k = j <;> simp [e, eq_comm]
  have N (k n) : (B.listing j l).mark k (.coin n) = if k = j ∧ n = l.coin then some .spent else B.mark k (.coin n) := by
    show (B.setMarks j _).mark k _ = _
    rw [setMarks_mark]; by_cases e : k = j <;> simp [e]
  have fr {a i} (e : At l a i) : B.mark j (.attempt a) = some .free := by
    obtain ⟨x, hx, rfl⟩ := e; exact ha x (List.mem_of_getElem? hx)
  have new {L} (e : B.Joined j L) : L.coin ≠ l.coin := fun z => by simpa [z, hc] using (h.joined j L e).1
  have old {L a i i'} (c : j ∉ C') (e : B.Joined j L) (x : At L a i) (y : At l a i') : B.Behind L i := by
    simpa [fr y] using h.held j L a i c e x
  refine ⟨fun k y e => ?_, fun k a e => ?_, fun k a n e => ?_, fun k L e => ?_, fun k L L' e e' z => ?_, fun k n o e => ?_,
    fun k L a i c e x => ?_, fun k L L' a i i' c e e' z x x' => ?_, fun n r e => ?_, h.passed, h.dead⟩
  · by_cases z : k = j
    · exact z ▸ hj
    · exact h.honest k y (by simpa [listing, send, setMarks, z] using e)
  · rw [M] at e; split_ifs at e; exacts [by simp at e, h.free k a e]
  · rw [M] at e; split_ifs at e with z
    exacts [let ⟨_, _, x⟩ := z; h.free j a (fr x), h.listed k a n e]
  · rw [N]; rcases (J _ _).1 e with e | ⟨rfl, rfl⟩
    · exact ⟨by split_ifs; exacts [rfl, (h.joined k L e).1], (h.joined k L e).2⟩
    · exact ⟨by simp, hf⟩
  · rcases (J _ _).1 e with u | ⟨rfl, rfl⟩ <;> rcases (J _ _).1 e' with u' | ⟨x, rfl⟩
    exacts [h.once k L L' u u' z, absurd z (new (x ▸ u)), absurd z.symm (new u'), rfl]
  · rw [listing, send_lists] at e; rw [J]
    split_ifs at e with z
    · obtain rfl := Option.some.inj e; exact ⟨z.2.symm, .inr ⟨z.1, rfl⟩⟩
    · exact ⟨(h.lists k n o e).1, .inl (h.lists k n o e).2⟩
  · rw [M]; rcases (J _ _).1 e with u | ⟨rfl, rfl⟩
    · split_ifs with z
      · obtain ⟨rfl, _, z⟩ := z; exact .inr (.inr (old c u x z))
      · exact h.held k L a i c u x
    · exact .inl (if_pos ⟨rfl, i, x⟩)
  · rcases (J _ _).1 e with u | ⟨rfl, rfl⟩ <;> rcases (J _ _).1 e' with u' | ⟨y, rfl⟩
    exacts [h.pair k L L' a i i' c u u' z x x', by subst y; exact .inl (old c u x x'), .inr (old c u' x' x), absurd rfl z]
  · obtain ⟨a, b, c, d⟩ := h.records n r e
    exact ⟨a, b, fun k x => (J _ _).2 (.inl (c k x)), d⟩

/-- Two lists in form share a signer outside `C'`. -/
theorem common (ok : p.Ok) (hC : #C' ≤ p.f) {l l' : Listing p} (h : Formed l) (h' : Formed l') : ∃ j ∈ l.signers, j ∈ l'.signers ∧ j ∉ C' := by
  have a := card_union_add_card_inter l.signers l'.signers
  have b : #(l.signers ∪ l'.signers) ≤ #p.preparers := card_le_card (union_subset h.within h'.within)
  have c := le_card_sdiff C' (l.signers ∩ l'.signers)
  have := ok.overlap; have := h.size; have := h'.size
  obtain ⟨j, e⟩ := card_pos.1 (show 0 < #((l.signers ∩ l'.signers) \ C') by omega)
  exact ⟨j, by simpa [and_assoc] using e⟩

/-- **The key step.** All honest signers have joined a list that has no record. Then each of its attempts is dead in each complete list. -/
theorem Sound.dead_before (h : B.Sound C C') (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) {l} (hf : Formed l) (hn : B.records l.coin = none)
    (all : ∀ j ∈ l.signers \ C, B.Joined j l) (i) : ∀ a n r k, At l a i → B.records n = some r → At r.list a k → r.Dead k := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  intro a n r k x e y
  obtain ⟨r₁, r₂, r₃, -⟩ := h.records n r e
  obtain ⟨j, j₁, j₂, j₃⟩ := common ok hC hf r₂
  have j₄ : j ∉ C := fun z => j₃ (hs z)
  have ne : l ≠ r.list := fun z => by rw [z, r₁, e] at hn; cases hn
  rcases h.pair j _ _ a i k j₃ (all j (by simp [*])) (r₃ j (by simp [*])) ne x y with ⟨i', lt, b, pb, z⟩ | ⟨k', lt, b, pb, z⟩ <;>
    obtain ⟨m, t, u, t₁, t₂, t₃, t₄⟩ := h.passed b pb
  · have := (ih i' lt b m t u z t₁ t₄).2; omega
  · by_cases w : m = n
    · subst w; obtain rfl := Option.some.inj (e.symm.trans t₁)
      obtain rfl := r₂.unique z t₄
      exact ⟨t₂, by omega⟩
    · rcases h.dead m n t r b u k' t₁ e w t₄ z with d | d
      exacts [by have := d.2; omega, ⟨d.1, by have := d.2; omega⟩]

theorem note_records (B : Book p) (n r m) : (B.note n r).records m = if m = n then some r else B.records m := update_apply ..
/-- A party that holds the coin as free finds no record of it among its own lists' signers. -/
theorem Sound.no_record (h : B.Sound C C') (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) {j l} (hf : Formed l) (hj : j ∈ l.signers)
    (hc : B.mark j (.coin l.coin) = some .free) (all : ∀ k ∈ l.signers \ C, (B.listing j l).Joined k l) : B.records l.coin = none := by
  by_contra e
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 e
  obtain ⟨r₁, r₂, r₃, -⟩ := h.records _ r e
  obtain ⟨k, k₁, k₂, k₃⟩ := common ok hC hf r₂
  have k₄ : k ∉ C := fun z => k₃ (hs z)
  have own (L) (x : B.Joined j L) : L.coin ≠ l.coin := fun z => by simpa [z, hc] using (h.joined j L x).1
  have a := r₃ k (by simp [*])
  have b := all k (by simp [*])
  rw [listing, send_joined] at b
  rcases b with b | ⟨rfl, -⟩
  · obtain rfl := h.once k _ _ a b r₁
    exact own _ (r₃ j (mem_sdiff.2 ⟨hj, h.honest j _ (hc ▸ Option.some_ne_none _)⟩)) rfl
  · exact own _ a r₁

theorem Sound.complete (h : B.Sound C C') (ok : p.Ok) (hs : C ⊆ C') (hC : #C' ≤ p.f) {l} (hf : Formed l) (hn : B.records l.coin = none)
    (all : ∀ j ∈ l.signers \ C, B.Joined j l) (κ : Toss) : (B.note l.coin { list := l, toss := κ }).Sound C C' := by
  have up {n r} (e : B.records n = some r) : (B.note l.coin { list := l, toss := κ }).records n = some r := by
    rw [note_records, if_neg (fun z => by simp [z, hn] at e), e]
  refine ⟨h.honest, h.free, h.listed, h.joined, h.once, h.lists, h.held, h.pair, fun n r e => ?_, fun a e => ?_, fun n n' r r' a i i' e e' z x x' => ?_⟩
  · rw [note_records] at e; split_ifs at e with z
    · obtain rfl := Option.some.inj e; exact ⟨z.symm, hf, all, by simp⟩
    · exact h.records n r e
  · obtain ⟨n, r, i, x, y⟩ := h.passed a e; exact ⟨n, r, i, up x, y⟩
  · rw [note_records] at e e'; split_ifs at e e' with u v v
    · exact absurd (u.trans v.symm) z
    · obtain rfl := Option.some.inj e; exact .inr (h.dead_before ok hs hC hf hn all i a n' r' i' x e' x')
    · obtain rfl := Option.some.inj e'; exact .inl (h.dead_before ok hs hC hf hn all i' a n r i x' e x)
    · exact h.dead n n' r r' a i i' e e' z x x'

/-- A record changes, and keeps its list. If it had passed, it stays so. -/
theorem Sound.note (h : B.Sound C C') {n r r'} (hr : B.records n = some r) (B' : Book p) (hm : B'.mark = B.mark) (hl : B'.lists = B.lists)
    (hc : B'.called = B.called) (hk : B'.committed = B.committed) (hR : B'.records = (B.note n r').records) (h1 : r'.list = r.list)
    (h2 : ∀ c ∈ r'.ready, Fit c) (h3 : r.passed → r'.passed ∧ r'.asked = r.asked) (h4 : B.passed ⊆ B'.passed)
    (h5 : ∀ a ∈ B'.passed, a ∈ B.passed ∨ r'.passed ∧ ∃ i, r'.asked = i + 1 ∧ At r.list a i) : B'.Sound C C' := by
  have J : B'.Joined = B.Joined := by funext j l; simp [Joined, hc]
  have K {l i} (e : B.Behind l i) : B'.Behind l i := let ⟨k, a, b, c, d⟩ := e; ⟨k, a, b, h4 c, d⟩
  have D {i} (e : r.Dead i) : r'.Dead i := ⟨(h3 e.1).1, (h3 e.1).2 ▸ e.2⟩
  refine ⟨hm ▸ h.honest, by rw [hm, hk]; exact h.free, by rw [hm, hk]; exact h.listed, by rw [J, hm]; exact h.joined, J ▸ h.once,
    by rw [J, hl]; exact h.lists, fun j l a i c e x => ?_, fun j l l' a i i' c e e' z x x' => ?_, fun m t e => ?_, fun a e => ?_,
    fun m m' t t' a i i' e e' z x x' => ?_⟩
  · rw [J] at e; rw [hm]; exact (h.held j l a i c e x).imp_right (Or.imp_right K)
  · rw [J] at e e'; exact (h.pair j l l' a i i' c e e' z x x').imp K K
  · rw [hR, note_records] at e; rw [J]; split_ifs at e with z
    · obtain rfl := Option.some.inj e; obtain ⟨a, b, c, -⟩ := h.records n r hr
      rw [h1]; exact ⟨z ▸ a, b, c, h2⟩
    · exact h.records m t e
  · rcases h5 a e with e | ⟨e, i, x, y⟩
    · obtain ⟨m, t, i, x, y, z, w⟩ := h.passed a e
      by_cases u : m = n
      · subst u; obtain rfl := Option.some.inj (hr.symm.trans x)
        exact ⟨m, r', i, by simp [hR, note_records], (h3 y).1, (h3 y).2 ▸ z, h1 ▸ w⟩
      · exact ⟨m, t, i, by simp [hR, note_records, u, x], y, z, w⟩
    · exact ⟨n, r', i, by simp [hR, note_records], e, x, h1 ▸ y⟩
  · rw [hR, note_records] at e e'; split_ifs at e e' with u v v
    · exact absurd (u.trans v.symm) z
    · obtain rfl := Option.some.inj e; exact (h.dead n m' r t' a i i' hr e' (u ▸ z) (h1 ▸ x) x').imp_left D
    · obtain rfl := Option.some.inj e'; exact (h.dead m n t r a i i' e hr (v ▸ z) x (h1 ▸ x')).imp_right D
    · exact h.dead m m' t t' a i i' e e' z x x'

/-- The next position of a list that has not passed was not asked for in any list. -/
theorem Sound.unasked (h : B.Sound C C') {n r a} (hr : B.records n = some r) (hp : ¬ r.passed) (x : At r.list a r.asked) : ¬ B.Asked a := by
  rintro ⟨m, t, i, e, lt, y⟩
  by_cases u : m = n
  · subst u; obtain rfl := Option.some.inj (hr.symm.trans e)
    have := (h.records m r hr).2.1.unique x y; omega
  · rcases h.dead m n t r a i _ e hr u y x with d | d
    exacts [by have := d.2; omega, hp d.1]
end Book

end MoulinTables.Two
