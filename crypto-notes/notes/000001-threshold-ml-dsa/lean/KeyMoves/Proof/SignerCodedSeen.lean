import KeyMoves.Proof.SignerCodedForm

/-! # The record of a book inside the record of the common game -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Function Classical MoulinTables
open MoulinCores (Chal bits)
open Nat (pair unpair)
variable {p : Profile} {rank : Mat → Moulin.Digits → Fin 16 → Fin 8192} (b : Slot p rank)

abbrev Whole (rank : Mat → Moulin.Digits → Fin 16 → Fin 8192) := Seen mixed (common rank)
/-- The common record holds the record of the book under its names. -/
structure Holds (t : Seen₃ p) (S : Whole rank) : Prop where
  covers : ∀ a, S.covers (pair b.c a) = (t.covers a).map (⟨b.size, ·⟩)
  faces : ∀ κ, S.faces (pair b.c κ) = (t.faces κ).map (⟨b.size, ·⟩)
  coins : ∀ n, pair b.c n ∈ S.coins ↔ n ∈ t.coins
  commits : ∀ a, S.commits (pair b.c a) = t.commits a
  lists : ∀ n, S.lists (pair b.c n) = (t.lists n).map b.entry
  home : ∀ κ, S.home (pair b.c κ) = (t.home κ).map fun y => (pair b.c y.1, y.2)
  masks : ∀ κ, S.masks (pair b.c κ) = (t.masks κ).map fun y => (pair b.c y.1, y.2)
  shifts : ∀ z, S.shifts (b.point z) = t.shifts z
  homed : ∀ κ, t.home κ ≠ none → t.faces κ ≠ none
/-- The records agree outside the book number `c`. -/
structure Apart (c : ℕ) (S S' : Whole rank) : Prop where
  covers : ∀ n, ¬ Mine c n → S'.covers n = S.covers n
  faces : ∀ n, ¬ Mine c n → S'.faces n = S.faces n
  coins : ∀ n, ¬ Mine c n → (n ∈ S'.coins ↔ n ∈ S.coins)
  commits : ∀ n, ¬ Mine c n → S'.commits n = S.commits n
  lists : ∀ n, ¬ Mine c n → S'.lists n = S.lists n
  home : ∀ n, ¬ Mine c n → S'.home n = S.home n
  masks : ∀ n, ¬ Mine c n → S'.masks n = S.masks n
  shifts : ∀ z, ¬ Mine c z.2.1.coin → S'.shifts z = S.shifts z
/-- A list names items of its own book. -/
def Owned (S : Whole rank) : Prop := ∀ n e, S.lists n = some e → ∀ y ∈ e.list.positions, ∀ c, Mine c y.attempt ∨ Mine c y.kit → Mine c n
variable {b} {t : Seen₃ p} {S S' : Whole rank}
theorem Holds.apart (h : Holds b t S) {c} (n : b.c ≠ c) (a : Apart c S S') : Holds b t S' :=
  have o := other_pair n
  ⟨fun _ => (a.covers _ (o _)).trans (h.covers _), fun _ => (a.faces _ (o _)).trans (h.faces _), fun _ => (a.coins _ (o _)).trans (h.coins _),
    fun _ => (a.commits _ (o _)).trans (h.commits _), fun _ => (a.lists _ (o _)).trans (h.lists _), fun _ => (a.home _ (o _)).trans (h.home _),
    fun _ => (a.masks _ (o _)).trans (h.masks _), fun _ => (a.shifts _ (o _)).trans (h.shifts _), h.homed⟩

theorem update_along {X Y A B : Type} {_ : DecidableEq X} {_ : DecidableEq Y} {g : X → Y} (hg : Injective g) {F : Y → B} {f : X → A} {j : A → B}
    (h : ∀ a, F (g a) = j (f a)) (a : X) (v : A) (a' : X) : update F (g a) (j v) (g a') = j (update f a v a') := by
  by_cases e : a' = a
  · subst e; simp only [update_self]
  · rw [update_of_ne e, update_of_ne (hg.ne e), h]
theorem idx_map {f : ℕ → ℕ} (hf : Injective f) (l : List ℕ) (a : ℕ) : (l.map f).idxOf? (f a) = l.idxOf? a := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.idxOf?_cons, ih, hf.eq_iff]
theorem kits (l : Listing p) : (b.list l).positions.map (·.kit) = (l.positions.map (·.kit)).map (pair b.c) := by
  simp only [Slot.list, List.map_map]; rfl

theorem Holds.note (h : Holds b t S) {Q} {x : Use₃ p} (al : t.Rules Q x) (r : x.Reply) (o : Drawn) :
    Holds b (t.note x r o) (S.note (b.send x) (b.forth x r) o) := by
  have i := pair_inj b.c
  cases x with
  | key => exact { h with }
  | nonce a v => exact { h with covers := update_along i (j := Option.map _) h.covers a (some r) }
  | kit κ v => exact { h with
      faces := update_along i (j := Option.map _) h.faces κ (some r)
      homed := fun k e => by
        show update t.faces κ _ k ≠ none
        rw [update_apply]; split_ifs
        exacts [nofun, h.homed k e] }
  | coin n => exact { h with coins := fun m => or_congr i.eq_iff (h.coins m) }
  | commit a v => exact { h with commits := update_along i (j := id) h.commits a _ }
  | plus κ l j => exact { h with shifts := update_along b.point_inj (j := id) h.shifts (κ, l, j) _ }
  | complete l => exact { h with
      lists := update_along i (j := Option.map _) h.lists l.coin (some { list := l, picks := o.map (·.2) })
      home := fun k => by
        simp only [Seen.note, Seen.after, Slot.send, kits, idx_map i]
        cases (l.positions.map (·.kit)).idxOf? k
        exacts [h.home k, rfl]
      shifts := fun z => by
        simp only [Seen.note, Seen.after, Slot.send, Slot.forth, h.shifts]
        exact if_congr (and_congr_right' b.list_inj.eq_iff) rfl rfl
      homed := fun k e => by
        simp only [Seen.note, Seen.after] at e ⊢
        cases z : (l.positions.map (·.kit)).idxOf? k with
        | none => exact h.homed k (by simpa [z] using e)
        | some j =>
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.isSome_idxOf?.1 (by rw [z]; rfl))
          exact (al.2.2.2.2 x hx).2.1 }
  | mask a κ c => exact { h with masks := update_along i (j := Option.map _) h.masks κ (some (a, c, r)) }
  | verdict a κ c D => exact { h with
      lists := fun n => by
        simp only [Seen.note, Seen.after, Slot.send, Slot.forth, h.home, h.lists]
        cases t.home κ <;> simp [apply_ite (Option.map b.entry), Slot.entry, comp_def] }
theorem Holds.out (h : Holds b t S) (x : Use₃ p) (r) (o : Drawn) : Apart b.c S (S.note (b.send x) r o) := by
  have s : Apart b.c S S := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  cases x with
  | key => exact { s with }
  | nonce => exact { s with covers := fun n e => update_of_ne (Mine.ne e _) .. }
  | kit => exact { s with faces := fun n e => update_of_ne (Mine.ne e _) .. }
  | coin => exact { s with coins := fun n e => or_iff_right (Mine.ne e _) }
  | commit => exact { s with commits := fun n e => update_of_ne (Mine.ne e _) .. }
  | plus => exact { s with shifts := fun z e => update_of_ne (by rintro rfl; exact e (mine_pair ..)) .. }
  | complete l => exact { s with
      lists := fun n e => update_of_ne (Mine.ne e _) ..
      home := fun n e => by
        simp only [Seen.note, Seen.after, Slot.send, kits]
        rw [List.idxOf?_eq_none_iff.2 fun z => let ⟨_, _, w⟩ := List.mem_map.1 z; Mine.ne e _ w.symm]; rfl
      shifts := fun z e => if_neg fun w : _ ∧ z.2.1 = _ => e (w.2 ▸ mine_pair ..) }
  | mask => exact { s with masks := fun n e => update_of_ne (Mine.ne e _) .. }
  | verdict a κ c D => exact { s with
      lists := fun n e => if_neg fun w => by
        rw [h.home] at w
        cases z : t.home κ <;> simp [z] at w
        exact Mine.ne e _ w.symm }
theorem Owned.note (h : Owned S) (x : Use₃ p) (r) (o : Drawn) : Owned (S.note (b.send x) r o) := by
  cases x with
  | complete l =>
    intro n e z y hy c m
    replace z : update S.lists (pair b.c l.coin) _ n = some e := z
    rw [update_apply] at z; split_ifs at z with w
    · cases z
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      simpa [w, Mine, place] using m
    · exact h n e z y hy c m
  | verdict a κ c D =>
    intro n e z
    simp only [Seen.note, Seen.after, Slot.send] at z
    split_ifs at z
    · obtain ⟨e', z', rfl⟩ := Option.map_eq_some_iff.1 z
      exact h n e' z'
    · exact h n e z
  | _ => exact h

theorem Holds.at (h : Holds b t S) {a κ e i} (w : t.At a κ e i) : S.At (pair b.c a) (pair b.c κ) (b.entry e) i := by
  obtain ⟨w₁, w₂, x, hx, rfl, rfl⟩ := w
  refine ⟨by rw [h.home, w₁]; rfl, (h.lists _).trans (by rw [w₂]; rfl), place b.c x, ?_, rfl, rfl⟩
  show (e.list.positions.map _)[i]? = _
  rw [List.getElem?_map, show e.list.positions[i]? = some x from hx]; rfl
/-- The rules of the book give the rules of the common game. -/
theorem Holds.rules (h : Holds b t S) (own : Owned S) {Q Q'} {x : Use₃ p} (al : t.Rules Q x) (room : (∃ a v, x = .commit a v) → S.tries < Q') :
    S.Rules Q' (b.send x) := by
  cases x with
  | key | plus => trivial
  | nonce a v => exact (h.covers a).trans (by rw [show t.covers a = none from al]; rfl)
  | kit κ v => exact (h.faces κ).trans (by rw [show t.faces κ = none from al]; rfl)
  | coin n => exact fun e => al ((h.coins n).1 e)
  | commit a v => exact ⟨by simpa [h.covers] using al.1, (h.commits a).trans al.2.1, room ⟨_, _, rfl⟩, al.2.2.2⟩
  | complete l =>
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := al
    refine ⟨(h.coins _).2 a₁, (h.lists _).trans (by rw [a₂]; rfl), (List.length_map ..).trans_le a₃, b.items l ▸ a₄.map (item_inj _), fun x' hx' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨c₁, c₂, c₃, c₄⟩ := a₅ x hx
    refine ⟨(h.commits _).trans_ne c₁, by simpa [place, h.faces] using c₂, (h.masks _).trans (by rw [c₃]; rfl), fun n e i y z₁ z₂ z₃ => ?_⟩
    have m := own n e z₁ y (List.mem_of_getElem? z₂) b.c (z₃.imp (fun w => by rw [w]; exact mine_pair ..) fun w => by rw [w]; exact mine_pair ..)
    rw [m.eq, h.lists] at z₁
    obtain ⟨e', w₁, rfl⟩ := Option.map_eq_some_iff.1 z₁
    obtain ⟨y', w₂, rfl⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans z₂)
    exact c₄ _ e' i y' w₁ w₂ (z₃.imp (pair_inj _ ·) (pair_inj _ ·))
  | mask a κ c => exact ⟨al.1, (h.masks κ).trans (by rw [al.2.1]; rfl), let ⟨e, i, w⟩ := al.2.2; ⟨_, i, h.at w⟩⟩
  | verdict a κ c D => exact ⟨(h.masks κ).trans (by rw [al.1]; rfl), let ⟨e, w, z⟩ := al.2; ⟨_, h.at w, z⟩⟩

end ManyBooks
