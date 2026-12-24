import RobustTables.Proof.Rate.RulesBook
import RobustTables.Proof.Rate.RulesCount

/-! # The base game keeps the rules on hidden values -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Book
open RobustTables.Ends (Told)
variable {p : Profile} {α β : Type}

namespace Ruled
theorem mono {t t' : α → Ghost p → Prop} (h : ∀ a u, t a u → t' a u) {c : Steps p α} {u} (r : Ruled t c u) : Ruled t' c u := by
  induction c generalizing u with
  | ret a => exact h _ _ r
  | draw q k ih => exact fun b => ih b (r b)
  | ask x k ih => exact ⟨r.1, fun y => ih y (r.2 y)⟩
theorem bind_iff {t : β → Ghost p → Prop} (c : Steps p α) (f : α → Steps p β) (u) :
    Ruled t (c >>= f) u ↔ Ruled (fun a u => Ruled t (f a) u) c u := by
  show Ruled t (c.bind f) u ↔ _
  induction c generalizing u with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun b => ih b u
  | ask x k ih => exact and_congr_right' (forall_congr' fun r => ih r _)
theorem map_iff {t : β → Ghost p → Prop} (c : Steps p α) (f : α → β) (u) : Ruled t (f <$> c) u ↔ Ruled (fun a u => t (f a) u) c u := bind_iff c _ u
theorem serve {Z σ : Type} {R : Z → Type} (I : σ → Ghost p → Prop) (h : (x : Z) → σ → Steps p (R x × σ))
    (step : ∀ x s u, I s u → Ruled (fun o u => I o.2 u) (h x s) u) (A : Prog Z R α) (s : σ) (u) (i : I s u) :
    Ruled (fun o u => I o.2 u) (A.serve h s) u := by
  induction A generalizing s u with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b s u i
  | ask x k ih => exact (bind_iff _ _ _).2 ((step x s u i).mono fun o u i => ih o.1 o.2 u i)
end Ruled

namespace Keep
/-- The record of hidden values against the record of uses, where `S` holds the revealed items. -/
structure Link (S : Set Item) (u : Used) (g : Ghost p) : Prop where
  made : g.made = u.made
  tried : ↑g.tried = u.committed
  sub : ∀ a ∈ u.committed, .attempt a ∈ u.made
  opened : ∀ y ∈ g.opened, y ∈ S ∨ match y with | .attempt a => a ∈ u.committed | .kit κ => u.masks κ ≠ none | .coin n => n ∈ u.tossed
  masks : ∀ κ y, u.masks κ = some y → y.1 ∈ u.committed
  lists : ∀ l ∈ g.lists, l.coin ∈ u.tossed
variable {S : Set Item} {u : Used} {g : Ghost p}

theorem Link.allows (h : Link S u g) (coins : ∀ n, .coin n ∉ S) {x : Ask p} (a : u.Allows x) (b : Avoids S x) : g.Allows (.inr (.inl x)) := by
  cases x with
  | nonce | kit | coin => exact fun e => a (h.made ▸ e)
  | commit y =>
    exact ⟨h.made ▸ a.1, fun e => (h.opened _ e).elim b a.2, fun e => a.2 (h.tried ▸ e)⟩
  | complete l =>
    obtain ⟨a₁, a₂, a₃, a₄⟩ := a
    refine ⟨fun e => a₂ (h.lists l e), h.made ▸ a₁, fun e => (h.opened _ e).elim (coins _) a₂, b.1, a₃, fun x hx => ?_⟩
    obtain ⟨c₁, -, c₂, c₃, -⟩ := a₄ x hx
    refine ⟨h.made ▸ h.sub _ c₁, h.made ▸ c₂, fun e => (h.opened _ e).elim (b.2 _ ?_) fun z => z c₃⟩
    exact List.mem_flatMap.2 ⟨x, hx, by simp⟩
  | _ => trivial
theorem Link.note (h : Link S u g) {x : Ask p} (a : u.Allows x) (r : x.Reply) : Link S (u.note x r) (g.note (.inr (.inl x))) := by
  cases x with
  | key | plus => exact h
  | nonce | kit | coin => exact { h with made := congrArg (insert _) h.made, sub := fun b e => .inr (h.sub b e) }
  | commit y =>
    refine ⟨h.made, (coe_insert ..).trans (congrArg (insert y) h.tried), fun b e => e.elim (fun e => e ▸ a.1) (h.sub b), fun z e => ?_,
      fun κ w e => .inr (h.masks κ w e), h.lists⟩
    rcases e with rfl | e
    · exact .inr (.inl rfl)
    · refine (h.opened z e).imp id ?_
      cases z
      exacts [.inr, id, id]
  | complete l =>
    refine { h with opened := fun z e => ?_, lists := fun l' e => ?_ }
    · rcases e with rfl | e
      · exact .inr (.inl rfl)
      · refine (h.opened z e).imp id ?_
        cases z
        exacts [id, id, .inr]
    · exact (mem_insert.1 e).imp (congrArg _) (h.lists l')
  | mask y κ c =>
    refine { h with opened := fun z e => ?_, masks := fun κ' w e => ?_ }
    · rcases e with rfl | rfl | e
      · exact .inr a.1
      · exact .inr (by simp [Used.note])
      · refine (h.opened z e).imp id ?_
        cases z with
        | kit κ' => exact fun e => by by_cases b : κ' = κ <;> simp [Used.note, b, e]
        | _ => exact id
    · by_cases b : κ' = κ
      · simp only [Used.note, b, update_self, Option.some.injEq] at e
        exact e ▸ a.1
      · exact h.masks κ' w (by simpa [Used.note, b] using e)
  | verdict y κ c D =>
    refine { h with opened := fun z e => ?_ }
    rcases e with rfl | rfl | e
    · exact .inr (h.masks κ _ a.2.1)
    · exact .inr (by simp [Used.note, a.2.1])
    · exact h.opened z e
theorem note_lists (g : Ghost p) (x : Ask p) : (g.note (.inr (.inl x))).lists = grown g.lists x := by cases x <;> rfl

/-- Code that keeps both monitors keeps the rules. -/
theorem ruled (coins : ∀ n, .coin n ∉ S) {P : α → Used → Prop} {P' : α → Finset (Listing p) → Prop} {c : Code p α} (a : Abides (plainUse p) P c u)
    (b : Abides (lister p S) P' c g.lists) (h : Link S u g) : Ruled (fun r g => P' r g.lists ∧ ∃ u, P r u ∧ Link S u g)
      (c.via fun | .inl z => act (.inl z) | .inr y => act (.inr (.inl y))) g := by
  induction c generalizing u g with
  | ret r => exact ⟨b, u, a, h⟩
  | draw q k ih => exact fun x => ih x (a x) (b x) h
  | ask x k ih => cases x with
    | inl z => exact ⟨trivial, fun r => ih r (a r trivial) (b r trivial) h⟩
    | inr y => exact ⟨h.allows coins a.1 b.1, fun r => ih r (a.2 r _ rfl) (b.2 r _ (note_lists g y)) (h.note a.1 r)⟩

variable (C C' : Finset p.Party)
/-- What holds between two moves of the base game. -/
structure Inv (s : (Spare × Told) × Book p) (g : Ghost p) : Prop where
  sound : s.2.Sound C C'
  link : ∃ u, Tied s.2 u ∧ Link s.1.1.shown u g
  both : Both s.1.1.used s.2 g.lists
  apart : ∀ y ∈ s.1.1.used, y ∉ s.1.1.shown
  coins : ∀ n, .coin n ∉ s.1.1.shown
variable {C C'}
theorem step (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) (Q : ℕ) (x : Bytes ⊕ Base p) (s : (Spare × Told) × Book p) (g : Ghost p) (i : Inv C C' s g) :
    Ruled (fun o g => Inv C C' o.2 g) (baseAct C C' Q x s) g := by
  obtain ⟨⟨U, said⟩, B⟩ := s
  rcases x with z | x | y | n
  · exact ⟨trivial, fun _ => i⟩
  · simp only [baseAct]
    split_ifs with l
    swap
    · exact i
    obtain ⟨u, tied, link⟩ := i.link
    have shown : (U.after x).shown = U.shown := by cases x <;> rfl
    have more : U.used ⊆ (U.after x).used := by cases x <;> first | exact Set.subset_insert .. | exact fun _ e => e
    have apart : ∀ y ∈ (U.after x).used, y ∉ U.shown := by
      cases x with
      | hold | commit => exact fun y e => e.elim (fun e => e ▸ l) (i.apart y)
      | _ => exact i.apart
    have both : Both (U.after x).used B g.lists := ⟨i.both.1, fun j y e => more (i.both.2 j y e)⟩
    have a : Abides (plainUse p) (fun o u => o.2.Sound C C' ∧ Tied o.2 u) (Book.step C C' Q x B) u := by
      unfold Book.step
      split
      · exact (follows_plain ok hC hf).act ok hC hf i.sound tied x
      · split
        · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
          exact ⟨fun _ => ⟨i.sound, tied⟩, fun _ => ⟨trivial, fun _ _ e => e ▸ ⟨i.sound.fades (.grow i.sound.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e),
            { tied with masks := { tied.masks with } }⟩⟩⟩
        · exact ⟨i.sound, tied⟩
    have b : Abides (lister p U.shown) (fun o L => Both (U.after x).used o.2 L) (Book.step C C' Q x B) g.lists := by
      unfold Book.step
      split
      · exact act_lists ok hC hf i.sound both apart x (fun _ _ e => by subst e; exact .inl rfl) fun _ _ e => by subst e; exact .inl rfl
      · split
        · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
          exact ⟨fun _ => both, fun _ => ⟨trivial, fun _ _ e => e ▸ both⟩⟩
        · exact both
    rw [Ruled.map_iff]
    exact (ruled i.coins a b link).mono fun o g ⟨c, u, ⟨d, e⟩, f⟩ => ⟨d, ⟨u, e, shown ▸ f⟩, c, shown ▸ apart, shown ▸ i.coins⟩
  · simp only [baseAct]
    split_ifs with l
    swap
    · exact i
    obtain ⟨u, tied, link⟩ := i.link
    exact ⟨trivial, fun _ => ⟨i.sound, ⟨u, tied, { link with opened := fun z e => e.elim (fun e => .inl (.inl e)) fun e => (link.opened z e).imp .inr id }⟩,
      i.both, fun z e a => a.elim (fun a => l.2.1 (a ▸ e)) (i.apart z e), fun n a => a.elim (fun a => l.2.2 n a.symm) (i.coins n)⟩⟩
  · exact i
end Keep
open Keep

theorem rules : Rules := fun p C C' Q α A ok hC hf => by
  refine (Ruled.serve (Inv C C') _ (step ok hC hf Q) A _ _ ⟨Sound.first ok hC hf, ⟨{}, ⟨rfl, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp, by simp, by simp⟩,
    rfl, coe_empty, by simp, by simp, by simp, by simp⟩, ⟨fun l => by simp [Noted], fun _ _ e => (e rfl).elim⟩, by simp, by simp⟩).mono fun r g i => ?_
  obtain ⟨u, tied, link⟩ := i.link
  refine ⟨link.tried.trans tied.committed, Set.ext fun l => (i.both.1 l).trans ⟨fun ⟨r, e, z⟩ => ?_, fun e => i.sound.complete l e.1 e.2⟩⟩
  obtain ⟨-, a, b, -⟩ := i.sound.records _ r e
  exact z ▸ ⟨a, b⟩

end RobustTables.Rate
