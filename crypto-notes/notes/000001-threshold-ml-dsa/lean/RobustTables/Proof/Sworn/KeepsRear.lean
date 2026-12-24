import RobustTables.Proof.Sworn.Plan

/-! # After the message: views stay regular, rows rest on answers, and names come with a pass -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open RobustTables.After (Hasher Wires Lates wireBy rearBy Sound Booked Went)
open MoulinTables.Wire.Ends (Steps done_next done_le)
namespace Keeping
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {τ : Type} {G : Hasher τ} {γ : Wires X} {α : Lates X} {V V' : Vault p} {W : X.Held}

/-! ## Views -/
theorem regular_base (l : Listing p) : Regular ({ list := l } : View p) := ⟨fun n => by simp [upTo, done], by simp⟩
theorem regular_next {o : Open p} {toss reply more} (h : Regular o.view) (s : Steps o reply more) (a : o.chals.length = o.view.total)
    (b : o.sent = done o.view) (c : o.view.list.positions.length ≤ 16) : Regular (Book.next o toss reply more) := by
  refine ⟨fun n => ?_, ?_⟩
  · by_cases e : n ≤ o.view.steps.length
    · have := h.1 n
      simp only [upTo, done, List.take_append_of_le_length e] at this ⊢
      exact this
    · have u : upTo (Book.next o toss reply more) n = Book.next o toss reply more := by
        simp only [upTo]
        rw [List.take_of_length_le (by simp; omega)]
      have v := h.1 o.view.steps.length
      rw [After.upTo_all] at v
      have d := done_le o.view
      have r := s.1
      rw [u, done_next, List.flatMap_append, List.length_append, v]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      omega
  · have := s.2.1
    show (Book.next o toss reply more).total ≤ 16
    rw [Book.total_next]; omega

/-- Views are regular, and each row rests on the answer of its party. -/
structure Lists (W : X.Held) : Prop where
  seen : ∀ j n o, W.seen j n = some o → Regular o.view
  rows : ∀ j d mine ψ, .row d mine ψ ∈ W.told j → Regular d.view ∧ W.answered j d.view.list.coin = some (d, ψ)
/-- A new name comes with the taking of an item. -/
def Comes (x : X.Step) (D D' : Desk X.R) : Prop := ∀ k m, D'.named k = some m →
  D.named k = some m ∨ ∃ j y named, x = .call (.hold j y) named ∧ (k = none ∨ k = some y) ∧ m = named k
theorem Comes.same {x : X.Step} {D D' : Desk X.R} (e : D'.named = D.named) : Comes x D D' := fun _ _ h => .inl (e ▸ h)

theorem seen_note {D : X.Core} (h : Booked C D) (l : ∀ j n o, D.seen j n = some o → Regular o.view) {x : Call p} {r B}
    (w : Went C D.desk.book V x r B V') (named) (j n o) (e : (D.note named B x r).1.seen j n = some o) : Regular o.view := by
  replace e : (if (D.desk.note named B x r).2.isSome ∧ listOf x = some (j, n) then B.lists j n else D.seen j n) = some o := e
  split_ifs at e with u
  swap
  · exact l j n o e
  obtain ⟨u, a⟩ := u
  have s := w.sent
  cases x with
  | list i y =>
    cases a; cases r
    · cases u
    obtain rfl := Option.some.inj (s.2.symm.trans e)
    exact regular_base _
  | step i m toss reply more =>
    cases a; cases r
    · cases u
    obtain ⟨o', chals, s₁, s₂, s₃, s₄⟩ := s
    obtain rfl := Option.some.inj (s₄.symm.trans e)
    obtain ⟨-, a₂, a₃, a₄⟩ := h.seen _ _ _ (h.lists _ _ _ s₁)
    exact regular_next (l _ _ _ (h.lists _ _ _ s₁)) s₂ a₃ a₄ a₂.short
  | _ => cases a
theorem comes_note (D : Desk X.R) (named B) (x : Call p) (r : x.Reply) : Comes (.call x named) D (D.note named B x r).1 := by
  cases x with
  | hold j y =>
    intro k m e
    simp only [Desk.note] at e
    split_ifs at e with u
    · cases z : D.named k with
      | none => rw [z] at e; exact .inr ⟨j, y, named, rfl, u.2, (Option.some.inj e).symm⟩
      | some n => rw [z] at e; exact .inl e
    · exact .inl e
  | list | step => cases r <;> exact .same rfl
  | _ => exact .same rfl
theorem show_named {D : Desk X.R} {j n i k t u} (e : u ∈ (lawWith (wireBy G γ) (Wire.move C C' Q key (.show j n i k) (D, V)) t).support) :
    u.1.2.1.named = D.named := by
  simp only [Wire.move] at e
  cases z : D.kitAt j n i with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]
  | some κ =>
    rw [z, Option.elim] at e
    obtain ⟨s, -, e⟩ := mem_lawWith_seq.1 e
    split_ifs at e
    · obtain ⟨o, -, rfl⟩ := mem_lawWith_map.1 e
      rfl
    · rw [mem_lawWith_pure.1 e]
theorem showing_more {β : Type} (l : Lists W) {j n i k} {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o W', Lists W' → ∀ t, ∀ u ∈ (lawWith (rearBy G γ α) (f o W') t).support, Lists u.1.2 ∧ u.1.2.desk = W'.desk) {t u}
    (e : u ∈ (lawWith (rearBy G γ α) (onShowing C C' Q key j n i k W V f) t).support) : Lists u.1.2.1 ∧ u.1.2.1.desk.named = W.desk.named := by
  unfold onShowing at e
  cases z : W.seen j n with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact ⟨l, rfl⟩
  | some o =>
    rw [z, Option.elim] at e
    split_ifs at e with a
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨l, rfl⟩
    obtain ⟨s, -, e⟩ := mem_lawWith_seq.1 e
    split_ifs at e
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨l, rfl⟩
    obtain ⟨y, hy, e⟩ := mem_lawWith_seq.1 e
    rw [After.law_lift] at hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 e
    obtain ⟨c, d⟩ := hf o { W with desk := y.1.2.1 } ⟨l.seen, l.rows⟩ _ w hw
    exact ⟨c, (congrArg Desk.named d).trans (show_named hy)⟩
theorem dispute_more (h : Sound C C' key γ α W V) (l : Lists W) {j n hh dl ch t u}
    (e : u ∈ (lawWith (rearBy G γ α) (step C C' Q key (.dispute j n hh dl ch) (W, V)) t).support) : Lists u.1.2.1 ∧ u.1.2.1.desk.named = W.desk.named := by
  simp only [step] at e
  cases z : W.seen j n with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact ⟨l, rfl⟩
  | some o =>
    rw [z, Option.elim] at e
    split_ifs at e with a
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨l, rfl⟩
    obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
    split_ifs at e
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨l, rfl⟩
    obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
    obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
    obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
    rw [mem_lawWith_pure.1 e]
    refine ⟨⟨l.seen, fun i d mine ψ w => ?_⟩, rfl⟩
    have coin := (h.seen j n o z).1
    by_cases c : i = j
    · subst c
      simp only [update_self] at w ⊢
      rcases w with w | w
      · cases w
        exact ⟨l.seen _ _ _ z, by rw [coin, update_self]⟩
      · obtain ⟨b, d⟩ := l.rows _ _ _ _ w
        refine ⟨b, (update_of_ne (fun y => ?_) ..).trans d⟩
        rw [y, a.2.1] at d
        cases d
    · simp only [update_of_ne c] at w ⊢
      exact l.rows _ _ _ _ w
/-- Each move after the message. -/
theorem step_more (h : Sound C C' key γ α W V) (l : Lists W) (x : X.Step) {t u}
    (e : u ∈ (lawWith (rearBy G γ α) (step C C' Q key x (W, V)) t).support) : Lists u.1.2.1 ∧ Comes x W.desk u.1.2.1.desk := by
  have same : Lists W ∧ Comes x W.desk W.desk := ⟨l, .same rfl⟩
  cases x with
  | hash | ask | masks | probe | judge => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact same
  | pads _ z =>
    simp only [step] at e
    split_ifs at e
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact same
    · rw [mem_lawWith_pure.1 e]; exact same
  | call x named =>
    simp only [step] at e
    split_ifs at e
    swap
    · rw [mem_lawWith_pure.1 e]; exact same
    obtain ⟨o, ho, e⟩ := mem_lawWith_seq.1 e
    rw [After.law_lift] at ho
    have b := seen_note h.toBooked l.seen (Pairs.went_booked (Pairs.booked_kits h.toBooked) ho) named
    have c := comes_note W.desk named o.1.1.2 x o.1.1.1
    split at e
    · obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
      rw [mem_lawWith_pure.1 e]; exact ⟨⟨b, l.rows⟩, c⟩
    · rw [mem_lawWith_pure.1 e]; exact ⟨⟨b, l.rows⟩, c⟩
  | «show» j n i k =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 e
    rw [After.law_lift] at hy
    exact ⟨⟨l.seen, l.rows⟩, .same (show_named hy)⟩
  | dispute j n hh dl ch => exact (dispute_more h l e).imp_right .same
  | sign j n i =>
    rw [mem_lawWith_pure.1 e]
    cases z : W.answered j n with
    | none => exact same
    | some a =>
      simp only [Option.elim]
      split_ifs with c
      exacts [⟨⟨l.seen, l.rows⟩, same.2⟩, same]
  | pair j i d ψ ψ' =>
    simp only [step] at e
    split_ifs at e with c
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e
      exact ⟨⟨l.seen, l.rows⟩, same.2⟩
    · rw [mem_lawWith_pure.1 e]; exact same
  | lanes j n i k s =>
    rw [step] at e
    refine (showing_more l (fun o W' l' t u e => ?_) e).imp_right .same
    obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
    rw [mem_lawWith_pure.1 e]
    refine ⟨⟨l'.seen, fun g d mine ψ w => l'.rows g d mine ψ ?_⟩, rfl⟩
    by_cases c : g = j
    · subst c
      simp only [update_self] at w
      exact w.resolve_left nofun
    · simpa only [update_of_ne c] using w
  | places j n i k =>
    rw [step] at e
    refine (showing_more l (fun o W' l' t u e => ?_) e).imp_right .same
    rw [mem_lawWith_pure.1 e]; exact ⟨l', rfl⟩
  | dismiss j n => rw [mem_lawWith_pure.1 e]; exact ⟨⟨l.seen, l.rows⟩, same.2⟩
end Keeping

end RobustTables.Sworn
