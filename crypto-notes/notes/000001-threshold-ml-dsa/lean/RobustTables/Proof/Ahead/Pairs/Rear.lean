import RobustTables.Proof.Ahead.Pairs.Went
import RobustTables.Proof.Ahead.Pairs.Terms

/-! # Each move after the message keeps the invariant -/
noncomputable section
namespace RobustTables.Pairs
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm After
open MoulinTables.Wire.Ends (Names Steps done_next done_le leave_marks)
variable {p : Profile} {X : Firm p} {C C' F : Finset p.Party} {Q : ℕ} {key : Key} {τ : Type} {G : Hasher τ} {γ : Wires X} {α : Lates X}
  {V V' : Vault p} {x : Call p} {r : x.Reply} {B : Book p}

/-! ## The public record -/
theorem booked_kits {W : X.Core} (h : Booked C W) (j n o) (e : W.desk.book.lists j n = some o) (y) (hy : y ∈ o.view.list.items) :
    W.desk.book.mark j y ≠ none := (h.seen j n o (h.lists j n o e)).2.1.marked y (.inr hy)
theorem grows_vault {D D' : Desk X.R} (t : Grows D V D' V') : Grows D V D' V :=
  ⟨t.key, t.named, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, t.made, t.marks⟩
theorem grows_trans {D D' D'' : Desk X.R} {V'' : Vault p} (a : Grows D V D' V') (b : Grows D' V' D'' V'') : Grows D V D'' V'' :=
  ⟨fun e => (b.key ((a.key e).trans_ne e)).trans (a.key e), fun k e => (b.named k ((a.named k e).trans_ne e)).trans (a.named k e),
    fun y e => (b.nonces y (a.made e)).trans (a.nonces y e), fun y e => (b.kits y (a.made e)).trans (a.kits y e),
    fun y e => (b.coins y (a.made e)).trans (a.coins y e), a.made.trans b.made, fun j y e => b.marks j y (a.marks j y e)⟩
/-- Old names stay, and a new mark comes with its names. -/
theorem went_desk {D D' : Desk X.R} (k : Marked C D) (w : Went C D.book V x r D'.book V') (hn : ∀ y, D.named y ≠ none → D'.named y = D.named y)
    (hh : ∀ j y, x = .hold j y → D'.book.mark j y ≠ none → D'.named (some y) ≠ none ∧ D'.named none ≠ none) : Grows D V D' V' ∧ Marked C D' := by
  refine ⟨⟨w.key, hn, w.nonces, w.kits, w.coins, w.made, w.marks⟩, fun j y e => ?_⟩
  rcases w.fresh j y e with a | ⟨a, b, c, d⟩
  · obtain ⟨b, c, d, u, z⟩ := k j y a
    exact ⟨b, w.made c, by rwa [hn _ d], by rwa [hn _ u], by rwa [w.key z]⟩
  · exact ⟨b, w.made c, (hh j y a e).1, (hh j y a e).2, by rwa [w.key d]⟩
/-- A step of the book that takes no item and has nobody send. -/
theorem booked_quiet {W : X.Core} (h : Booked C W) (w : Went C W.desk.book V x r B V') (hs : ¬ After.Sends x r) (hx : ∀ j y, x ≠ .hold j y) (S) :
    Booked C ⟨{ W.desk with book := B, committed := S }, W.seen⟩ ∧ Grows W.desk V { W.desk with book := B, committed := S } V' := by
  obtain ⟨t, k⟩ := went_desk (D' := { W.desk with book := B, committed := S }) h.marks w (fun _ _ => rfl) fun j y e => (hx j y e).elim
  exact ⟨⟨k, fun j n o e => h.lists j n o ((w.lists j n o e).resolve_right fun a => hs a.2),
    fun j n o e => (h.seen j n o e).imp_right (And.imp_left (stands_grow t))⟩, t⟩
theorem note_book (D : Desk X.R) (named B) (x : Call p) (r : x.Reply) : (D.note named B x r).1.book = B := by
  cases x <;> first | rfl | (cases r <;> rfl)
/-- The record after a call. -/
theorem booked_note {W : X.Core} (h : Booked C W) (w : Went C W.desk.book V x r B V') (named) :
    Booked C (W.note named B x r).1 ∧ Grows W.desk V (W.note named B x r).1.desk V' := by
  have b := note_book W.desk named B x r
  obtain ⟨t, k⟩ := went_desk (D' := (W.desk.note named B x r).1) h.marks (b.symm ▸ w) (fun y e => by
    cases x with
    | hold j z =>
      obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e
      simp [Desk.note, e]
    | list | step => cases r <;> rfl
    | _ => rfl) (by
    rintro j y rfl e
    have e : B.mark j y ≠ none := e
    exact ⟨by simp [Desk.note, e], by simp [Desk.note, e]⟩)
  refine ⟨⟨k, fun j n o e => ?_, fun j n o e => ?_⟩, t⟩
  · replace e : B.lists j n = some o := b ▸ e
    show (if _ then B.lists j n else W.seen j n) = some o
    split_ifs with u
    · exact e
    · refine h.lists j n o ((w.lists j n o e).resolve_right fun a => u ⟨?_, a.1⟩)
      obtain ⟨a, c⟩ := a
      cases x with
      | list => cases r; exacts [c.elim, rfl]
      | step i m =>
        cases a; cases r
        · exact c.elim
        · simp [Desk.note, e]
      | _ => cases a
  · replace e : (if (W.desk.note named B x r).2.isSome ∧ listOf x = some (j, n) then B.lists j n else W.seen j n) = some o := e
    split_ifs at e with u
    swap
    · exact (h.seen j n o e).imp_right (And.imp_left (stands_grow t))
    obtain ⟨u, a⟩ := u
    have s := w.sent
    cases x with
    | list i l =>
      cases a; cases r
      · cases u
      obtain rfl := Option.some.inj (s.2.symm.trans e)
      refine ⟨rfl, ⟨s.1.signs, fun y z => t.marks _ _ ?_, Nat.zero_le _, s.1.valid.2.2.2.1⟩, rfl, rfl⟩
      rcases z with rfl | z
      exacts [by simp [s.1.coin], by simp [s.1.items y z]]
    | step i m toss reply more =>
      cases a; cases r
      · cases u
      obtain ⟨o', chals, s₁, s₂, s₃, s₄⟩ := s
      obtain rfl := Option.some.inj (s₄.symm.trans e)
      obtain ⟨a₁, a₂, a₃, -⟩ := h.seen _ _ _ (h.lists _ _ _ s₁)
      have := s₂.2.1
      refine ⟨a₁, ⟨a₂.signs, (stands_grow t a₂).marked, ?_, a₂.short⟩, ?_, a₃.trans (done_next ..).symm⟩
      · show (Book.next o' toss reply more).total ≤ o'.view.list.positions.length
        rw [Book.total_next]; omega
      · show (o'.chals ++ chals).length = (Book.next o' toss reply more).total
        rw [Book.total_next, List.length_append]; omega
    | _ => cases a
/-- The record after a showing. -/
theorem booked_show {W : X.Core} (h : Booked C W) {j n i k t u} (e : u ∈ (lawWith (wireBy G γ) (Wire.move C C' Q key (.show j n i k) (W.desk, V)) t).support) :
    Booked C ⟨u.1.2.1, W.seen⟩ ∧ Grows W.desk V u.1.2.1 V := by
  simp only [Wire.move] at e
  cases z : W.desk.kitAt j n i with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact ⟨h, grows_refl ..⟩
  | some κ =>
    rw [z, Option.elim] at e
    obtain ⟨s, -, e⟩ := mem_lawWith_seq.1 e
    split_ifs at e
    · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 e
      exact (booked_quiet h (went_booked (booked_kits h) ho) id nofun _).imp_right grows_vault
    · rw [mem_lawWith_pure.1 e]; exact ⟨h, grows_refl ..⟩

/-! ## The record after the message -/
variable {W : X.Held}
theorem sound_core (h : Sound C C' key γ α W V) {D : X.Core} (b : Booked C D) (t : Grows W.desk V D.desk V') (H) :
    Sound C C' key γ α { W with toCore := D, holds := H } V' :=
  ⟨b, h.answered, h.signed, h.opened, fun j c e => holds_stay γ α t h.marks (h.told j c e).1 (h.told j c e).2⟩
theorem sound_tell (h : Sound C C' key γ α W V) {j c} (a : About W.desk j c) (b : Holds C' key γ α W.desk V j c) :
    Sound C C' key γ α { W with told := update W.told j (insert c (W.told j)) } V := by
  refine ⟨h.toBooked, h.answered, h.signed, h.opened, fun l z e => ?_⟩
  by_cases u : l = j
  · subst u
    simp only [update_self] at e
    rcases e with rfl | e
    exacts [⟨a, b⟩, h.told l z e]
  · simp only [update_of_ne u] at e; exact h.told l z e
theorem bodyView_list (v : View p) (i : ℕ) : (bodyView v i).list = v.list := by
  unfold bodyView
  cases e : List.find? _ _ with
  | none => rfl
  | some u => obtain ⟨n, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some e); rfl
/-- A move on a true showing keeps the invariant if its last part does. -/
theorem showing_keeps {β : Type} (h : Sound C C' key γ α W V) {j n i k} {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o W', Sound C C' key γ α W' V → W'.seen j n = some o → i.val < o.sent → ∀ t, ∀ u ∈ (lawWith (rearBy G γ α) (f o W') t).support,
      Sound C C' key γ α u.1.2 V ∧ u.1.2.desk = W'.desk) {t u}
    (e : u ∈ (lawWith (rearBy G γ α) (onShowing C C' Q key j n i k W V f) t).support) :
    Sound C C' key γ α u.1.2.1 u.1.2.2 ∧ Grows W.desk V u.1.2.1.desk u.1.2.2 := by
  unfold onShowing at e
  cases z : W.seen j n with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact ⟨h, grows_refl ..⟩
  | some o =>
    rw [z, Option.elim] at e
    split_ifs at e with a
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨h, grows_refl ..⟩
    obtain ⟨s, -, e⟩ := mem_lawWith_seq.1 e
    split_ifs at e
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨h, grows_refl ..⟩
    obtain ⟨y, hy, e⟩ := mem_lawWith_seq.1 e
    rw [law_lift] at hy
    obtain ⟨b, g⟩ := booked_show h.toBooked hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 e
    obtain ⟨c, d⟩ := hf o _ (sound_core h b g W.holds) z a.2 _ w hw
    exact ⟨c, d ▸ g⟩

theorem dispute_keeps (h : Sound C C' key γ α W V) {j n hh dl ch t u} (e : u ∈ (lawWith (rearBy G γ α) (step C C' Q key (.dispute j n hh dl ch) (W, V)) t).support) :
    Sound C C' key γ α u.1.2.1 u.1.2.2 ∧ Grows W.desk V u.1.2.1.desk u.1.2.2 := by
  have same := And.intro h (grows_refl W.desk V)
  simp only [step] at e
  cases z : W.seen j n with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact same
  | some o =>
    rw [z, Option.elim] at e
    split_ifs at e with a
    swap
    · rw [mem_lawWith_pure.1 e]; exact same
    rw [gives_seq (gives_secrets G γ α _)] at e
    split_ifs at e
    swap
    · rw [mem_lawWith_pure.1 e]; exact same
    rw [gives_seq (gives_asked G γ α _), gives_seq (gives_masks G γ α _), gives_seq (gives_pair G γ α _ _)] at e
    rw [mem_lawWith_pure.1 e]
    obtain ⟨b, g⟩ := booked_quiet h.toBooked (went_left (C := C) (x := .close j n) (r := ()) j n (fun _ => False) (.refl V) trivial) id nofun W.desk.committed
    have st := (h.seen j n o z).2.1
    have row := holds_stay (C' := C') (key := key) γ α g h.marks (c := .row ⟨o.view, o.chals, hh, dl⟩ _ _) st (row_zero (j := j) ⟨o.view, o.chals, hh, dl⟩ _ _ (fun l => padSum C γ α o.view s(j, l)) _)
    have k := sound_tell (sound_core h b g W.holds) row.1 row.2
    refine ⟨⟨k.toBooked, fun l m d ψ w => ?_, k.signed, k.opened, k.told⟩, g⟩
    by_cases u : l = j ∧ m = n
    · obtain ⟨rfl, rfl⟩ := u
      simp only [update_self, Option.some.injEq, Prod.mk.injEq] at w
      obtain ⟨rfl, rfl⟩ := w
      exact fun i hi => if_pos hi
    · refine h.answered l m d ψ (.trans ?_ w)
      by_cases c : l = j
      · subst c; simp only [update_self, update_of_ne fun y => u ⟨rfl, y⟩]
      · simp only [update_of_ne c]
theorem lanes_keeps (h : Sound C C' key γ α W V) {j n i k s t u} (e : u ∈ (lawWith (rearBy G γ α) (step C C' Q key (.lanes j n i k s) (W, V)) t).support) :
    Sound C C' key γ α u.1.2.1 u.1.2.2 ∧ Grows W.desk V u.1.2.1.desk u.1.2.2 := by
  rw [step] at e
  refine showing_keeps h ?_ e
  intro o W' h' z a t u e
  rw [gives_seq (gives_asked G γ α _)] at e
  rw [mem_lawWith_pure.1 e]
  obtain ⟨-, st, -, c⟩ := h'.seen j n o z
  refine ⟨sound_tell (j := j) (c := .lanes (bodyView o.view i) i (o.chals.getD i 0) s _) h' ?_ rfl, rfl⟩
  have : i.val < o.view.list.positions.length := (c ▸ a).trans_le ((done_le _).trans st.total)
  show W'.desk.book.mark j (.attempt (position (bodyView o.view i) i).attempt) ≠ none
  rw [Ends.position_list (bodyView_list ..)]
  exact st.marked _ (Ends.Real.names_at this).1
/-- Each move after the message keeps the invariant, and what stood keeps its value. -/
theorem step_keeps (h : Sound C C' key γ α W V) (x : X.Step) {t u} (e : u ∈ (lawWith (rearBy G γ α) (step C C' Q key x (W, V)) t).support) :
    Sound C C' key γ α u.1.2.1 u.1.2.2 ∧ Grows W.desk V u.1.2.1.desk u.1.2.2 := by
  have same := And.intro h (grows_refl W.desk V)
  cases x with
  | hash | ask | masks | probe | judge => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact same
  | pads l z =>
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
    rw [law_lift] at ho
    obtain ⟨b, g⟩ := booked_note h.toBooked (went_booked (booked_kits h.toBooked) ho) named
    split at e
    · obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
      rw [mem_lawWith_pure.1 e]; exact ⟨sound_core h b g _, g⟩
    · rw [mem_lawWith_pure.1 e]; exact ⟨sound_core h b g _, g⟩
  | «show» j n i k =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 e
    rw [law_lift] at hy
    obtain ⟨b, g⟩ := booked_show h.toBooked hy
    exact ⟨sound_core h b g _, g⟩
  | dispute j n hh dl ch => exact dispute_keeps h e
  | sign j n l =>
    rw [mem_lawWith_pure.1 e]
    cases z : W.answered j n with
    | none => exact same
    | some a =>
      simp only [Option.elim]
      split_ifs with c
      swap
      · exact same
      refine ⟨⟨h.toBooked, h.answered, fun i m d ψ w => ?_, h.opened, h.told⟩, same.2⟩
      rcases w with w | w
      · cases w; exact h.answered j n _ _ z l c.2
      · exact h.signed i m d ψ w
  | pair j l d ψ ψ' =>
    simp only [step] at e
    split_ifs at e with c
    swap
    · rw [mem_lawWith_pure.1 e]; exact same
    obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e
    refine ⟨⟨h.toBooked, h.answered, h.signed, fun y w => ?_, h.told⟩, same.2⟩
    rcases w with rfl | w
    swap
    · exact h.opened y w
    rcases c.2.2.1 with a | a
    · exact ⟨j, Sym2.mem_mk_left .., a⟩
    rcases c.2.2.2 with b | b
    · exact ⟨l, Sym2.mem_mk_right .., b⟩
    exact (c.2.1 (by rw [h.signed _ _ _ _ a, h.signed _ _ _ _ b, Sym2.eq_swap])).elim
  | lanes j n i k s => exact lanes_keeps h e
  | places j n i k =>
    rw [step] at e
    refine showing_keeps h ?_ e
    intro o W' h' z a t u e
    rw [mem_lawWith_pure.1 e]; exact ⟨h', rfl⟩
  | dismiss j n => rw [mem_lawWith_pure.1 e]; exact ⟨sound_core h h.toBooked same.2 _, same.2⟩
/-- The change of the desk at Commit keeps the invariant. -/
theorem commit_keeps (h : Sound C C' key γ α W V) {a split t o} (S) (e : o ∈ (lawWith (wireBy G γ) (booked C Q key F (.commit a split) (W.desk, V)) t).support) :
    Sound C C' key γ α { W with desk := { W.desk with book := o.1.1.2, committed := S } } V ∧
      Grows W.desk V { W.desk with book := o.1.1.2, committed := S } V := by
  obtain ⟨b, g⟩ := booked_quiet h.toBooked (went_booked (booked_kits h.toBooked) e) id nofun S
  exact ⟨sound_core h b (grows_vault g) _, grows_vault g⟩
theorem sound_first : Sound C C' key γ α {} {} := ⟨⟨fun _ _ e => (e rfl).elim, nofun, nofun⟩, nofun, nofun, nofun, nofun⟩

theorem outcomes : Outcomes := fun _ _ _ _ _ _ _ _ _ _ _ _ kits _ e => went_booked kits e
theorem keeps : Keeps := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨sound_first, fun _ _ h => ⟨fun x _ _ e => (step_keeps h x e).1, fun _ _ _ S _ e => (commit_keeps h S e).1⟩⟩

end RobustTables.Pairs
