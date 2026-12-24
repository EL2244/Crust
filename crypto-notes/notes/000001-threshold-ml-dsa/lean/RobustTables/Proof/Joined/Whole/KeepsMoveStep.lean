import RobustTables.Proof.Joined.Whole.KeepsMoveRear

/-! # A move after the message, on the points of the party that acts -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.After (Hasher Lates Holds About Went wireBy rearBy)
open MoulinTables.Wire.Ends (Names Steps done_next done_le leave_marks)
namespace Rearing
variable {key : Key} {a : All Y.firm} {W : Y.firm.Held} {m : p.Party → Mine F} {P : p.Party → Item → Prop} {S : Finset p.Party} {Q : ℕ} {τ : Type} {G : Hasher τ}
  {V : Vault p} {key' : Key} {T : Toss × Listing p × ℕ → Option Plus}

/-- A statement that holds on the desk of the step holds on the own points of its party. -/
theorem holds_own {D : Desk F.R} {j} {c : Y.firm.Aft} (own : D.named = fun y => some (m j y)) (k : W.desk.book.key = D.book.key)
    (h : Holds {j} key' (wiresOf a) (latesOf a) D { shifts := T } j c) : Holds {j} key' (wiresOf a) (latesOf a) (deskOf W (m j)) {} j c := by
  rw [holds_desk (X := Y.firm) (D := D) (D' := deskOf W (m j)) own.symm k]
  have v : values (R := F.R) key' ({ shifts := T } : Vault p) = values key' {} := rfl
  have n : ({ shifts := T } : Vault p).nonces = ({} : Vault p).nonces := rfl
  cases c with
  | lanes => simpa only [Holds, placesAt, n] using h
  | row => simpa only [Holds, v] using h
/-- A move on a true showing keeps the record sound if its last part does. -/
theorem rear_showing {β : Type} (h : Rear C key a W m) {j n i k} {f : Open p → Y.firm.Held → Y.firm.Rear (β × Y.firm.Held)}
    (hf : ∀ o W', Rear C key a W' m → W'.desk.named = W.desk.named → W'.seen j n = some o → i.val < o.sent →
      ∀ t, ∀ u ∈ (lawWith (rearBy G (wiresOf a) (latesOf a)) (f o W') t).support, Rear C key a u.1.2 m ∧ u.1.2.desk = W'.desk) {t u}
    (e : u ∈ (lawWith (rearBy G (wiresOf a) (latesOf a)) (onShowing C S Q key' j n i k W V f) t).support) :
    Rear C key a u.1.2.1 m ∧ Along P W.desk.book u.1.2.1.desk.book := by
  unfold onShowing at e
  cases z : W.seen j n with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact ⟨h, .refl ..⟩
  | some o =>
    rw [z, Option.elim] at e
    split_ifs at e with c
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨h, .refl ..⟩
    obtain ⟨s, -, e⟩ := mem_lawWith_seq.1 e
    split_ifs at e
    swap
    · rw [mem_lawWith_pure.1 e]; exact ⟨h, .refl ..⟩
    obtain ⟨y, hy, e⟩ := mem_lawWith_seq.1 e
    rw [After.law_lift] at hy
    obtain ⟨b, g⟩ := rear_show (P := P) h hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 e
    obtain ⟨c', d⟩ := hf o _ b (Sworn.Keeping.show_named (X := Y.firm) hy) z c.2 _ w hw
    exact ⟨c', d ▸ g⟩
theorem rear_dispute (h : Rear C key a W m) {j n hh dl ch t u} (own : W.desk.named = fun y => some (m j y))
    (e : u ∈ (lawWith (rearBy G (wiresOf a) (latesOf a)) (step C {j} Q (key.1, 0) (.dispute j n hh dl ch) (W, { shifts := T })) t).support) :
    Rear C key a u.1.2.1 m ∧ Along P W.desk.book u.1.2.1.desk.book := by
  have same := And.intro h (Along.refl P W.desk.book)
  simp only [step] at e
  cases z : W.seen j n with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact same
  | some o =>
    rw [z, Option.elim] at e
    split_ifs at e with c
    swap
    · rw [mem_lawWith_pure.1 e]; exact same
    rw [Pairs.gives_seq (Pairs.gives_secrets G _ _ _)] at e
    split_ifs at e
    swap
    · rw [mem_lawWith_pure.1 e]; exact same
    rw [Pairs.gives_seq (Pairs.gives_asked G _ _ _), Pairs.gives_seq (Pairs.gives_masks G _ _ _), Pairs.gives_seq (Pairs.gives_pair G _ _ _ _)] at e
    rw [mem_lawWith_pure.1 e]
    have al : Along P W.desk.book (W.desk.book.leave j n fun _ => False) :=
      ⟨rfl, rfl, fun l y => (leave_marks _ _ _ _ l y).2, fun l y d => .inl ((leave_marks _ _ _ _ l y).1 d)⟩
    have k := rear_quiet (D := { W.desk with book := W.desk.book.leave j n fun _ => False }) h
      (Pairs.went_left (C := C) (x := .close j n) (r := ()) j n (fun _ => False) (.refl ({} : Vault p)) trivial) al id W.holds
    obtain ⟨coin, st, -, -, reg⟩ := h.seen j n o z
    have row := Pairs.row_zero (j := j) ⟨o.view, o.chals, hh, dl⟩ (latesOf a (.inl (.weights ⟨o.view, o.chals, hh, dl⟩)))
      (terms {j} W.desk (values (key.1, 0) { shifts := T }) (After.secs (wiresOf a) o.view) o.view o.chals j) (fun l => After.padSum C (wiresOf a) (latesOf a) o.view s(j, l))
      (latesOf a (.inr ⟨o.view, o.chals, hh, dl⟩))
    refine ⟨⟨k.marks, k.lists, k.seen, fun l n' d ψ w => ?_, rear_tell k (c := .row ⟨o.view, o.chals, hh, dl⟩ _ _) (stands_along al st)
      (holds_own (D := W.desk) (T := T) own rfl row), fun i d mine ψ w => ?_⟩, al⟩
    · by_cases u : l = j ∧ n' = n
      · obtain ⟨rfl, rfl⟩ := u
        simp only [update_self, Option.some.injEq, Prod.mk.injEq] at w
        obtain ⟨rfl, rfl⟩ := w
        exact fun i hi => if_pos hi
      · refine h.answered l n' d ψ (.trans ?_ w)
        by_cases c : l = j
        · subst c; simp only [update_self, update_of_ne fun y => u ⟨rfl, y⟩]
        · simp only [update_of_ne c]
    · by_cases d' : i = j
      · subst d'
        simp only [update_self] at w ⊢
        rcases w with w | w
        · cases w
          exact ⟨reg, by rw [coin, update_self]⟩
        · obtain ⟨b, d⟩ := h.rows _ _ _ _ w
          refine ⟨b, (update_of_ne (fun y => ?_) ..).trans d⟩
          rw [y, c.2.1] at d
          cases d
      · simp only [update_of_ne d'] at w ⊢
        exact h.rows _ _ _ _ w
theorem rear_lanes (h : Rear C key a W m) {j n i k s t u} (own : W.desk.named = fun y => some (m j y))
    (e : u ∈ (lawWith (rearBy G (wiresOf a) (latesOf a)) (step C {j} Q (key.1, 0) (.lanes j n i k s) (W, { shifts := T })) t).support) :
    Rear C key a u.1.2.1 m ∧ Along P W.desk.book u.1.2.1.desk.book := by
  rw [step] at e
  refine rear_showing h ?_ e
  intro o W' h' nm z c t u e
  rw [Pairs.gives_seq (Pairs.gives_asked G _ _ _)] at e
  rw [mem_lawWith_pure.1 e]
  obtain ⟨-, st, -, d, -⟩ := h'.seen j n o z
  refine ⟨⟨h'.marks, h'.lists, h'.seen, h'.answered, rear_tell h' (c := .lanes (bodyView o.view i) i (o.chals.getD i 0) s _) ?_
    (holds_own (D := W'.desk) (T := T) (nm.trans own) rfl (Eq.refl _)), fun g d mine ψ w => h'.rows g d mine ψ ?_⟩, rfl⟩
  · have : i.val < o.view.list.positions.length := (d ▸ c).trans_le ((done_le _).trans st.total)
    show W'.desk.book.mark j (.attempt (position (bodyView o.view i) i).attempt) ≠ none
    rw [Ends.position_list (Pairs.bodyView_list ..)]
    exact st.marked _ (Ends.Real.names_at this).1
  · by_cases c : g = j
    · subst c
      simp only [update_self] at w
      exact w.resolve_left nofun
    · simpa only [update_of_ne c] using w
/-- Each move after the message but the call for the key keeps the record sound, if the desk names the points of the party that acts. -/
theorem rear_step (h : Rear C key a W m) (x : Y.firm.Step) (hx : ∀ n, x ≠ .call .key n) (own : ∀ j, actor x = some j → W.desk.named = fun y => some (m j y)) {t u}
    (e : u ∈ (lawWith (rearBy G (wiresOf a) (latesOf a)) (step C (actor x).toFinset Q (key.1, 0) x (W, { shifts := T })) t).support) :
    Rear C key a u.1.2.1 m ∧ Along (fun j y => ∃ n, x = .call (.hold j y) n) W.desk.book u.1.2.1.desk.book := by
  have same := And.intro h (Along.refl (fun j y => ∃ n, x = .call (.hold j y) n) W.desk.book)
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
    rw [After.law_lift] at ho
    obtain ⟨w, al⟩ := along_booked (fun c => hx named (c ▸ rfl)) (rear_kits h) ho
    have b : (W.toCore.note named o.1.1.2 x o.1.1.1).1.desk.book = o.1.1.2 := Pairs.note_book (X := Y.firm) W.desk named _ x _
    have al' : Along (fun j y => ∃ n, Step.call (X := Y.firm) x named = .call (.hold j y) n) W.desk.book (W.toCore.note named o.1.1.2 x o.1.1.1).1.desk.book :=
      by rw [b]; exact ⟨al.key, al.keyed, al.marks, fun j y c => (al.fresh j y c).imp_right fun ⟨d, d'⟩ => ⟨⟨named, d ▸ rfl⟩, d'⟩⟩
    split at e
    · obtain ⟨_, -, e⟩ := mem_lawWith_seq.1 e
      rw [mem_lawWith_pure.1 e]; exact ⟨rear_note h w al named _, al'⟩
    · rw [mem_lawWith_pure.1 e]; exact ⟨rear_note h w al named _, al'⟩
  | «show» j n i k =>
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 e
    rw [After.law_lift] at hy
    exact rear_show h hy
  | dispute j n hh dl ch => exact rear_dispute h (own j rfl) e
  | sign j n l =>
    rw [mem_lawWith_pure.1 e]
    cases z : W.answered j n with
    | none => exact same
    | some y =>
      simp only [Option.elim]
      split_ifs
      exacts [⟨⟨h.marks, h.lists, h.seen, h.answered, h.told, h.rows⟩, .refl ..⟩, ⟨h, .refl ..⟩]
  | pair j l d ψ ψ' =>
    simp only [step] at e
    split_ifs at e
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e
      exact ⟨⟨h.marks, h.lists, h.seen, h.answered, h.told, h.rows⟩, same.2⟩
    · rw [mem_lawWith_pure.1 e]; exact same
  | lanes j n i k s => exact rear_lanes h (own j rfl) e
  | places j n i k =>
    rw [step] at e
    refine rear_showing h ?_ e
    intro o W' h' _ _ _ t u e
    rw [mem_lawWith_pure.1 e]; exact ⟨h', rfl⟩
  | dismiss j n => rw [mem_lawWith_pure.1 e]; exact ⟨⟨h.marks, h.lists, h.seen, h.answered, h.told, h.rows⟩, same.2⟩
/-- The names on the desk are not read. -/
theorem rear_named (h : Rear C key a W m) (n) : Rear C key a { W with desk := { W.desk with named := n } } m :=
  rear_core (P := fun _ _ => False) (D := ⟨{ W.desk with named := n }, W.seen⟩) h (.refl ..) h.lists (fun _ _ _ => .inl) W.holds
end Rearing

end RobustTables.Whole.Knit.Hop
