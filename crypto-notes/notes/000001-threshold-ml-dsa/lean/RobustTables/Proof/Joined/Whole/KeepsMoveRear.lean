import RobustTables.Proof.Joined.Whole.RearStays
import RobustTables.Proof.Sworn.KeepsRear

/-! # Each move after the message keeps the record sound on own points -/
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
open MoulinTables.Wire.Ends (Names Steps done_next done_le)
namespace Rearing

/-! ## The book -/
section Books
variable {S : Finset p.Party} {Q : ℕ} {x : MoulinTables.Call p} {B : Book p}
/-- No call but that for the key changes the key. -/
theorem step_key {σ : Type} {H : (z : Bytes ⊕ Ask p) → σ → PMF (Two (fun _ => Out) Ask.Reply z × σ)} (hx : x ≠ .key) {V o}
    (e : o ∈ (lawWith H (Book.step C S Q x B) V).support) : o.1.2.key = B.key ∧ o.1.2.keyed = B.keyed := by
  unfold Book.step at e
  cases hB : B.key with
  | none =>
    rw [hB] at e
    cases x with
    | key => exact (hx rfl).elim
    | _ => rw [mem_lawWith_pure.1 e]; exact ⟨hB, rfl⟩
  | some k =>
    rw [hB] at e
    rw [← hB]
    cases x with
    | key => exact (hx rfl).elim
    | plus => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact ⟨rfl, rfl⟩
    | nonce | kit | coin =>
      simp only [Book.act] at e
      split_ifs at e
      · rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact ⟨rfl, rfl⟩
    | commit =>
      simp only [Book.act] at e
      split_ifs at e
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact ⟨rfl, rfl⟩
      · rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
    | hold | take => rw [mem_lawWith_pure.1 e]; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    | list =>
      simp only [Book.act] at e
      split_ifs at e
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact ⟨rfl, rfl⟩
      all_goals rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
    | step j n toss reply more =>
      simp only [Book.act] at e
      cases ho : B.lists j n with
      | none => rw [ho] at e; rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
      | some s =>
        rw [ho, Option.elim] at e
        by_cases u : Steps s reply more
        swap
        · erw [if_neg u] at e; rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
        erw [if_pos u] at e
        obtain ⟨t, -, e⟩ := mem_lawWith_seq.1 e
        by_cases hn : none ∈ t.1
        · rw [if_pos hn] at e; rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
        rw [if_neg hn] at e
        have rc (f m) : ((B.setMarks j f).send j n m).records n = B.records n := rfl
        rw [rc] at e
        cases hr : B.records n with
        | none => rw [hr] at e; rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
        | some r =>
          rw [hr, Option.elim] at e
          by_cases w : (B.stepped j n s toss reply more (t.1.filterMap id)).Agreed C (Book.next s toss reply more)
          · erw [if_pos w] at e
            obtain ⟨d, -, e⟩ := mem_lawWith_seq.1 e
            rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
          · erw [if_neg w] at e
            rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
    | ask n =>
      simp only [Book.act] at e
      cases hr : B.records n with
      | none => rw [hr] at e; rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
      | some r =>
        rw [hr, Option.elim] at e
        split at e
        · split_ifs at e
          · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 e; exact ⟨rfl, rfl⟩
          · rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
        · rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
    | reclaim =>
      rw [mem_lawWith_pure.1 e]; dsimp only
      split
      · split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | close | restart => rw [mem_lawWith_pure.1 e]; exact ⟨rfl, rfl⟩
    | spend => rw [mem_lawWith_pure.1 e]; dsimp only; split <;> exact ⟨rfl, rfl⟩
/-- The key stays, marks stay, and a new mark comes with the call that P names. -/
structure Along (P : p.Party → Item → Prop) (B B' : Book p) : Prop where
  key : B'.key = B.key
  keyed : B'.keyed = B.keyed
  marks : ∀ j y, B.mark j y ≠ none → B'.mark j y ≠ none
  fresh : ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none ∨ P j y ∧ B.key ≠ none
theorem Along.refl (P) (B : Book p) : Along P B B := ⟨rfl, rfl, fun _ _ => id, fun _ _ => .inl⟩
theorem along_booked {R : Rings p} {τ : Type} {H : (z : Bytes ⊕ Wire.Table R) → τ → PMF (Two (fun _ => Out) Table.Val z × τ)} {D : Desk R} {V : Vault p} {t : τ} {key : Key}
    (hx : x ≠ .key) (kits : ∀ j n o, D.book.lists j n = some o → ∀ y ∈ o.view.list.items, D.book.mark j y ≠ none) {o}
    (e : o ∈ (lawWith H (booked C Q key S x (D, V)) t).support) :
    Went C D.book V x o.1.1.1 o.1.1.2 o.1.2 ∧ Along (fun j y => x = .hold j y) D.book o.1.1.2 := by
  have w := Pairs.went_booked kits e
  rw [booked, lawWith_serve] at e
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 e
  obtain ⟨a, b⟩ := step_key hx hu
  exact ⟨w, a, b, w.marks, fun j y c => (w.fresh j y c).imp_right fun d => ⟨d.1, d.2.2.2⟩⟩
end Books

/-! ## The record -/
variable {key : Key} {a : All Y.firm} {W : Y.firm.Held} {m : p.Party → Mine F} {P : p.Party → Item → Prop} {S : Finset p.Party} {Q : ℕ} {τ : Type} {G : Hasher τ}
  {V V' : Vault p} {key' : Key}
theorem stands_along {D D' : Desk F.R} (h : Along P D.book D'.book) {j v} (s : After.Stands (X := Y.firm) D j v) : After.Stands (X := Y.firm) D' j v :=
  ⟨s.signs, fun y e => h.marks j y (s.marked y e), s.total, s.short⟩
theorem about_along {D D' : Desk F.R} (h : Along P D.book D'.book) {j} {c : Y.firm.Aft} (s : About D j c) : About D' j c := by
  cases c with
  | lanes => exact h.marks _ _ s
  | row => exact stands_along h s
theorem rear_kits (h : Rear C key a W m) (j n o) (e : W.desk.book.lists j n = some o) (y) (hy : y ∈ o.view.list.items) : W.desk.book.mark j y ≠ none :=
  (h.seen j n o (h.lists j n o e)).2.1.marked y (.inr hy)
/-- A new desk and record of lists, with all statements and answers as they were. -/
theorem rear_core (h : Rear C key a W m) {D : Y.firm.Core} (al : Along P W.desk.book D.desk.book)
    (lists : ∀ j n o, D.desk.book.lists j n = some o → D.seen j n = some o)
    (seen : ∀ j n o, D.seen j n = some o → W.seen j n = some o ∨ o.view.list.coin = n ∧ After.Stands (X := Y.firm) D.desk j o.view ∧
      o.chals.length = o.view.total ∧ o.sent = done o.view ∧ Regular o.view) (H) : Rear C key a { W with toCore := D, holds := H } m :=
  ⟨fun j y e => (al.fresh j y e).elim (fun c => al.key.trans_ne (h.marks j y c)) fun c => al.key.trans_ne c.2, lists,
    fun j n o e => (seen j n o e).elim (fun c => (h.seen j n o c).imp_right (And.imp_left (stands_along al))) id, h.answered,
    fun j c e => ⟨about_along al (h.told j c e).1,
      (holds_desk (X := Y.firm) (D := deskOf W (m j)) (D' := deskOf { W with toCore := D, holds := H } (m j)) rfl al.key c).mpr (h.told j c e).2⟩, h.rows⟩
/-- A step of the book that has nobody send. -/
theorem rear_quiet (h : Rear C key a W m) {x : MoulinTables.Call p} {r} {D : Desk F.R} (w : Went C W.desk.book V x r D.book V') (al : Along P W.desk.book D.book)
    (hs : ¬ After.Sends x r) (H) : Rear C key a { W with toCore := ⟨D, W.seen⟩, holds := H } m :=
  rear_core (D := ⟨D, W.seen⟩) h al (fun j n o e => h.lists j n o ((w.lists j n o e).resolve_right fun c => hs c.2)) (fun _ _ _ => .inl) H
/-- The record after a call. -/
theorem rear_note (h : Rear C key a W m) {x : MoulinTables.Call p} {r B} (w : Went C W.desk.book V x r B V') (al : Along P W.desk.book B) (named H) :
    Rear C key a { W with toCore := (W.toCore.note named B x r).1, holds := H } m := by
  have b : (W.toCore.note named B x r).1.desk.book = B := Pairs.note_book (X := Y.firm) W.desk named B x r
  refine rear_core h (b.symm ▸ al) (fun j n o e => ?_) (fun j n o e => ?_) H
  · replace e : B.lists j n = some o := b ▸ e
    show (if _ then B.lists j n else W.seen j n) = some o
    split_ifs with u
    · exact e
    · refine h.lists j n o ((w.lists j n o e).resolve_right fun c => u ⟨?_, c.1⟩)
      obtain ⟨c, d⟩ := c
      cases x with
      | list => cases r; exacts [d.elim, rfl]
      | step i k =>
        cases c; cases r
        · exact d.elim
        · simp [Desk.note, e]
      | _ => cases c
  · replace e : (if (W.desk.note named B x r).2.isSome ∧ listOf x = some (j, n) then B.lists j n else W.seen j n) = some o := e
    split_ifs at e with u
    swap
    · exact .inl e
    obtain ⟨u, c⟩ := u
    have s := w.sent
    have mk (y) (e : W.desk.book.mark j y ≠ none) : (W.toCore.note named B x r).1.desk.book.mark j y ≠ none := by rw [b]; exact al.marks j y e
    refine .inr ?_
    cases x with
    | list i l =>
      cases c; cases r
      · cases u
      obtain rfl := Option.some.inj (s.2.symm.trans e)
      refine ⟨rfl, ⟨s.1.signs, fun y z => mk _ ?_, Nat.zero_le _, s.1.valid.2.2.2.1⟩, rfl, rfl, Sworn.Keeping.regular_base _⟩
      rcases z with rfl | z
      exacts [by simp [s.1.coin], by simp [s.1.items y z]]
    | step i k toss reply more =>
      cases c; cases r
      · cases u
      obtain ⟨o', chals, s₁, s₂, s₃, s₄⟩ := s
      obtain rfl := Option.some.inj (s₄.symm.trans e)
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h.seen _ _ _ (h.lists _ _ _ s₁)
      have := s₂.2.1
      refine ⟨a₁, ⟨a₂.signs, fun y z => mk y (a₂.marked y z), ?_, a₂.short⟩, ?_, a₃.trans (done_next ..).symm, Sworn.Keeping.regular_next a₅ s₂ a₃ a₄ a₂.short⟩
      · show (Book.next o' toss reply more).total ≤ o'.view.list.positions.length
        rw [Book.total_next]; omega
      · show (o'.chals ++ chals).length = (Book.next o' toss reply more).total
        rw [Book.total_next, List.length_append]; omega
    | _ => cases c
/-- The record after a showing. -/
theorem rear_show (h : Rear C key a W m) {j n i k t u} (e : u ∈ (lawWith (wireBy G (wiresOf a)) (Wire.move C S Q key' (.show j n i k) (W.desk, V)) t).support) :
    Rear C key a { W with desk := u.1.2.1 } m ∧ Along P W.desk.book u.1.2.1.book := by
  simp only [Wire.move] at e
  cases z : W.desk.kitAt j n i with
  | none => rw [z] at e; rw [mem_lawWith_pure.1 e]; exact ⟨h, .refl ..⟩
  | some κ =>
    rw [z, Option.elim] at e
    obtain ⟨s, -, e⟩ := mem_lawWith_seq.1 e
    split_ifs at e
    · obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 e
      obtain ⟨w, al⟩ := along_booked (x := .reclaim j n i) nofun (rear_kits h) ho
      exact ⟨rear_quiet (D := { W.desk with book := o.1.1.2 }) h w al id W.holds, al.key, al.keyed, al.marks, fun l y c => (al.fresh l y c).imp_right fun d => nomatch d.1⟩
    · rw [mem_lawWith_pure.1 e]; exact ⟨h, .refl ..⟩
/-- A new statement that holds on the own points of its party. -/
theorem rear_tell (h : Rear C key a W m) {j} {c : Y.firm.Aft} (b : About W.desk j c)
    (d : Holds {j} (key.1, 0) (wiresOf a) (latesOf a) (deskOf W (m j)) {} j c) :
    ∀ l, ∀ z ∈ update W.told j (insert c (W.told j)) l, About W.desk l z ∧ Holds {l} (key.1, 0) (wiresOf a) (latesOf a) (deskOf W (m l)) {} l z := fun l z e => by
  by_cases u : l = j
  · subst u
    simp only [update_self] at e
    rcases e with rfl | e
    exacts [⟨b, d⟩, h.told l z e]
  · simp only [update_of_ne u] at e; exact h.told l z e
end Rearing

end RobustTables.Whole.Knit.Hop
