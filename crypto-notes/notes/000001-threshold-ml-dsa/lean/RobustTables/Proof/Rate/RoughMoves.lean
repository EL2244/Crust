import RobustTables.Proof.Rate.RoughTools
import RobustTables.Proof.Rate.LedgerMoves

/-! # What one move does to the attempts that are made, and to the cells of keys and noise -/
noncomputable section
namespace RobustTables.Rate.Rough
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck (fore filled cellLaw Tabs)
open RobustTables.Luck.Frame (Walks)
open RobustTables.Rate.Ledgers (walks_map walks_serve walks_lift walks_elim note_book bk)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-! ## Attempts that are made -/
/-- No attempt is new. -/
def Same (K K' : Book p) : Prop := ∀ a, .attempt a ∈ K'.made → .attempt a ∈ K.made
theorem book_same (F : Finset p.Party) (x : Call p) (hx : ∀ a k, x ≠ .nonce a k) (B : Book p) :
    Walks (fun _ => True) (fun r => Same B r.2) (Book.step C F Q x B) := by
  have same : Same B B := fun _ e => e
  unfold Book.step
  split
  swap
  · split
    · exact .ite (fun _ => same) fun _ => (Walks.any _).map fun _ => same
    · exact same
  next k _ =>
  cases x with
  | key | close | restart => exact same
  | nonce a k => exact (hx a k rfl).elim
  | kit | coin => exact .ite (fun _ => same) fun _ => (Walks.any _).map fun _ _ e => e.resolve_left nofun
  | commit => exact .ite (fun _ => (Walks.any _).map fun _ => same) fun _ => same
  | plus => exact (Walks.any _).map fun _ => same
  | hold | take => refine .pure ?_; dsimp only; split <;> exact same
  | list j l => exact .ite (fun _ => .ite (fun _ => (Walks.any _).map fun _ => same) fun _ => same) fun _ => same
  | step j n toss reply more =>
    refine walks_elim same fun o _ => .ite (fun _ => (Walks.any _).seq fun picks => .ite (fun _ => same) fun _ => ?_) fun _ => same
    exact walks_elim same fun r _ => .ite (fun _ => (Walks.any _).seq fun _ => same) fun _ => same
  | ask n =>
    refine walks_elim same fun r _ => ?_
    split
    · exact .ite (fun _ => (Walks.any _).map fun _ => same) fun _ => same
    · exact same
  | reclaim =>
    refine .pure ?_
    dsimp only; split
    · split <;> exact same
    · exact same
  | spend => refine .pure ?_; dsimp only; split <;> exact same
theorem booked_same (F : Finset p.Party) (x : Call p) (hx : ∀ a k, x ≠ .nonce a k) (s : Desk X.R × Vault p) :
    Walks (fun _ => True) (fun r => Same s.1.book r.1.2) (booked C Q key F x s) :=
  walks_serve (post := fun r : x.Reply × Book p => Same s.1.book r.2) (fun _ _ => Walks.any _) (book_same C Q F x hx s.1.book) _
theorem show_same (j n i k) (W : Desk X.R) (V : Vault p) :
    Walks (fun _ => True) (fun r => Same W.book r.2.1.book) (Wire.move C C' Q key (.show j n i k) (W, V)) :=
  walks_elim (fun _ e => e) fun κ _ => (Walks.any _).seq fun _ => .ite (fun _ => walks_map (booked_same C Q key univ _ (fun _ _ e => by cases e) (W, V))) fun _ _ e => e
theorem showing_same {β : Type} (j n i k) (W : X.Held) (V : Vault p) (f : Open p → X.Held → X.Rear (β × X.Held))
    (hf : ∀ o W, Walks (fun _ => True) (fun r => r.2.desk = W.desk) (f o W)) :
    Walks (fun _ => True) (fun r => Same W.desk.book r.2.1.desk.book) (onShowing C C' Q key j n i k W V f) := by
  have same : Same W.desk.book W.desk.book := fun _ e => e
  refine walks_elim same fun o _ => .ite (fun _ => (Walks.any _).seq fun _ => .ite (fun _ => ?_) fun _ => same) fun _ => same
  refine (walks_lift (show_same C C' Q key j n i k W.desk V)).bind fun r e => walks_map ((hf o _).mono (fun _ e => e) fun y z => ?_)
  dsimp only; rw [z]; exact e
theorem step_same (x : X.Step) (hx : ∀ a k n, x ≠ .call (.nonce a k) n) (W : X.Held) (V : Vault p) :
    Walks (fun _ => True) (fun r => Same W.desk.book r.2.1.desk.book) (step C C' Q key x (W, V)) := by
  have same : Same W.desk.book W.desk.book := fun _ e => e
  cases x with
  | hash | ask | masks | probe | judge => exact (Walks.any _).map fun _ => same
  | pads | pair => exact .ite (fun _ => (Walks.any _).map fun _ => same) fun _ => same
  | call x named =>
    refine .ite (fun ad => (walks_lift (booked_same C Q key C' x (fun a k e => hx a k named (by rw [e])) (W.desk, V))).bind ?_) fun _ => same
    rintro ⟨⟨r, B⟩, V'⟩ g
    have nb := note_book W.toCore named B x r
    dsimp only
    generalize W.toCore.note named B x r = n at nb
    obtain ⟨D, _ | ⟨j, l, chals⟩⟩ := n
    · exact fun a e => g a (nb ▸ e)
    · exact (Walks.any _).seq fun u a e => g a (nb ▸ e)
  | «show» j n i k => exact walks_map (walks_lift (show_same C C' Q key j n i k W.desk V))
  | dispute j n h dl ch =>
    refine walks_elim same fun o _ => .ite (fun _ => (Walks.any _).seq fun _ => .ite (fun _ => ?_) fun _ => same) fun _ => same
    exact (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => same
  | sign j n l =>
    refine .pure ?_
    cases W.answered j n with
    | none => exact same
    | some a => dsimp only [Option.elim]; split <;> exact same
  | lanes j n i k s =>
    rw [step]
    exact showing_same C C' Q key j n i k W V _ fun _ _ => (Walks.any _).seq fun _ => .pure rfl
  | places j n i k =>
    rw [step]
    exact showing_same C C' Q key j n i k W V _ fun _ _ => .pure rfl
  | dismiss => exact same
theorem host_same (x : Bytes ⊕ X.Move) (hx : ∀ a k n, x ≠ .inr (.late (.call (.nonce a k) n))) (s : X.State) :
    Walks (fun _ => True) (fun r => Same (bk s) (bk r.2)) (host C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  have same : Same W.desk.book W.desk.book := fun _ e => e
  rcases x with z | x
  · exact (Walks.any _).map fun _ => same
  cases x with
  | ask | keys | judge => exact (Walks.any _).map fun _ => same
  | shown | name | spoil | ready | pass | dismiss => exact same
  | lock => exact .ite (fun _ => (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => same) fun _ => same
  | audit | sums | single => exact .ite (fun _ => (Walks.any _).map fun _ => same) fun _ => same
  | hold j y => exact .ite (fun _ => walks_map (walks_lift (step_same C C' Q key _ (fun _ _ _ e => by cases e) W V))) fun _ => same
  | commit j a =>
    refine .ite (fun _ => (walks_lift (walks_lift (booked_same C Q key C' _ (fun _ _ e => by cases e) (W.desk, V)))).bind ?_) fun _ => same
    rintro ⟨⟨r, B⟩, V'⟩ g
    refine .pure ?_
    split
    exacts [g, same]
  | late x =>
    have go : Walks (fun _ => True) (fun r => Same W.desk.book (bk r.2))
        ((fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (V := Ahead.Val (X := X)) (step C C' Q key x (W, V))) :=
      walks_map (walks_lift (step_same C C' Q key x (fun a k n e => hx a k n (by rw [e])) W V))
    cases x with
    | call y named => cases y <;> first | exact go | exact same
    | _ => exact go
/-- The move for a nonce draws it if the key has passed and the name is new, and else changes nothing. -/
theorem host_nonce (a : Name) (k n) (s : X.State) : host C C' Q key (.inr (.late (.call (.nonce a k) n))) s =
    if (bk s).key ≠ none ∧ .attempt a ∉ (bk s).made then (fun o => ((some o.1, none), s.1,
      { s.2.1 with desk := { s.2.1.desk with book := { bk s with made := insert (.attempt a) (bk s).made } } }, o.2)) <$>
        sample (Vault.answer key (.nonce a k) s.2.2) else pure ((none, none), s) := by
  obtain ⟨F, W, V⟩ := s
  have e : {y ∈ W.holds | Call.nonce (p := p) a k ≠ .restart y.1} = W.holds := by simp
  simp only [Firm.host, Firm.move, Firm.step, Desk.Admits, Allows, and_self, if_true, booked, Book.step, bk, e]
  cases hk : W.desk.book.key with
  | none => simp only [ne_eq, not_true, false_and, if_false]; rfl
  | some k₀ =>
    simp only [Book.act]
    by_cases m : .attempt a ∈ W.desk.book.made
    · simp only [m, if_true, not_true, and_false, if_false]; rfl
    · simp only [m, if_false, ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true, hk]
      rfl

/-! ## Cells -/
/-- The points of the attempt are named. -/
def Named (F : X.Front) (a : Name) : Prop := F.names (some (.attempt a)) ≠ none
/-- A move calls keys of named attempts alone, and noise of other attempts only as a call of the public oracle. -/
def Fair (F : X.Front) (x : Bytes ⊕ X.Move) (z : Luck.Cell X) : Prop :=
  (∀ a, z = keyCell a → Named F a) ∧ (Noisy (¬ Named F ·) z → ∃ y, x = .inr (.ask y) ∧ z = fore y)
theorem host_fair (x : Bytes ⊕ X.Move) (s : X.State) {ε : ℝ} (ok : X.Ok ε) (hs : Sane C key s) (ht : KeysLate s.1 x) :
    Walks (Fair s.1 x) (fun _ => True) (host C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  have lifted {α : Type} (y : X.Rear α) : Walks (Fair F x) (fun _ => True) (lift (V := Ahead.Val) y) := .lift (fun _ => ⟨nofun, by rintro ⟨_, _, _, _, e, -⟩; cases e⟩) y
  have keys {a} (h : Named F a) : Walks (Fair F x) (fun _ => True) (keysOf (X := X) a) :=
    .call (R := Luck.Cell.Val) (x := keyCell a) ⟨by rintro _ ⟨⟩; exact h, by rintro ⟨_, _, _, _, e, -⟩; cases e⟩
  have plain {z : X.Early} (h : ∀ a j η c, z = .noise a j η c → Named F a) : Walks (Fair F x) (fun _ => True) (early z) :=
    .call (R := Luck.Cell.Val) (x := fore z) ⟨nofun, by rintro ⟨_, _, _, _, e, n⟩; cases e; exact (n (h _ _ _ _ rfl)).elim⟩
  have sums {a} (h : Named F a) (K t j) : Walks (Fair F x) (fun _ => True) (trueSums (X := X) C' F V a K t j) :=
    (keys h).seq fun _ => (plain (z := .blend a K t) nofun).seq fun _ => trivial
  have audited {j a} (h : F.Audits j a) : Named F a := by
    obtain ⟨st, -⟩ := h
    exact (hs.stage j _ (by simp [st])).2 _ (((ok.items _).2 _).2 rfl)
  rcases x with z | x
  · exact (lifted _).map fun _ => trivial
  cases x with
  | ask z => exact Walks.map (.call (R := Luck.Cell.Val) (x := fore z) ⟨nofun, fun _ => ⟨z, rfl, rfl⟩⟩) fun _ => trivial
  | keys a => exact (keys ht).map fun _ => trivial
  | shown | name | spoil | ready | pass | dismiss => exact trivial
  | lock j b =>
    refine .ite (fun m => ?_) fun _ => trivial
    refine Walks.seq (Walks.mapM fun a ha => ?_) fun _ => Walks.seq (plain (z := .root ..) nofun) fun _ => trivial
    have n : Named F a := by
      obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_of_mem_filter ha)
      cases y <;> cases e
      exact m.2.2.2 _ hy
    refine ((keys n).map fun _ => trivial).seq fun _ => Walks.seq ?_ fun _ => (Walks.sample _).seq fun _ => Walks.seq (plain (z := .leaf ..) nofun) fun _ => trivial
    unfold remake
    refine (plain (z := .noise ..) (by rintro _ _ _ _ ⟨⟩; exact n)).seq fun _ => Walks.seq (Walks.each fun _ => ?_) fun _ => .pure trivial
    exact .ite (fun _ => plain (z := .pad ..) nofun) fun _ => .pure trivial
  | hold j y => exact .ite (fun _ => (lifted _).map fun _ => trivial) fun _ => trivial
  | commit j a => exact .ite (fun _ => (lifted _).seq fun y => .pure trivial) fun _ => trivial
  | audit j a => exact .ite (fun h => ((keys (audited h.1)).map fun _ => trivial).map fun _ => trivial) fun _ => trivial
  | sums j a t => exact .ite (fun h => (sums (audited h.1) _ t j).map fun _ => trivial) fun _ => trivial
  | single j a => exact .ite (fun h => (keys (audited h)).map fun _ => trivial) fun _ => trivial
  | judge j y =>
    cases y with
    | sums a K t y => exact ((sums ht K t j).map fun _ => trivial).map fun _ => trivial
    | keys a y => exact ((keys ht).map fun _ => trivial).map fun _ => trivial
  | late x =>
    cases x with
    | call y named => cases y <;> first | exact (lifted _).map fun _ => trivial | exact trivial
    | _ => exact (lifted _).map fun _ => trivial

end RobustTables.Rate.Rough
