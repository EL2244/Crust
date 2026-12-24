import RobustTables.Proof.Rate.LedgerMoves

/-! # Only the call for a nonce makes an attempt -/
noncomputable section
namespace RobustTables.Rate.InTime
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Ledgers
open RobustTables.Luck.Frame (Walks)
variable {p : Profile} {X : Firm p}

/-- New attempts lie in `c`. -/
def Makes (c : Name → Prop) (K K' : Book p) : Prop := ∀ a, .attempt a ∈ K'.made → .attempt a ∈ K.made ∨ c a
variable {c c' : Name → Prop} {K K' K'' : Book p}
theorem Makes.same (e : K'.made = K.made) : Makes c K K' := fun _ h => .inl (e ▸ h)
theorem Makes.refl (K : Book p) : Makes c K K := .same rfl
theorem Makes.trans (h : Makes c K K') (h' : Makes c K' K'') : Makes c K K'' := fun a e => (h' a e).elim (h a) .inr
theorem Makes.mono (h : Makes c K K') (i : ∀ a, c a → c' a) : Makes c' K K' := fun a e => (h a e).imp_right (i a)
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key)
theorem makes_book (F : Finset p.Party) (x : Call p) (B : Book p) :
    Walks (fun _ => True) (fun r => Makes (fun a => ∃ k, x = .nonce a k) B r.2) (Book.step C F Q x B) := by
  have same {c} : Makes c B B := .refl B
  unfold Book.step
  split
  swap
  · split
    · exact .ite (fun _ => same) fun _ => (Walks.any _).map fun _ => .same rfl
    · exact same
  next k _ =>
  cases x with
  | key => exact same
  | nonce a k =>
    exact .ite (fun _ => same) fun _ => (Walks.any _).map fun _ b h => h.symm.imp_right fun e => ⟨k, by rw [Item.attempt.inj e]⟩
  | kit | coin => exact .ite (fun _ => same) fun _ => (Walks.any _).map fun _ b h => .inl (h.resolve_left nofun)
  | commit => exact .ite (fun _ => (Walks.any _).map fun _ => .same rfl) fun _ => same
  | plus => exact (Walks.any _).map fun _ => same
  | hold | take => refine .pure ?_; dsimp only; split <;> exact .same rfl
  | list j l => exact .ite (fun _ => .ite (fun _ => (Walks.any _).map fun _ => .same rfl) fun _ => .same rfl) fun _ => same
  | step j n toss reply more =>
    refine walks_elim same fun o _ => .ite (fun _ => (Walks.any _).seq fun picks => .ite (fun _ => .same rfl) fun _ => ?_) fun _ => same
    exact walks_elim (.same rfl) fun r _ => .ite (fun _ => (Walks.any _).seq fun _ => .same rfl) fun _ => .same rfl
  | ask n =>
    refine walks_elim same fun r _ => ?_
    split
    · exact .ite (fun _ => (Walks.any _).map fun _ => .same rfl) fun _ => same
    · exact same
  | reclaim =>
    refine .pure ?_
    dsimp only; split
    · split <;> exact .same rfl
    · exact same
  | spend => refine .pure ?_; dsimp only; split <;> exact .same rfl
  | close | restart => exact .same rfl
theorem makes_booked (F : Finset p.Party) (x : Call p) (s : Desk X.R × Vault p) :
    Walks (fun _ => True) (fun r => Makes (fun a => ∃ k, x = .nonce a k) s.1.book r.1.2) (booked C Q key F x s) :=
  walks_serve (post := fun r : x.Reply × Book p => Makes (fun a => ∃ k, x = .nonce a k) s.1.book r.2) (fun _ _ => Walks.any _) (makes_book C Q F x s.1.book) _
theorem makes_show (j n i k) (W : Desk X.R) (V : Vault p) :
    Walks (fun _ => True) (fun r => Makes c W.book r.2.1.book) (Wire.move C C' Q key (.show j n i k) (W, V)) := by
  refine walks_elim (.refl _) fun κ _ => (Walks.any _).seq fun _ => .ite (fun _ => walks_map ?_) fun _ => .refl _
  exact (makes_booked C Q key univ _ (W, V)).mono (fun _ e => e) fun r e => e.mono fun _ ⟨_, e⟩ => nomatch e
theorem makes_showing {β : Type} (j n i k) (W : X.Held) (V : Vault p) (f : Open p → X.Held → X.Rear (β × X.Held))
    (hf : ∀ o W, Walks (fun _ => True) (fun r => r.2.desk = W.desk) (f o W)) :
    Walks (fun _ => True) (fun r => Makes c W.desk.book r.2.1.desk.book) (onShowing C C' Q key j n i k W V f) := by
  refine walks_elim (.refl _) fun o _ => .ite (fun _ => (Walks.any _).seq fun _ => .ite (fun _ => ?_) fun _ => .refl _) fun _ => .refl _
  refine (walks_lift (makes_show (c := c) C C' Q key j n i k W.desk V)).bind fun r e => walks_map ((hf o _).mono (fun _ e => e) fun y z => ?_)
  dsimp only; rw [z]; exact e
theorem makes_step (x : X.Step) (h : ∀ a k n, x = .call (.nonce a k) n → c a) (W : X.Held) (V : Vault p) :
    Walks (fun _ => True) (fun r => Makes c W.desk.book r.2.1.desk.book) (step C C' Q key x (W, V)) := by
  have same : Makes c W.desk.book W.desk.book := .refl _
  cases x with
  | hash | ask | masks | probe | judge => exact (Walks.any _).map fun _ => same
  | pads | pair => exact .ite (fun _ => (Walks.any _).map fun _ => same) fun _ => same
  | call x named =>
    refine .ite (fun ad => (walks_lift (makes_booked C Q key C' x (W.desk, V))).bind ?_) fun _ => same
    rintro ⟨⟨r, B⟩, V'⟩ g
    have g' : Makes c W.desk.book B := g.mono (by rintro a ⟨k, rfl⟩; exact h a k named rfl)
    have nb := note_book W.toCore named B x r
    dsimp only
    generalize W.toCore.note named B x r = n at nb
    obtain ⟨D, _ | ⟨j, l, chals⟩⟩ := n
    · exact (nb ▸ g' : Makes c W.desk.book D.desk.book)
    · exact (Walks.any _).seq fun u => (nb ▸ g' : Makes c W.desk.book D.desk.book)
  | «show» j n i k => exact walks_map (walks_lift (makes_show C C' Q key j n i k W.desk V))
  | dispute j n h dl ch =>
    refine walks_elim same fun o _ => .ite (fun _ => (Walks.any _).seq fun _ => .ite (fun _ => ?_) fun _ => same) fun _ => same
    exact (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => .same rfl
  | sign j n l =>
    refine .pure ?_
    cases W.answered j n with
    | none => exact same
    | some a => dsimp only [Option.elim]; split <;> exact same
  | lanes j n i k s =>
    rw [step]
    exact makes_showing C C' Q key j n i k W V _ fun _ _ => (Walks.any _).seq fun _ => .pure rfl
  | places j n i k =>
    rw [step]
    exact makes_showing C C' Q key j n i k W V _ fun _ _ => .pure rfl
  | dismiss => exact same
/-- The move makes attempts in `c` alone. -/
def Mints (c : Name → Prop) : Bytes ⊕ X.Move → Prop | .inr (.late (.call (.nonce a _) _)) => c a | _ => True
theorem makes_host (x : Bytes ⊕ X.Move) (h : Mints c x) (s : X.State) : Walks (fun _ => True) (fun r => Makes c (bk s) (bk r.2)) (host C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  have same : Makes c W.desk.book W.desk.book := .refl _
  rcases x with z | x
  · exact (Walks.any _).map fun _ => same
  cases x with
  | ask | keys | judge => exact (Walks.any _).map fun _ => same
  | shown | name | spoil | ready | pass | dismiss => exact same
  | lock => exact .ite (fun _ => (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => same) fun _ => same
  | audit | sums | single => exact .ite (fun _ => (Walks.any _).map fun _ => same) fun _ => same
  | hold j y => exact .ite (fun _ => walks_map (walks_lift (makes_step C C' Q key _ nofun W V))) fun _ => same
  | commit j a =>
    refine .ite (fun _ => (walks_lift (walks_lift (makes_booked C Q key C' _ (W.desk, V)))).bind ?_) fun _ => same
    rintro ⟨⟨r, B⟩, V'⟩ g
    refine .pure ?_
    split
    · exact g.mono fun _ ⟨_, e⟩ => nomatch e
    · exact same
  | late x =>
    have go : Walks (fun _ => True) (fun r => Makes c W.desk.book (bk r.2))
        ((fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (V := Ahead.Val (X := X)) (step C C' Q key x (W, V))) :=
      walks_map (walks_lift (makes_step C C' Q key x (by rintro a k n rfl; exact h) W V))
    cases x with
    | call y named => cases y <;> first | exact go | exact same
    | _ => exact go

end RobustTables.Rate.InTime
