import RobustTables.Witness.Signs.Most
import RobustTables.Proof.Ahead.Keeps.Step

/-! # Only the call that makes a nonce or a kit changes nonces and kits -/
noncomputable section
namespace RobustTables.Witness.Signs
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent
open RobustTables.Ahead RobustTables.Ahead.Keeps
open RobustTables.Bare (Safe)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α : Type}

/-- A property of all ends under any answers, in the other form. -/
theorem holds_of_ends {Q : Type} {R : Q → Type} {P : α → Prop} {c : Prog Q R α} (h : Ends P c) : Holds free P c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r _ => ih r (h r)

/-- Attempts and kits. -/
def Drawn : Set Item := {y | ∀ n, y ≠ .coin n}
/-- The calls that make a nonce or a kit. -/
def Makes : Call p → Prop | .nonce .. | .kit .. => True | _ => False
/-- The key stays, and so do nonces and kits with the record of their making. -/
structure Still (B : Book p) (V : Vault p) (B' : Book p) (V' : Vault p) : Prop where
  key : B.key ≠ none → B'.key = B.key
  made : ∀ y ∈ Drawn, y ∈ B'.made ↔ y ∈ B.made
  nonces : V'.nonces = V.nonces
  kits : V'.kits = V.kits
/-- A state is still against itself. -/
theorem Still.refl {B : Book p} {V : Vault p} : Still B V B V := ⟨fun _ => rfl, fun _ _ => .rfl, rfl, rfl⟩
/-- The vault may be set back. -/
theorem Still.back {B B' : Book p} {V V' : Vault p} (h : Still B V B' V') : Still B V B' V := ⟨h.key, h.made, rfl, rfl⟩

variable (C F : Finset p.Party) (Q : ℕ) (key : Key)
/-- A call that makes no nonce and no kit asks the vault for none, and leaves the record of their making. -/
theorem still_act (B : Book p) (k : Public) {x : Call p} (hx : ¬ Makes x) :
    Safe (New Drawn) (fun r => r.2.key = B.key ∧ ∀ y ∈ Drawn, y ∈ r.2.made ↔ y ∈ B.made) (B.act C F Q k x) := by
  have same {B' : Book p} (a : B'.key = B.key := by rfl) (b : B'.made = B.made := by rfl) : B'.key = B.key ∧ ∀ y ∈ Drawn, y ∈ B'.made ↔ y ∈ B.made :=
    ⟨a, fun _ _ => b ▸ .rfl⟩
  cases x with
  | nonce | kit => exact (hx trivial).elim
  | key | close | restart => exact same
  | coin n => exact Safe.ite (fun _ => same) fun _ => Safe.vault (fun e => e n rfl) fun _ => ⟨rfl, fun y hy => or_iff_right (hy n)⟩
  | commit a s => exact Safe.ite (fun _ => Safe.vault trivial fun _ => same) fun _ => same
  | plus => exact Safe.vault trivial fun _ => same
  | hold | take => refine Safe.pure ?_; dsimp only; split_ifs <;> exact same
  | list j l => exact Safe.ite (fun _ => Safe.ite (fun _ => Safe.vault trivial fun κ => same) fun _ => same) fun _ => same
  | step j c toss reply more =>
    refine Safe.elim (fun _ => same) fun o e => ?_
    refine Safe.ite (fun _ => (Safe.mapM fun _ _ => new_pick ..).bind fun picks _ => Safe.ite (fun _ => same) fun _ => ?_) fun _ => same
    refine Safe.elim (fun _ => same) fun r e' => Safe.ite (fun _ => ?_) fun _ => same
    exact Safe.bind (Safe.mapM fun x _ => ⟨trivial, fun _ => trivial⟩) fun D _ => same
  | ask c =>
    simp only [Book.act]
    rcases e : B.records c with _ | r
    · exact same
    simp only [Option.elim_some]
    split
    · split_ifs
      · exact Safe.vault trivial fun _ => same
      · exact same
    · exact same
  | reclaim j c i =>
    refine Safe.pure ?_
    dsimp only; split
    · split_ifs <;> exact same
    · exact same
  | spend j y => refine Safe.pure ?_; dsimp only; split <;> exact same
/-- The same with the vault. -/
theorem still_booked {x : Call p} (hx : ¬ Makes x) (D : Desk X.R) (V : Vault p) :
    Ends (fun r => Still D.book V r.1.2 r.2) (booked C Q key F x (D, V)) := by
  unfold booked Book.step
  cases e : D.book.key with
  | some k =>
    exact (new_serve key (still_act C F Q D.book k hx) V).mono fun r u =>
      ⟨fun _ => u.1.1, u.1.2, funext fun a => u.2.1 a nofun, funext fun κ => u.2.2.1 κ nofun⟩
  | none =>
    cases x with
    | key =>
      dsimp only
      split_ifs
      · exact Still.refl
      · intro r u
        rw [(PMF.mem_support_pure_iff ..).1 u]
        exact ⟨fun w => (w e).elim, fun _ _ => .rfl, rfl, rfl⟩
    | _ => exact Still.refl
/-- The record after a call holds the new book. -/
theorem note_book (W : X.Core) (named) (B : Book p) (x : Call p) (r : x.Reply) : (W.note named B x r).1.desk.book = B := by
  cases x with
  | list | step => cases r <;> rfl
  | _ => rfl
attribute [local irreducible] Firm.send in
/-- After the step of the book, a call leaves the book and the vault. -/
theorem after_booked (x : Call p) (named) (W : X.Held) (V : Vault p) : step C F Q key (.call x named) (W, V) = pure ((x.refuse, none), W, V) ∧
    ¬ (W.desk.Admits x ∧ X.Allows x) ∨ ∃ g, step C F Q key (.call x named) (W, V) = lift (booked C Q key F x (W.desk, V)) >>= g ∧
      ∀ r, Ends (fun y => y.1.1 = r.1.1 ∧ y.2.1.desk.book = r.1.2 ∧ y.2.2 = r.2) (g r) := by
  rw [step]
  split_ifs with h
  · refine .inr ⟨_, rfl, fun r => ?_⟩
    have := note_book W.toCore named r.1.2 x r.1.1
    dsimp only
    split
    · exact ends_then fun _ => ⟨rfl, this, rfl⟩
    · exact ⟨rfl, this, rfl⟩
  · exact .inl ⟨rfl, h⟩
/-- A showing leaves nonces and kits. -/
theorem still_show (j n i k) (D : Desk X.R) (V : Vault p) : Ends (fun r => Still D.book V r.2.1.book V) (Wire.move C F Q key (.show j n i k) (D, V)) :=
  ends_elim (fun _ => Still.refl) fun _ _ => ends_then fun _ => ends_ite
    (fun _ => Ends.map ((still_booked C univ Q key (x := .reclaim j n i) id D V).mono fun _ u => u.back)) fun _ => Still.refl
/-- So do the moves on a true showing. -/
theorem still_showing {β : Type} {j n i k} {W : X.Held} {V : Vault p} {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o W, Ends (fun r => r.2.desk = W.desk) (f o W)) : Ends (fun r => Still W.desk.book V r.2.1.desk.book r.2.2) (onShowing C F Q key j n i k W V f) :=
  ends_elim (fun _ => Still.refl) fun o _ => ends_ite (fun _ => ends_then fun _ => ends_ite (fun _ =>
    (ends_lift (still_show C F Q key j n i k W.desk V)).bind fun _ u => Ends.map ((hf o _).mono fun _ e => e ▸ u)) fun _ => Still.refl) fun _ => Still.refl
attribute [local irreducible] secrets pairPads padsAt Firm.send Aft.holds in
/-- So does each move after the message, but the making of a nonce or a kit. -/
theorem still_step {x : X.Step} (hx : ∀ y named, x = .call y named → ¬ Makes y) (W : X.Held) (V : Vault p) :
    Ends (fun r => Still W.desk.book V r.2.1.desk.book r.2.2) (step C F Q key x (W, V)) := by
  have same : Still W.desk.book V W.desk.book V := .refl
  cases x with
  | hash | ask | masks | probe | judge => rw [step]; refine ends_map fun _ => ?_; exact same
  | pads l e => rw [step]; refine ends_ite (fun _ => ends_map fun _ => ?_) fun _ => ?_ <;> exact same
  | call x named =>
    rcases after_booked C F Q key x named W V with ⟨e, -⟩ | ⟨g, e, hg⟩ <;> rw [e]
    · exact same
    · exact (ends_lift (still_booked C F Q key (hx _ _ rfl) W.desk V)).bind fun r u => (hg r).mono fun y ⟨_, a, b⟩ => by rw [a, b]; exact u
  | «show» j n i k => rw [step]; refine Ends.map ?_; exact ends_lift (still_show C F Q key j n i k W.desk V)
  | dispute j n hh dl ch =>
    rw [step]
    refine ends_elim (fun _ => same) fun o _ => ends_ite (fun _ => ends_then fun _ => ends_ite (fun _ => ?_) fun _ => same) fun _ => same
    exact ends_then fun _ => ends_then fun _ => ends_then fun _ => ⟨fun _ => rfl, fun _ _ => .rfl, rfl, rfl⟩
  | sign j n l =>
    rw [step]
    cases W.answered j n with
    | none => exact same
    | some a => simp only [Option.elim]; split_ifs <;> exact same
  | pair j l d ψ ψ' => rw [step]; refine ends_ite (fun _ => ends_map fun _ => ?_) fun _ => ?_ <;> exact same
  | lanes j n i k s => rw [step]; exact still_showing C F Q key fun _ _ => ends_then fun _ => rfl
  | places j n i k => rw [step]; exact still_showing C F Q key fun _ _ => rfl
  | dismiss j n => rw [step]; exact same

/-- The host of a run. -/
def holders : (x : Bytes ⊕ X.Move) → X.State → X.Whole (Two (fun _ => Out) Firm.Move.Reply x × X.State)
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))) | .inr x, s => Firm.move C F Q key x s
/-- A run serves the player by this host. -/
theorem played_eq (A : X.Player α) : played C F Q key A = A.serve (holders C F Q key) ({}, {}, {}) := by unfold played; congr 1
attribute [local irreducible] step booked truth trueSums remake Fore.holds in
/-- Each move but the making of a nonce or a kit. -/
theorem still_host {x : Bytes ⊕ X.Move} (hx : ∀ y named, x = .inr (.late (.call y named)) → ¬ Makes y) (s : X.State) :
    Ends (fun r => Still s.2.1.desk.book s.2.2 r.2.2.1.desk.book r.2.2.2) (holders C F Q key x s) := by
  obtain ⟨G, W, V⟩ := s
  have same : Still W.desk.book V W.desk.book V := .refl
  rcases x with z | x
  · exact ends_map fun _ => same
  cases x with
  | ask | keys | judge => exact ends_map fun _ => same
  | shown | name | spoil | ready | pass | dismiss => exact same
  | lock j b => exact ends_ite (fun _ => ends_then fun _ => ends_then fun _ => same) fun _ => same
  | hold j y => exact ends_ite (fun _ => Ends.map (ends_lift (still_step C F Q key (by rintro _ _ ⟨⟩; exact id) W V))) fun _ => same
  | commit j a =>
    refine ends_ite (fun _ => (ends_lift (ends_lift (still_booked C F Q key (x := .commit ..) id W.desk V))).bind fun r u => ?_) fun _ => same
    show Still _ _ _ _
    split_ifs <;> first | exact u.back | exact same
  | audit | sums | single => exact ends_ite (fun _ => ends_map fun _ => same) fun _ => same
  | late x =>
    have h := still_step C F Q key (x := x) (fun y named e => hx y named (by rw [e])) W V
    cases x with
    | call y named => cases y <;> first | exact Ends.map (ends_lift h) | exact same
    | _ => exact Ends.map (ends_lift h)
/-- A call that makes a nonce or a kit is a step of the book. -/
theorem host_makes {x : Call p} (hx : Makes x) (named) (s : X.State) : ∃ g, holders C F Q key (.inr (.late (.call x named))) s =
    lift (lift (booked C Q key F x (s.2.1.desk, s.2.2))) >>= g ∧ ∀ r, Ends (fun y => y.2.2.1.desk.book = r.1.2 ∧ y.2.2.2 = r.2) (g r) := by
  obtain ⟨G, W, V⟩ := s
  rcases after_booked C F Q key x named W V with ⟨-, e⟩ | ⟨g, e, hg⟩
  · cases x <;> first | exact hx.elim | exact (e ⟨trivial, trivial⟩).elim
  · refine ⟨fun r => (fun y => (y.1, G.note ∅ (.late (.call x named)), y.2)) <$> lift (g r), ?_, fun r => Ends.map (ends_lift ((hg r).mono fun _ h => h.2))⟩
    have : holders C F Q key (.inr (.late (.call x named))) (G, W, V) =
        (fun y => (y.1, G.note ∅ (.late (.call x named)), y.2)) <$> lift (step C F Q key (.call x named) (W, V)) := by
      cases x <;> first | exact hx.elim | rfl
    rw [this, e, lift, via_bind, _root_.map_bind]; rfl

end RobustTables.Witness.Signs
