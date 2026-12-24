import RobustTables.Witness.Names.Counts

/-! # What stays along a run: zero points, opened pairs and answered disputes -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Counts Signs
open RobustTables.Ahead RobustTables.Ahead.Keeps
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {α : Type}
namespace Stays
/-- A property of the state that each move of weight zero keeps. -/
theorem path_takes {Q σ : Type} {R : Q → Type} {step : (x : Q) → σ → R x → σ → Prop} {w : Q → ℕ} {L : σ → σ → Prop} (refl : ∀ s, L s s)
    (trans : ∀ s t u, L s t → L t u → L s u) (h : ∀ x s r t, w x = 0 → step x s r t → L s t) {c : Prog Q R α} (hc : Takes w c 0) {s a t} (hx : Path step c s a t) : L s t := by
  induction c generalizing s with
  | ret _ => exact hx.2 ▸ refl _
  | draw l k ih => obtain ⟨b, hb, hx⟩ := hx; exact ih b (hc b hb) hx
  | ask x k ih => obtain ⟨r, u, hb, hx⟩ := hx; exact trans _ _ _ (h _ _ _ _ (Nat.le_zero.1 hc.1) hb) (ih r (by simpa using hc.2 r) hx)
/-- The record of batches keeps zero points. -/
theorem zero_note {F : X.Front} {M x} (hx : named (.inr x) = 0) {s : X.Held × Vault p} (z : Zero (F, s)) {s'} : Zero (F.note M x, s') := by
  cases x
  case name y m n =>
    obtain ⟨rfl, rfl⟩ : m = {} ∧ n = 0 := by_contra fun c => by simp [named, c] at hx
    simp only [Front.note]
    split
    · refine ⟨fun y' m' e => ?_, funext fun a => ?_⟩
      · by_cases c : y' = y
        · subst c; dsimp only at e; rw [update_self] at e; exact (Option.some.inj e).symm
        · exact z.1 y' m' ((update_of_ne c ..).symm.trans e)
      · show (if _ then _ else F.points a) = _
        rw [show F.points = 0 from z.2]; exact ite_self _
    · exact z
  case late y => cases y <;> first | exact z | (rename_i y _; cases y <;> exact z)
  all_goals first | exact z | (simp only [Front.note]; split <;> exact z)
attribute [local irreducible] step booked truth trueSums remake Fore.holds in
/-- A move that names zero points keeps all points zero. -/
theorem zero_host {x : Bytes ⊕ X.Move} (hx : named x = 0) {s : X.State} (z : Zero s) : Ends (fun r => Zero r.2) (host C C' Q key x s) := by
  obtain ⟨G, W, V⟩ := s
  rcases x with _ | x
  · exact ends_map fun _ => z
  cases x with
  | ask | keys | judge => exact ends_map fun _ => z
  | shown => exact z
  | name | spoil | ready | pass | dismiss => exact zero_note hx z
  | lock j b => exact ends_ite (fun _ => ends_then fun _ => ends_then fun _ => z) fun _ => z
  | hold j y => exact ends_ite (fun _ => ends_map fun _ => z) fun _ => z
  | commit j a =>
    refine ends_ite (fun _ => ends_then fun r => ?_) fun _ => z
    show Zero _
    split_ifs <;> exact z
  | audit | sums | single => exact ends_ite (fun _ => ends_map fun _ => z) fun _ => z
  | late x =>
    cases x with
    | call y m => cases y <;> first | exact ends_map fun _ => zero_note hx z | exact z
    | _ => exact ends_map fun _ => zero_note hx z

/-- Opened pairs and answered disputes stay. -/
structure Grown (W W' : X.Held) : Prop where
  opened : W.opened ⊆ W'.opened
  answered : ∀ i n, W.answered i n ≠ none → W'.answered i n ≠ none
/-- The weight 1 marks the second half of (D3). -/
def pairs : Bytes ⊕ X.Move → ℕ | .inr (.late (.pair ..)) => 1 | _ => 0
/-- What a move after the message keeps. -/
def Keeps (x : X.Step) (W W' : X.Held) : Prop := Grown W W' ∧ (pairs (.inr (.late x)) = 0 → W'.opened = W.opened)
/-- A showing keeps opened pairs and answered disputes. -/
theorem showing {β : Type} {j n i k} {W : X.Held} {V : Vault p} {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o W, Ends (fun r => r.2.opened = W.opened ∧ r.2.answered = W.answered) (f o W)) :
    Ends (fun r => r.2.1.opened = W.opened ∧ r.2.1.answered = W.answered) (onShowing C C' Q key j n i k W V f) :=
  ends_elim (fun _ => ⟨rfl, rfl⟩) fun o _ => ends_ite (fun _ => ends_then fun _ => ends_ite (fun _ => ends_then fun _ => Ends.map ((hf o _).mono fun _ h => h)) fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
attribute [local irreducible] secrets pairPads padsAt Firm.send Aft.holds booked Wire.move in
/-- Each move after the message keeps them. -/
theorem keeps_step (x : X.Step) (W : X.Held) (V : Vault p) : Ends (fun r => Keeps x W r.2.1) (step C C' Q key x (W, V)) := by
  have same {W' : X.Held} (a : W'.opened = W.opened := by rfl) (b : W'.answered = W.answered := by rfl) : Keeps x W W' := ⟨⟨a.ge, fun _ _ h => b ▸ h⟩, fun _ => a⟩
  cases x with
  | hash | ask | masks | probe | judge | «show» => rw [step]; refine ends_map fun _ => ?_; exact same
  | pads l e => rw [step]; refine ends_ite (fun _ => ends_map fun _ => ?_) fun _ => ?_ <;> exact same
  | call x named =>
    rw [step]
    refine ends_ite (fun _ => ends_then fun r => ?_) fun _ => same
    dsimp only
    split
    · exact ends_then fun _ => same
    · exact same
  | dispute j n hh dl ch =>
    rw [step]
    refine ends_elim (fun _ => same) fun o _ => ends_ite (fun _ => ends_then fun _ => ends_ite (fun _ => ?_) fun _ => same) fun _ => same
    refine ends_then fun _ => ends_then fun _ => ends_then fun _ => ⟨⟨subset_rfl, fun i m h => ?_⟩, fun _ => rfl⟩
    show update W.answered j _ i m ≠ none
    by_cases c : i = j
    · subst c
      rw [update_self]
      by_cases c' : m = n
      · subst c'; rw [update_self]; nofun
      · rwa [update_of_ne c']
    · rwa [update_of_ne c]
  | sign j n l =>
    rw [step]
    cases W.answered j n with
    | none => exact same
    | some a => simp only [Option.elim]; split_ifs <;> exact same
  | pair j l d ψ ψ' =>
    rw [step]
    exact ends_ite (fun _ => ends_map fun _ => ⟨⟨Set.subset_insert _ _, fun _ _ h => h⟩, nofun⟩) fun _ => same
  | lanes j n i k s => rw [step]; refine Ends.mono (showing fun _ _ => ends_then fun _ => ?_) fun _ h => same h.1 h.2; exact And.intro rfl rfl
  | places j n i k => rw [step]; refine Ends.mono (showing fun _ _ => ?_) fun _ h => same h.1 h.2; exact And.intro rfl rfl
  | dismiss j n => rw [step]; exact same
attribute [local irreducible] step booked truth trueSums remake Fore.holds in
/-- So does each move. -/
theorem keeps_host (x : Bytes ⊕ X.Move) (s : X.State) :
    Ends (fun r => Grown s.2.1 r.2.2.1 ∧ (pairs x = 0 → r.2.2.1.opened = s.2.1.opened)) (host C C' Q key x s) := by
  obtain ⟨G, W, V⟩ := s
  have same : Grown W W ∧ (pairs x = 0 → W.opened = W.opened) := ⟨⟨subset_rfl, fun _ _ h => h⟩, fun _ => rfl⟩
  rcases x with _ | x
  · exact ends_map fun _ => same
  cases x with
  | ask | keys | judge => exact ends_map fun _ => same
  | shown | name | spoil | ready | pass | dismiss => exact same
  | lock j b => exact ends_ite (fun _ => ends_then fun _ => ends_then fun _ => same) fun _ => same
  | hold j y => exact ends_ite (fun _ => Ends.map (ends_lift (keeps_step _ W V))) fun _ => same
  | commit j a =>
    refine ends_ite (fun _ => ends_then fun r => ?_) fun _ => same
    show _ ∧ _
    split_ifs <;> exact ⟨⟨subset_rfl, fun _ _ h => h⟩, fun _ => rfl⟩
  | audit | sums | single => exact ends_ite (fun _ => ends_map fun _ => same) fun _ => same
  | late x =>
    have h := keeps_step (C := C) (C' := C') (Q := Q) (key := key) x W V
    cases x with
    | call y named => cases y <;> first | exact Ends.map (ends_lift h) | exact same
    | _ => exact Ends.map (ends_lift h)
variable {Z : X.Cheats}
/-- No call opens a pair. -/
abbrev Shut (A : X.Player α) : Prop := Takes pairs A 0
/-- Another move. -/
theorem shut_play (x : X.Move) (h : pairs (.inr x) = 0 := by rfl) : Shut (play x) := (Cost.call (w := pairs) (Sum.inr x)).mono h.le
/-- An account. -/
theorem shut_judged (j c) : Shut (judged (X := X) j c) := by cases c <;> exact shut_play _
/-- A word to the cheaters. -/
theorem shut_tell (w N) : Shut (tell Z w N) := by
  refine .map (.serve (w := fun _ => 0) (fun x T => ?_) (takes_zero _) _)
  rcases x with z | (z | a | y | z | (_ | _ | _ | _) | d | _ | _ | _)
  · exact .map (Cost.call (w := pairs) (Sum.inl z))
  all_goals first
    | exact .map (shut_play _)
    | (refine .map ?_; split; exacts [shut_play _, .pure trivial])
/-- A call that the cheaters hear. -/
theorem shut_aloud (x N) : Shut (aloud Z x N) := .seq (shut_play _) fun _ => .seq (shut_tell ..) fun _ => .pure (n := 0) trivial
/-- Naming points. -/
theorem shut_naming (y N) : Shut (naming Z y N) := .seq (shut_tell ..) fun _ => .seq (shut_play _) fun _ => .pure (n := 0) trivial
/-- Only the order for the second half of (D3) opens a pair. -/
theorem shut_network {x} (hx : ∀ j l d ψ ψ', x ≠ .inr (.pair j l d ψ ψ')) (N) : Shut (network C Z x N) := by
  rcases x with z | (_ | _ | _ | _ | _ | b | _ | ⟨S, r⟩ | ⟨S, x⟩ | ⟨S, c⟩ | _ | _)
  · exact .map (Cost.call (w := pairs) (Sum.inl z))
  · exact .seq (shut_aloud ..) fun _ => .seq (shut_naming ..) fun _ => .pure (n := 0) trivial
  iterate 4 exact .map (shut_play _)
  · refine .foldlM (a := 0) (fun _ y => .seq (a := 0) ?_ fun _ => .seq (shut_naming ..) fun _ => .pure (n := 0) trivial) _ _
    cases y
    exacts [.seq (shut_tell ..) fun _ => .map (shut_aloud ..), .seq (shut_tell ..) fun _ => .map (shut_aloud ..), .map (shut_aloud ..)]
  · refine .seq (shut_tell ..) (b := 0) fun _ => ?_
    dsimp only
    split
    exacts [.seq (shut_play _) fun _ => .pure (n := 0) trivial, .pure trivial]
  · refine .seq (.each (a := 0) fun j => ?_) fun _ => .seq (shut_tell ..) fun _ => .pure (n := 0) trivial
    split
    swap; · exact .pure trivial
    cases r
    case opens b K =>
      exact .seq (shut_play _) fun _ => .seq (.mapM (a := 0) (fun _ => .seq (shut_play _) fun _ => .map (shut_play _)) _) fun _ =>
        .seq (.mapM (a := 0) (fun _ => .map (shut_play _)) _) fun _ => .pure (n := 0) trivial
    case sums K s => exact .map (Cost.mapM (a := 0) (fun _ => .map (shut_play _)) _)
    case sign => exact .seq (shut_judged ..) fun _ => .seq (shut_play _) fun _ => .pure (n := 0) trivial
    all_goals exact shut_play _
  · refine .seq (Cost.forM (a := 0) (fun j => ?_) _) fun _ => shut_tell ..
    cases x
    case ready b =>
      refine Cost.seq (shut_play _) fun _ => .forM (a := 0) (fun y => ?_) _
      cases y
      exacts [.pure trivial, shut_play _, shut_play _]
    all_goals exact .map (shut_play _)
  · refine .seq (.each (a := 0) fun j => by split; exacts [.map (shut_judged ..), .pure trivial]) (b := 0) fun _ =>
      .seq (shut_tell ..) (b := 0) fun y => .map (.each (a := 0) fun j => ?_)
    split
    · cases y.1 j
      · exact .pure trivial
      · rw [Option.elim_some]; split; exacts [.map (shut_judged ..), .pure trivial]
    · exact .pure trivial
  · exact (hx _ _ _ _ _ rfl).elim
  · exact .map (shut_play _)
end Stays
open Stays

/-- The named points stay zero. -/
theorem staysZero : StaysZero := by
  intro p X C C' Q ε key g t _ α A u a u' h z
  refine (Path.keeps (I := fun u : Here C key t => Zero u.2) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun x u r u' d z => ⟨?_, trivial⟩) h z).1
  cases x with
  | inl x =>
    exact path_takes (L := fun s s' => Zero s → Zero s') (fun _ => id) (fun _ _ _ a b => b ∘ a)
      (fun x s r s' hx m z => Holds.fixed g (holds_of_ends (zero_host hx z)) _ m) (plain_network x u.1) d.1 z
  | inr x => rw [d.1.2]; exact z
/-- Opened pairs and answered disputes stay, and only the second half of (D3) opens a pair. -/
theorem staysHeld : StaysHeld := by
  intro p X C C' Q ε key g t _ x u r u' d
  cases x with
  | inl x =>
    have a := (Path.keeps (I := fun _ => True) (L := fun s s' : X.State => Grown s.2.1 s'.2.1) (fun _ => ⟨subset_rfl, fun _ _ h => h⟩)
      (fun _ _ _ a b => ⟨a.opened.trans b.opened, fun i n h => b.answered i n (a.answered i n h)⟩)
      (fun x s r s' m _ => ⟨trivial, (Holds.fixed g (holds_of_ends (keeps_host x s)) _ m).1⟩) d trivial).2
    exact ⟨a.opened, a.answered, fun hx => path_takes (L := fun s s' : X.State => s'.2.1.opened = s.2.1.opened) (fun _ => rfl) (fun _ _ _ a b => b.trans a)
      (fun x s r s' w m => (Holds.fixed g (holds_of_ends (keeps_host x s)) _ m).2 w) (shut_network (fun j l d ψ ψ' e => hx j l d ψ ψ' (congrArg _ e)) u.1) d⟩
  | inr x => rw [d.2]; exact ⟨subset_rfl, fun _ _ h => h, fun _ => rfl⟩

end RobustTables.Witness.Names
