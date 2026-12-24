import RobustTables.Proof.After.Eval
import RobustTables.Proof.After.Stable

/-! # After the message: (Z1) and (Z2) give one reply in both games -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {τ β : Type} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {ν : Shares → PMF Pair} {key : Key} {G : Hasher τ}
  {γ : Wires X} {α : Lates X} {c : Cells p}
namespace Showing

variable (C' γ) in
/-- The list is held, the body of the position was sent, and the value is the accept seed. -/
def Passes (D : X.Core) (holds : Set (p.Party × Name)) (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) (o : Open p) : Prop :=
  D.seen j n = some o ∧ ((j, n) ∈ holds ∧ i.val < o.sent) ∧
    k = (D.desk.at' (some (.kit (position o.view i).kit))).accept C' (γ (.kitKeys (position o.view i).kit)) j
variable (C' γ) in
/-- The public record after the showing. -/
abbrev past (D : X.Core) (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) : X.Core :=
  { D with desk := { D.desk with book := (shown C' γ D.desk j n i k).2 } }
variable {j : p.Party} {n : Name} {i : Fin 16} {k : X.R.K}

theorem left_pass {W : X.Held} {o} (h : Passes C' γ W.toCore W.holds j n i k o) (V : Vault p) (f : Open p → X.Held → X.Rear (β × X.Held)) (t : τ) :
    lawWith (rearBy G γ α) (onShowing C C' Q key j n i k W V f) t =
      lawWith (rearBy G γ α) ((fun r => (some r.1, r.2, V)) <$> f o { W with toCore := past C' γ W.toCore j n i k }) t := by
  obtain ⟨a, b, e⟩ := h
  rw [onShowing, a, Option.elim_some, if_pos b, ((gives_look G γ _).lift α).seq, if_pos e, ((gives_show C C' Q key G γ _ V j n i k).lift α).seq]
theorem left_fail {W : X.Held} (h : ∀ o, ¬ Passes C' γ W.toCore W.holds j n i k o) (V : Vault p) (f : Open p → X.Held → X.Rear (β × X.Held)) (t : τ) :
    lawWith (rearBy G γ α) (onShowing C C' Q key j n i k W V f) t = .pure ((none, W, V), t) := by
  rw [onShowing]
  cases a : W.seen j n with
  | none => rfl
  | some o =>
    rw [Option.elim_some]
    split_ifs with b
    · rw [((gives_look G γ _).lift α).seq, if_neg fun e => h o ⟨a, b, e⟩]; rfl
    · rfl

variable (U : Spare) {D : X.Core} (V : Vault p) (t : τ) {W : X.Held} (f : Open p → Vec 5 Fq → X.AfterCode (β × X.Held))
theorem right_pass (hR : X.R.Ok ε) {o} (h : Passes C' γ D W.holds j n i k o) :
    lawWith (codeBy C C' Q ν key G γ α c) (showing C' j n i k W f) ((U, D, V), t) =
      lawWith (codeBy C C' Q ν key G γ α c) ((fun r => (some r.1, r.2)) <$> f o (placesAt C' key D.desk V o.view i (o.chals.getD i 0) j))
        ((U, past C' γ D j n i k, V), t) := by
  obtain ⟨a, b, e⟩ := h
  have a' : D.still.seen j n = some o := a
  rw [showing, lawWith_seq, law_core, PMF.pure_bind]
  dsimp only
  rw [a', Option.elim_some, if_pos b]
  by_cases hj : j ∈ C'
  · rw [if_pos hj, pure_bind, if_pos (by rw [still_accept, e]; exact accept_mem hj _ _ _), Option.elim_some, lawWith_seq, law_show, PMF.pure_bind,
      still_places, places_mem hR hj _ _ 0 0 (modq key.2.1) (V.nonces (position o.view i).attempt).mask]
    rfl
  · rw [if_neg hj, lawWith_seq, law_peek C C' Q ν key G γ α c U D V t a hj b.2, PMF.pure_bind, if_pos e]
    dsimp only
    rw [Option.elim_some, lawWith_seq, law_show, PMF.pure_bind, still_places, places_released]
    rfl
theorem right_fail (h : ∀ o, ¬ Passes C' γ D W.holds j n i k o) :
    lawWith (codeBy C C' Q ν key G γ α c) (showing C' j n i k W f) ((U, D, V), t) = .pure ((none, W), (U, D, V), t) := by
  rw [showing, lawWith_seq, law_core, PMF.pure_bind]
  dsimp only
  rw [show D.still.seen j n = D.seen j n from rfl]
  cases a : D.seen j n with
  | none => rfl
  | some o =>
    rw [Option.elim_some]
    by_cases b : (j, n) ∈ W.holds ∧ i.val < o.sent
    swap
    · rw [if_neg b]; rfl
    rw [if_pos b]
    by_cases hj : j ∈ C'
    · rw [if_pos hj, pure_bind, if_neg fun e => h o ⟨a, b, by rw [e, still_accept]; exact accept_mem hj _ _ _⟩]; rfl
    · rw [if_neg hj, lawWith_seq, law_peek C C' Q ν key G γ α c U D V t a hj b.2, PMF.pure_bind, if_neg fun e => h o ⟨a, b, e⟩]; rfl

/-- A showing changes no named point, and the view of a body has the positions of its list. -/
theorem placesAt_past (D : X.Core) (V : Vault p) {u v : View p} (e : u.list = v.list) (c : Chal) :
    placesAt C' key (past C' γ D j n i k).desk V u i c j = placesAt C' key D.desk V v i c j := by
  simp only [placesAt, Ends.position_list e]; rfl
theorem mailed_past {D : X.Core} {V : Vault p} {mail} (h : Mailed C C' key γ α D V mail) (b : Booked C D) :
    Mailed C C' key γ α (past C' γ D j n i k) V mail := h.grows b (Grows.shown D.desk V j n i k) rfl
end Showing
open Showing

theorem matches_lanes (fine : X.Fine C C' ε) (j n i k s) : Matches C C' Q ν key G γ α c (.inr (.late (.lanes j n i k s))) := by
  rintro ⟨⟨U, W, V⟩, t⟩ ⟨⟨W', mail⟩, u⟩ ⟨⟨e₁, e₂⟩, m⟩ sound
  dsimp only at e₁ e₂ m sound
  subst e₁ e₂
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  by_cases h : ∃ o, Passes C' γ W.toCore W.holds j n i k o
  · obtain ⟨o, h⟩ := h
    rw [left_pass h, lawWith_map, lawWith_map, right_pass (W := { W with toCore := {} }) U V t _ fine.ok.rings h, lawWith_map, (gives_asked G γ _ _).seq,
      (gives_drawnLate C C' Q ν key G γ α c _).seq, placesAt_past _ _ (bodyView_list o.view i)]
    simp only [lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, ⟨rfl, rfl⟩, mailed_past m sound.toBooked⟩
  · rw [left_fail (not_exists.1 h), lawWith_map, right_fail (W := { W with toCore := {} }) U V t _ (not_exists.1 h)]
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, ⟨rfl, rfl⟩, m⟩

theorem matches_places (fine : X.Fine C C' ε) (j n i k) : Matches C C' Q ν key G γ α c (.inr (.late (.places j n i k))) := by
  rintro ⟨⟨U, W, V⟩, t⟩ ⟨⟨W', mail⟩, u⟩ ⟨⟨e₁, e₂⟩, m⟩ sound
  dsimp only at e₁ e₂ m sound
  subst e₁ e₂
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  by_cases h : ∃ o, Passes C' γ W.toCore W.holds j n i k o
  · obtain ⟨o, h⟩ := h
    rw [left_pass h, lawWith_map, lawWith_map, right_pass (W := { W with toCore := {} }) U V t _ fine.ok.rings h, lawWith_map, placesAt_past _ _ rfl]
    simp only [lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, ⟨rfl, rfl⟩, mailed_past m sound.toBooked⟩
  · rw [left_fail (not_exists.1 h), lawWith_map, right_fail (W := { W with toCore := {} }) U V t _ (not_exists.1 h)]
    simp only [PMF.pure_map]
    exact Coupled.pure ⟨rfl, ⟨rfl, rfl⟩, m⟩

end RobustTables.After
