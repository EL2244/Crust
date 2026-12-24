import RobustTables.Proof.After.Plan
import MoulinTables.Proof.Wire.Ends.Counts

/-! # The calls of the translator after the message -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
open MoulinCores (Costs costs_iff)
open MoulinTables.Wire.Ends (Tally.each Tally.mapM)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party)

theorem costs_aside {Q Z α : Type} {A : Q → Type} {V : Z → Type} {c : Q → ℕ} (ν : (z : Z) → PMF (V z)) {d : Prog (Q ⊕ Z) (Two A V) α} {n}
    (h : Costs (Sum.elim c fun _ => 0) d n) : Costs c (aside ν d) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map

/-- Costs in the low game: at most `a` for a test on a key, and at most `b` for a call that may reach the ideal steps. -/
structure Priced (c : Bytes ⊕ X.Low → ℕ) (a b : ℕ) : Prop where
  core : c (.inr .core) = 0
  hash : ∀ z, c (.inr (.wire (.hash z))) ≤ a
  probe : ∀ v i j k, c (.inr (.probe v i j k)) ≤ a
  shows : ∀ j n i k, c (.inr (.wire (.show j n i k))) ≤ a + b
  peek : ∀ j n i k, c (.inr (.peek j n i k)) ≤ a + b
  call : ∀ x named, c (.inr (.wire (.call x named))) ≤ b
  commit : ∀ j x, c (.inr (.wire (.commit j x))) ≤ b
  reveal : ∀ y, c (.inr (.reveal y)) ≤ b
/-- The tables of the translator cost nothing. -/
abbrev priv (c : Bytes ⊕ X.Low → ℕ) : ((Bytes ⊕ X.Low) ⊕ X.After) ⊕ Spot p → ℕ := Sum.elim (Sum.elim c fun _ => 0) fun _ => 0

section
variable {c : Bytes ⊕ X.Low → ℕ} {a b : ℕ}
theorem costs_low {x : X.Low} {n} (h : c (.inr x) ≤ n) : Costs (priv c) (low x) n := ⟨h, fun _ => trivial⟩
theorem costs_late (z : X.Late) (n) : Costs (priv c) (drawnLate z) n := ⟨Nat.zero_le _, fun _ => trivial⟩
theorem costs_masks (d : X.Dispute) (n) : Costs (priv c) (drawnMasks d) n := ⟨Nat.zero_le _, fun _ => trivial⟩
theorem costs_ownTag (j v i) (k : X.Keyed) (n) : Costs (priv c) (ownTag C' j v i k) n :=
  Costs.ite (costs_late _ _) ⟨Nat.zero_le _, fun _ => trivial⟩
theorem costs_tags (σ : Setting X.R) (s j l) : Costs (priv c) (tags C' (ownTag C' j) σ s j l) 0 := by
  cases l with
  | step v =>
    have tail {β : Type} (f : _ → β) : Costs (priv c) ((each 16 fun i : Fin 16 => if Released v i then do
        let t₀ ← ownTag C' j v i (.seed false ((σ.kit v i).seeds C' (s.2 i) j).1); let t₁ ← ownTag C' j v i (.seed true ((σ.kit v i).accept C' (s.2 i) j))
        pure fun b => if b then t₁ else t₀
      else pure (0 : Bool → Tag)) >>= fun k => pure (f k)) 0 :=
      Costs.bind (a := 16 * 0) (b := 0) (Tally.each fun i => Costs.ite ((costs_ownTag C' _ _ _ _ 0).bind (b := 0)
        (fun _ => (costs_ownTag C' _ _ _ _ 0).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl) trivial) (fun _ => trivial) le_rfl
    exact Costs.ite ((costs_ownTag C' _ _ _ _ 0).bind (b := 0) (fun _ => tail _) le_rfl) (tail _)
  | _ => trivial
variable (h : Priced c a b)
include h
theorem costs_showing {β : Type} (j n i k) (W : X.Held) {f : Open p → Vec 5 Fq → X.AfterCode (β × X.Held)} (hf : ∀ o z, Costs (priv c) (f o z) 0) :
    Costs (priv c) (showing C' j n i k W f) (17 * a + 2 * b) := by
  refine (costs_low h.core.le).bind (b := 17 * a + 2 * b) (fun D => ?_) (by omega)
  cases D.seen j n with
  | none => trivial
  | some o =>
    have tail (z : Option (Vec 5 Fq)) : Costs (priv c) (z.elim (pure (none, W)) fun z => do
        let _ ← low (.wire (.show j n i k))
        (fun r => (some r.1, r.2)) <$> f o (places C' (D.desk.at' none) (D.desk.at' (some (.attempt (position o.view i).attempt))) 0 z (o.chals.getD i 0) j))
        (a + b) := by
      cases z with
      | none => trivial
      | some z => exact (costs_low (h.shows ..)).bind (b := 0) (fun _ => (hf ..).map) le_rfl
    exact Costs.ite (Costs.ite ((tail _).le (by omega)) ((costs_low (h.peek ..)).bind tail (by omega))) trivial
theorem costs_step (x : X.Step) (s : X.Held × Mail X) : Costs (priv c) (afterStep C C' x s) (if x.Tries then a else 17 * a + 2 * b) := by
  obtain ⟨W, mail⟩ := s
  cases x with
  | hash z => exact (costs_low (h.hash z)).map
  | ask z =>
    cases z with
    | tag v i j k =>
      exact (costs_low (h.probe ..)).bind (b := 0) (fun _ => Costs.map (Costs.ite (costs_ownTag C' ..) (costs_late ..))) le_rfl
    | _ => exact (costs_late ..).map
  | masks d => exact (costs_masks ..).map
  | pads l e => exact Costs.ite (costs_late ..).map trivial
  | probe v i j k => exact (costs_low (h.probe ..)).map
  | call x named =>
    refine Costs.ite ((costs_low (h.call ..)).bind (b := 0) (fun r => ?_) (by show b + 0 ≤ 17 * a + 2 * b; omega)) trivial
    split
    · exact (costs_low h.core.le).bind (b := 0) (fun _ => (costs_late _ 0).bind (b := 0)
        (fun _ => (costs_tags C' ..).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl) le_rfl
    · trivial
  | «show» j n i k => exact (costs_low ((h.shows ..).trans (by show a + b ≤ 17 * a + 2 * b; omega))).map
  | dispute j n t dl ch =>
    refine (costs_low h.core.le).bind (b := 17 * a + 2 * b) (fun D => ?_) (by show 0 + _ ≤ 17 * a + 2 * b; omega)
    cases D.seen j n with
    | none => trivial
    | some o =>
      refine Costs.ite (Costs.ite (Costs.le (a := b + 16 * a) ?_ (by omega)) (Costs.ite (Costs.le (a := b + 16 * a) ?_ (by omega))
        ((costs_low (h.probe ..)).bind (b := b + 16 * a) (fun _ => ?_) (by omega)))) trivial
      all_goals
        refine Costs.ite ((costs_low (h.call ..)).bind (fun _ => (costs_late _ 0).bind (fun _ => (costs_masks _ 0).bind (fun _ =>
          Costs.bind (a := 0) (Costs.map ((Tally.mapM (a := 0) (fun _ => (costs_late _ 0).map) _).le (by simp))) (fun _ =>
            Costs.bind (a := 16 * a) (b := 0) (Tally.each fun _ => Costs.ite (costs_low (h.hash _)) trivial) (fun _ => by trivial) le_rfl)
          (zero_add _).le) (zero_add _).le) (zero_add _).le) le_rfl) trivial
  | sign j n l => trivial
  | pair j l d ψ ψ' => exact Costs.ite (costs_masks ..).map trivial
  | lanes j n i k s => exact (costs_showing C' h _ _ _ _ _ fun _ _ => (costs_late _ 0).bind (b := 0) (fun _ => by trivial) le_rfl).map
  | places j n i k => exact (costs_showing C' h _ _ _ _ _ fun _ _ => by trivial).map
  | dismiss j n => trivial
  | judge j y =>
    refine Costs.ite ((costs_low h.core.le).bind (b := 0) (fun D => ?_) (Nat.zero_le _)) trivial
    cases y with
    | lanes => exact (costs_late _ 0).bind (b := 0) (fun _ => trivial) le_rfl
    | row => exact (costs_late _ 0).bind (b := 0) (fun _ => (costs_masks _ 0).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl
theorem costs_after {β : Type} {c' : Bytes ⊕ X.Mid → ℕ} (h₀ : ∀ z, c (.inl z) ≤ c' (.inl z))
    (h₁ : ∀ x : X.Step, (if x.Tries then a else 17 * a + 2 * b) ≤ c' (.inr (.late x))) (h₂ : ∀ j x, b ≤ c' (.inr (.commit j x)))
    (h₃ : ∀ y, b ≤ c' (.inr (.reveal y))) {A : X.MidPlayer β} {n} (hA : Costs c' A n) : Costs c (after C C' A) n := by
  refine Costs.map (costs_aside _ (costs_aside _ (Costs.serve ?_ hA _)))
  rintro (z | x | ⟨j, x⟩ | _ | y) s
  · exact Costs.map (p := lift (lift (call _))) ⟨h₀ z, fun _ => trivial⟩
  · exact (costs_step C C' h x s).le (h₁ x)
  · exact (costs_low ((h.commit ..).trans (h₂ ..))).map
  · exact (costs_low (h.core.trans_le (Nat.zero_le _))).map
  · exact (costs_low ((h.reveal _).trans (h₃ _))).map
end

theorem counts : Counts := fun _ _ C C' _ A h h' m hA => by
  refine ⟨costs_iff.1 (costs_after C C' (a := 0) (b := 0) ?_ ?_ ?_ ?_ ?_ (costs_iff.2 hA.1)),
    costs_iff.1 (costs_after C C' (a := 1) (b := 0) ?_ ?_ ?_ ?_ ?_ ((costs_iff.2 hA.2.1).add ((costs_iff.2 hA.2.2).times 17))),
    costs_iff.1 (costs_after C C' (a := 0) (b := 1) ?_ ?_ ?_ ?_ ?_ ((costs_iff.2 hA.2.2).times 2))⟩
  all_goals first
    | (constructor <;> intros <;> simp)
    | (intro x; dsimp only; cases x.Tries <;> simp)
    | (intros; simp)

end RobustTables.After
