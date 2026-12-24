import RobustTables.Proof.Ends.Plan

/-! # Counts of calls: the caller of the board and the translator to the base game -/
noncomputable section
namespace RobustTables.Ends
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Function Classical
open MoulinTables.Wire.Ends (State post early commitJob outerMove Brief costs_relay costs_aside costs_early costs_look costs_secrets leaves_via)
open MoulinCores (Costs costs_iff)
open Firm Boards
namespace Tallies
variable {p : Profile} {X : Firm p} {α : Type} (N : Drawing X.R) (C C' : Finset p.Party) (Q : ℕ) (key : Key)

/-! ## The caller of the board -/
/-- Calls of the hash on keys and showings count once. -/
def weight : Wire.Move X.R → ℕ | .hash _ | .show .. => 1 | _ => 0
def price : Bytes ⊕ Post X.R → ℕ | .inr (.hash _) | .inr (.show ..) => 1 | _ => 0
theorem costs_by (x : Wire.Move X.R) (s : State X.R) : Costs price (outerBy N C C' Q key x s) (weight x) := by
  have hz (z) : Costs price (post (R := X.R) (.inl z)) 0 := Costs.call le_rfl
  have hs (j l J) : Costs price (post (R := X.R) (.inr (.send j l J))) 0 := Costs.call le_rfl
  rcases x with z | ⟨j, a⟩ | ⟨j, n, i, k⟩ | ⟨x, named⟩
  · exact (Costs.call le_rfl).map
  · refine Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => Costs.ite ?_ trivial) le_rfl) trivial
    have tail (y : Name → p.Party → Pair) (f : _ → (Wire.Move.commit (R := X.R) j a).Reply × State X.R) :
        Costs price (post (R := X.R) (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a))) >>= fun u => pure (f u)) 0 :=
      (hs ..).bind (b := 0) (fun _ => trivial) le_rfl
    exact Costs.ite (tail ..) ((Costs.sample _ 0).map.bind (b := 0) (fun _ => tail ..) le_rfl)
  · simp only [outerBy, outerMove]
    cases s.desk.kitAt j n i with
    | none => trivial
    | some κ =>
      cases s.body j n i with
      | none => trivial
      | some v => exact (Costs.call le_rfl).bind (b := 0) (fun _ => Costs.ite (costs_early hz key _ _).map trivial) le_rfl
  · refine Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => ?_) le_rfl) trivial
    dsimp only
    cases (s.desk.note named o.1.2 x o.1.1).2 with
    | none => trivial
    | some m => exact (hs ..).map
theorem costs_raise {c : Caller X.R α} {n} (h : Costs price c n) : Costs (fun x => (tries x).toNat) (raise c) n := by
  refine Costs.via ?_ h
  rintro (z | _ | _ | _) <;> exact Costs.call le_rfl
theorem costs_outer {c : Bytes ⊕ X.Low → ℕ} (h₁ : ∀ x, weight x ≤ c (.inr (.wire x))) (h₂ : ∀ v i j k, 1 ≤ c (.inr (.probe v i j k)))
    (h₃ : ∀ j n i k, 1 ≤ c (.inr (.peek j n i k))) {A : X.LowPlayer α} {n} (hA : Costs c A n) (test : X.Test α) :
    Costs (fun x => (tries x).toNat) (outer N C C' Q key A test) n := by
  have hz (z) : Costs (fun x => (tries x).toNat) (post' (X := X) (.inl z)) 0 := Costs.call le_rfl
  have one (y : Post' X) {n} (h : 1 ≤ n) : Costs (fun x => (tries x).toNat) (post' (X := X) (.inr y)) n := Costs.call ((Bool.toNat_le _).trans h)
  refine Costs.bind (Costs.serve ?_ hA _) (fun r => Costs.via (c := fun _ => 0) hz (Costs.zero _ 0)) (b := 0) le_rfl
  rintro (z | x | ⟨v, i, j, k⟩ | _ | ⟨j, m, i, k⟩ | y) ⟨U, S, s⟩
  · exact (hz z).map.le (Nat.zero_le _)
  · exact Costs.ite ((costs_raise (costs_by N C C' Q key x s)).map.le (h₁ x)) trivial
  · exact (one _ (h₂ v i j k)).map
  · trivial
  · refine Costs.map ?_
    cases S j m with
    | none => trivial
    | some o =>
      refine Costs.ite ?_ trivial
      cases s.body j m i with
      | none => trivial
      | some v => exact (one _ (h₃ j m i k)).map
  · trivial

/-! ## The translator -/
variable {c : Bytes ⊕ Base p → ℕ} {u w : ℕ} (hu : ∀ z, c (.inl z) ≤ u) (hw : ∀ x, c (.inr x) ≤ w)
theorem after_desk (W : X.Core) (D : Desk X.R) (x : Wire.Move X.R) (r) : (W.after D x r).desk = D := by cases x <;> rfl
theorem costs_base {x n} (h : c x ≤ n) : Costs (Sum.elim c fun _ => 0) (base (X := X) x) n := by
  rw [base, lift, via_call]; exact Costs.call h
include hu hw
theorem costs_relayed {d : Relay X.R α} {n} (h : Costs (Sum.elim (Sum.elim (fun _ => u) fun _ => w) fun _ => 0) d n) :
    Costs (Sum.elim c fun _ => 0) (relayed d) n := by
  refine Costs.via ?_ h
  rintro ((z | y) | z)
  exacts [costs_base (hu z), costs_base (hw _), costs_look z]
/-- A move on messages, with any record after it. -/
theorem costs_wire (x : Wire.Move X.R) (W : X.Core) (M : Notes X.R) (h : Brief W.desk.book) (U : Spare) {n : ℕ}
    (hn : (∀ z, x ≠ .hash z) → 544 * u + 33 * w ≤ n) :
    let d := (fun r => (r.1, U, W.after r.2.1 x r.1, r.2.2)) <$> relayed (relay C C' Q x (W.desk, M))
    Costs (Sum.elim c fun _ => 0) d n ∧ Leaves (Brief ·.2.2.1.desk.book) d := by
  by_cases hx : ∀ z, x ≠ .hash z
  · obtain ⟨a, b⟩ := costs_relay C C' Q (c := Sum.elim (fun _ => u) fun _ => w) (fun _ => le_rfl) (fun _ => le_rfl) x hx (W.desk, M) h
    refine ⟨(costs_relayed hu hw a).map.le (hn hx), Wire.Ends.leaves_bind (f := fun r => pure _) (leaves_via _ b) fun r hr => ?_⟩
    show Brief (W.after r.2.1 x r.1).desk.book
    rwa [after_desk]
  · obtain ⟨z, rfl⟩ : ∃ z, x = .hash z := by simpa using hx
    refine ⟨(costs_relayed hu hw (Costs.map ?_)).map, Wire.Ends.leaves_bind (P := fun r => Brief r.2.1.book) (f := fun r => pure _)
      (leaves_via _ (Wire.Ends.Tally.mapped _ fun _ => h)) fun r hr => show Brief r.2.1.book from hr⟩
    cases M.set z with
    | none => exact (costs_look _).le (Nat.zero_le _)
    | some v => trivial
theorem costs_lower {c' : Bytes ⊕ X.Low → ℕ} (h₁ : ∀ z, u ≤ c' (.inl z)) (h₂ : ∀ x, (∀ z, x ≠ .hash z) → 544 * u + 33 * w ≤ c' (.inr (.wire x)))
    (h₃ : ∀ j n i k, w ≤ c' (.inr (.peek j n i k))) (h₄ : ∀ y, w ≤ c' (.inr (.reveal y))) {A : X.LowPlayer α} {n} (hA : Costs c' A n) :
    Costs c (lower C C' Q A) n := by
  refine Costs.map (costs_aside (Wire.Ends.Tally.serve (I := fun s : Spare × X.Core × Notes X.R => Brief s.2.1.desk.book) ?_ hA _ nofun))
  rintro (z | x | ⟨v, i, j, k⟩ | _ | ⟨j, m, i, k⟩ | y) ⟨U, W, M⟩ h
  · exact ⟨Costs.map (costs_base ((hu z).trans (h₁ z))), Wire.Ends.Tally.mapped _ fun _ => h⟩
  · cases x with
    | call x named =>
      simp only [lowerMove]
      split
      · exact costs_wire C C' Q hu hw _ W M h _ (h₂ _)
      · exact ⟨trivial, h⟩
    | _ => exact costs_wire C C' Q hu hw _ W M h _ (h₂ _)
  · simp only [lowerMove, probed]
    have := costs_secrets (R := X.R) (Y := Two (fun _ => Out) Base.Reply) (c := c) (.step v)
    generalize secretsOf (R := X.R) (A := Two (fun _ => Out) Base.Reply) (.step v) = d at this
    exact ⟨this.map.map.le (Nat.zero_le _), Wire.Ends.Tally.mapped _ fun _ => h⟩
  · exact ⟨trivial, h⟩
  · refine ⟨Costs.map ?_, Wire.Ends.Tally.mapped _ fun _ => h⟩
    simp only [peeked]
    cases W.seen j m with
    | none => trivial
    | some o =>
      exact Costs.ite ((costs_look _).bind (fun _ => Costs.ite (Costs.ite (costs_base ((hw _).trans (h₃ ..))) trivial) trivial) (zero_add _).le) trivial
  · exact ⟨Costs.map (costs_base ((hw _).trans (h₄ y))), Wire.Ends.Tally.mapped _ fun _ => h⟩
end Tallies
open Tallies

theorem partCounts : PartCounts := fun _ _ C C' Q _ A h h' m hA => by
  refine ⟨fun N key test => costs_iff.1 (costs_outer N C C' Q key (fun x => ?_) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (costs_iff.2 hA.2.1) test),
    costs_iff.1 (costs_lower C C' Q (u := 1) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ (fun _ _ _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
      ((costs_iff.2 hA.1).add ((costs_iff.2 hA.2.2).times 544))),
    costs_iff.1 (costs_lower C C' Q (u := 0) (w := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.zero_le _) ?_ ?_ ?_
      ((costs_iff.2 hA.2.2).times 33))⟩
  · cases x <;> exact le_rfl
  · intros; simp
  · intro x hx; cases x <;> first | exact (hx _ rfl).elim | simp
  · intro x hx; cases x <;> first | exact (hx _ rfl).elim | simp
  · intros; simp
  · intros; simp

end RobustTables.Ends
