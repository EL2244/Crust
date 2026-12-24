import RobustTables.Proof.Rate.Down.Host

/-! # Moves of the translator other than Commit never call the ideal Commit -/
noncomputable section
namespace RobustTables.Rate.Down
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Ends
open MoulinTables.Wire.Ends (costs_look costs_secrets costs_fake)
open MoulinTables.Wire.Ends.Relay (relay_call)
open MoulinCores (Costs)
open MoulinCores.Wire.Relay (both)
variable {p : Profile} {X : Firm p} {α : Type} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (D : Draws p)

theorem lower_quiet {c : X.LowerCode α} (hc : Costs (Sum.elim asks fun _ => 0) c 0) (u) :
    lawWith (both Table.law (hostBy g C C' Q key D)) c u = lawWith (both Table.law (baseHost C C' Q key g)) c u := by
  refine law_quiet ?_ hc u
  rintro (x | z) e s
  · simp only [both, hostBy_eq g C C' Q key D x e]
  · rfl
/-- A call of the ideal Commit costs one. -/
def passes : Bytes ⊕ Call p → ℕ | .inr (.commit ..) => 1 | _ => 0
theorem relayed_quiet {c : Relay X.R α} (hc : Costs (Sum.elim passes fun _ => 0) c 0) : Costs (Sum.elim asks fun _ => 0) (relayed c) 0 := by
  refine Costs.via ?_ hc
  rintro ((z | y) | z)
  · exact Costs.call le_rfl
  · exact Costs.call (by cases y <;> exact le_rfl)
  · exact Costs.call le_rfl
/-- Code that the base game lets pass when all items are revealed makes no call of Commit. -/
theorem of_price {c : Relay X.R α} (hc : Costs (Sum.elim (Base.price ⟨∅, Set.univ⟩) fun _ => 0) c 0) : Costs (Sum.elim passes fun _ => 0) c 0 := by
  refine hc.mono ?_ le_rfl
  rintro ((z | y) | z)
  · exact le_rfl
  · cases y <;> first | exact Nat.zero_le _ | simp [passes, Base.price, Spare.Lets]
  · exact le_rfl
theorem relay_quiet (x : Wire.Move X.R) (hx : ∀ j a, x ≠ .commit j a) (W : Desk X.R) (M : Notes X.R) :
    Costs (Sum.elim passes fun _ => 0) (relay C C' Q x (W, M)) 0 := by
  cases x with
  | hash z =>
    refine Costs.map ?_
    cases M.set z with
    | none => exact costs_look _
    | some v => trivial
  | commit j a => exact (hx j a rfl).elim
  | «show» j n i c =>
    simp only [Wire.relay]
    cases W.kitAt j n i with
    | none => trivial
    | some κ =>
      refine Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.ite (Costs.bind (a := 0) (b := 0) (Costs.call le_rfl)
        (fun _ => (of_price (Base.free_copy ..)).map) le_rfl) ?_) le_rfl
      trivial
  | call y named =>
    by_cases l : W.Admits y
    swap
    · rw [Wire.relay, if_neg l]; trivial
    rw [relay_call C C' Q l]
    refine Costs.bind (a := 0) (b := 0) (Costs.call (by cases y <;> first | exact le_rfl | exact l.elim)) (fun a =>
      Costs.bind (a := 0) (b := 0) (of_price (Base.free_copy ..)) (fun o => ?_) le_rfl) le_rfl
    dsimp only
    cases (W.note named o.2 y (if Late y then o.1 else a)).2 with
    | none => trivial
    | some m => exact (of_price (Base.free_send ..)).map
theorem host_quiet (x : Bytes ⊕ X.Low) (hx : ∀ j a, x ≠ .inr (.wire (.commit j a))) (s) : Costs (Sum.elim asks fun _ => 0) (lowerHost C C' Q x s) 0 := by
  obtain ⟨U, W, M⟩ := s
  rcases x with z | x | _ | _ | ⟨j, n, i, k⟩ | y
  · exact Costs.map (Costs.call le_rfl)
  · rw [lowerHost, lowerMove_wire]
    exact Costs.ite (relayed_quiet (relay_quiet C C' Q x (fun j a e => hx j a (by rw [e])) _ _)).map trivial
  · exact Costs.map (Costs.map (costs_secrets _))
  · trivial
  · refine Costs.map ?_
    unfold peeked
    cases W.seen j n with
    | none => trivial
    | some o =>
      exact Costs.ite (Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.ite (Costs.ite (Costs.call le_rfl) trivial) trivial) le_rfl) trivial
  · exact Costs.map (Costs.call le_rfl)
theorem lowerOn_eq (x : Bytes ⊕ X.Low) (hx : ∀ j a, x ≠ .inr (.wire (.commit j a))) (u) : lowerOn g C C' Q key D x u = lowerBy g C C' Q key x u := by
  simp only [lowerOn, lowerBy, under, lower_quiet g C C' Q key D (host_quiet C C' Q x hx _)]
theorem aboveOf_eq (N : Drawing X.R) (h) (x : Bytes ⊕ X.Low) (hx : ∀ j a, x ≠ .inr (.wire (.commit j a))) (u) :
    aboveOf g N C C' Q key h x u = aboveOf g (exact C') C C' Q key h x u := by
  rcases x with z | (_ | ⟨j, a⟩ | _ | _) | _ | _ | _ | _ <;> first | rfl | exact (hx j a rfl).elim

end RobustTables.Rate.Down
