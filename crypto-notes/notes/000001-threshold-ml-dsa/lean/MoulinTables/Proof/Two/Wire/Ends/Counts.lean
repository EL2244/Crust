import MoulinTables.Proof.Two.Wire.Ends.Defs
import MoulinCores.Proof.Many

/-! # Counts of calls: the caller of the board -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends
open Common Common.KeyOnly Function Classical
open Finset (univ)
open MoulinCores (Costs costs_iff)
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)

theorem costs_early {X : Type} {Y : X → Type} {c : X → ℕ} {g : Bytes → Prog X Y Out} (hg : ∀ z, Costs c (g z) 0) (key : Key) (d : Code p α)
    (V : Vault p) : Costs c (d.serve (early g key) V) 0 := by
  refine Costs.serve (c := fun _ => 0) ?_ (Costs.zero d 0) V
  rintro (z | z) V
  · exact (hg z).map
  · exact Costs.ite (Costs.sample _ _) trivial
theorem outer_eq (A : Player R (Bytes × Sig)) : outer C C' Q A = sample (ideal Stock.key) >>= fun key => A.serve (outerHost C C' Q key) {} >>= fun r =>
    (fun b => b ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed) <$> (accepts call 55 key.pub.pk r.1.1 r.1.2 : P Prop).via
      fun z => post (.inl z) := by
  rw [outer]
  refine congrArg _ (funext fun key => congrArg _ (funext fun r => ?_))
  rw [via_accepts', ← bind_pure_comp]; simp only [via_call]
theorem costs_outer {c : Bytes ⊕ Post R → ℕ} {c' : Bytes ⊕ Move R → ℕ} (h₀ : ∀ z, c (.inl z) = 0) (h₁ : ∀ j l J, c (.inr (.send j l J)) = 0)
    (h₂ : ∀ z, c (.inr (.hash z)) ≤ c' (.inr (.hash z))) (h₃ : ∀ j a k n i, c (.inr (.show j a k)) ≤ c' (.inr (.show j n i k)))
    {A : Player R (Bytes × Sig)} {n} (hA : Costs c' A n) : Costs c (outer C C' Q A) n := by
  have hz (z) : Costs c (post (R := R) (.inl z)) 0 := Costs.call (h₀ z).le
  have hs (j l J) : Costs c (post (R := R) (.inr (.send j l J))) 0 := Costs.call (h₁ ..).le
  rw [outer_eq]
  refine (Costs.sample _ 0).bind (fun key => Costs.bind (Costs.serve ?_ hA _)
    (fun r => (Costs.via (c := fun _ => 0) hz (Costs.zero _ 0)).map) (b := 0) le_rfl) (by omega)
  rintro (z | z | ⟨j, a⟩ | ⟨j, n, i, k⟩ | ⟨x, named⟩) s
  · exact (hz z).map.le (Nat.zero_le _)
  · exact (Costs.call (h₂ z)).map
  · refine Costs.le (a := 0) (Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => Costs.ite ?_ trivial) le_rfl) trivial) (Nat.zero_le _)
    have tail (y : Name → p.Party → Pair) (f : _ → (Move.commit (R := R) j a).Reply × State R) :
        Costs c (post (R := R) (.inr (.send j (.commit a) (commitJob key s.desk s.vault (y a) a))) >>= fun u => pure (f u)) 0 :=
      (hs ..).bind (b := 0) (fun _ => trivial) le_rfl
    exact Costs.ite (tail ..) ((Costs.sample _ 0).map.bind (b := 0) (fun _ => tail ..) le_rfl)
  · simp only [outerHost, outerMove]
    cases s.desk.sentAt j n i with
    | none => trivial
    | some a => exact (Costs.call (h₃ ..)).bind (b := 0) (fun _ => Costs.ite (costs_early hz key _ _).map trivial) le_rfl
  · refine Costs.le (a := 0) (Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => ?_) le_rfl) trivial) (Nat.zero_le _)
    dsimp only
    cases (s.desk.note named o.1.2 x o.1.1).2 with
    | none => trivial
    | some m => exact (costs_early hz key _ _).bind (b := 0) (fun _ => (hs ..).map) le_rfl
theorem partCounts : PartCounts := fun _ _ C C' Q A h h' m hA => by
  refine ⟨costs_iff.1 (costs_outer C C' Q ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.1)), costs_iff.1 (costs_outer C C' Q ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.2))⟩
  all_goals intros; first | rfl | exact Nat.zero_le _

end MoulinTables.Two.Wire.Ends
