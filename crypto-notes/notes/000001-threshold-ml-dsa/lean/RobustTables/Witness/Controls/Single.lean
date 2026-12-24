import RobustTables.Witness.Controls.Met

/-! # Control: points of single keys are sent for audited attempts alone -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p}

/-- Asks each party of the list for its points of the single keys of an attempt. -/
def singles (a : Name) : List p.Party → X.Player (p.Party → X.Keys)
  | [] => pure 0
  | j :: l => do let y ← act (.single j a); let z ← singles a l; pure (update z j (y.getD 0))
/-- The keys that the points of the parties in `S` give. -/
def keysFrom (S : Finset p.Party) (a : Name) : X.Player X.Keys := do
  let y ← singles a S.toList
  pure fun o => ∑ j ∈ S, X.R.ptsK.weight 0 S j * y j o

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {F : X.Front} {W : X.Held} {V : Vault p} {ε : ℝ} {a : Name}
theorem singles_given (drop : ¬ r.singles) (l : List p.Party) : Ends r C C' Q G key
    (fun z _ => ∀ j ∈ l, z j = keyPoints C' (F.points a) a (G.ahead (.inr a)) j) (singles a l) (F, W, V) := by
  induction l generalizing F with
  | nil => exact ends_pure (by simp)
  | cons j l ih =>
    refine ends_gives (a := some (keyPoints C' (F.points a) a (G.ahead (.inr a)) j)) (s' := (F.tell j (.keys a _), W, V))
      (by simp only [moveBy, drop, false_imp_iff, if_true]; rfl) (ends_then ih fun z _ _ _ h => ends_pure fun i hi => ?_)
    by_cases e : i = j
    · simp [e]
    · rw [update_of_ne e]; exact h i (by simpa [e] using hi)
theorem singles_refused (keep : r.singles) (h : ∀ j, ¬ F.Audits j a) (l : List p.Party) :
    Ends r C C' Q G key (fun z s => z = 0 ∧ s = (F, W, V)) (singles a l) (F, W, V) := by
  induction l with
  | nil => exact ends_pure ⟨rfl, rfl⟩
  | cons j l ih =>
    refine ends_gives (a := none) (by simp only [moveBy, keep, h, imp_false, not_true, if_false]; rfl)
      (ends_then ih fun z _ _ _ h => ends_pure ⟨by simp [h.1], h.2⟩)

/-- **If single keys are sent for each attempt, all noise keys and term keys open,** those of honest pairs among them. The script runs from any state, so also
from the first one, or after the Commit on `a`. It asks more parties than `C⁺` has. Under the true rule all its requests are refused while nobody audits `a`. -/
theorem singles_played (hR : X.R.Ok ε) {S : Finset p.Party} (hS : #C' < #S) (a : Name) (s : X.State) :
    (∀ y ∈ (fixed G.all (runBy { singles := False } C C' Q key (keysFrom S a) s)).support, ∀ o ∈ owners a, y.1 o = (G.ahead (.inr a) : X.Keys) o) ∧
    ((∀ j, ¬ s.1.Audits j a) → ∀ y ∈ (fixed G.all (runBy {} C C' Q key (keysFrom S a) s)).support, y = (0, s)) := by
  obtain ⟨F, W, V⟩ := s
  refine ⟨show Ends _ _ _ _ _ _ (fun (z : X.Keys) _ => ∀ o ∈ owners a, z o = (G.ahead (.inr a) : X.Keys) o) _ _ from
      ends_then (singles_given (r := { singles := False }) id _) fun z _ _ _ h => ends_pure fun o ho => ?_,
    fun h => show Ends _ _ _ _ _ _ (fun (z : X.Keys) s => (z, s) = (0, F, W, V)) _ _ from
      ends_then (singles_refused (r := {}) trivial h _) fun z _ _ _ e => ends_pure ?_⟩
  · refine (sum_congr rfl fun j hj => ?_).trans ((Points.shares_fill hR.zero.1 Set.univ C' _ (F.points a · o)).interpolate (Set.subset_univ _) hS)
    rw [h j (mem_toList.2 hj), keyPoints, if_pos ho]
  · rw [e.1, e.2]; exact Prod.ext (funext fun o => by simp) rfl
/-- **Among four holders, with party 3 corrupt, the term key of the honest pair 0 and 1 opens** from the first state, on the points of parties 0 and 3. -/
theorem singles_met : ∃ X : Firm four, X.Fine {3} {3} (MoulinCores.bits 256) ∧ ¬ Meets ({3} : Finset four.Party) s(0, 1) ∧ ∀ (G : Fix X) key Q a,
    ∀ y ∈ (fixed G.all (runBy { singles := False } {3} {3} Q key (keysFrom {0, 3} a) ({}, {}, {}))).support,
      y.1 (.inr s(0, 1)) = (G.ahead (.inr a) : X.Keys) (.inr s(0, 1)) :=
  let ⟨X, _, ok, _⟩ := four_met
  ⟨X, ok, by simp [Meets], fun _ _ _ a y hy => (singles_played ok.ok.rings (by decide) a _).1 y hy _ (by simp [owners, members])⟩

end RobustTables.Witness.Controls
