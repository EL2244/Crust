import Refine.FrazilRobust.Proof.Verifies.Books
/-! # Lists keep their message, and a pass signs it -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Tasks
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine.keys (Terms)
open Common (Bytes Vec)
variable {g : Group} {t : Terms} {μ : Option Bytes} {β : Option (Course × Got)} {m : ℕ} {O : Office} {c : Course}

theorem opening_mu (got) : (c.opening g got).1.mu = c.mu := by
  unfold Course.opening
  extract_lets y
  split
  · rfl
  · exact fold (P := fun x : Course × _ => x.1.mu = c.mu) rfl fun _ _ k => by split <;> exact k
theorem signature_ok {z σ} (e : c.signature g z = some σ) :
    Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (bytes g.pk.val) c.mu σ = some true := by
  obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
  simpa using (Option.filter_eq_some_iff.1 e).2
theorem Fine.owed {y : Office × Said} (h : Fine g μ m y) {l} : Fine g μ m ({ y.1 with owed := l }, y.2) := h

namespace At
section
variable (h : At g μ β m O) (hc : μ = some c.mu)
include h
theorem stop : At g μ none m O.stop.1 := by
  unfold Office.stop
  cases e : O.beside with
  | none => exact ⟨h.work, h.task, e, nofun, h.named⟩
  | some x => exact h.alone.finish.erase
include hc
theorem sendOn {w U kind bodies} (hw : lists w = [c] := by rfl) : Fine g μ m (O.send w U kind bodies) :=
  h.send (hw ▸ List.forall_mem_singleton.2 hc)
theorem dispute : Fine g μ m (O.dispute g c) := sendOn h.finish.same hc
theorem lanesWith {U places b} : Fine g μ m (O.lanesWith g c U places b) := h.draw.sendOn hc
theorem lanes : Fine g μ m (O.lanes g c) := by
  unfold Office.lanes
  extract_lets S
  split
  · exact h.lanesWith hc
  rename_i y e
  split at e
  · obtain ⟨u, v⟩ := h.start e
    refine sendOn (β := some (y.2.1, [])) ?_ hc
    refine ⟨u.work, u.task, rfl, ?_, u.named⟩
    rintro _ ⟨⟩
    exact v ▸ hc
  · cases e
theorem goOn {y} (e : O.goOn g c = some y) : Fine g μ m y := by
  unfold Office.goOn at e
  extract_lets named first sums reply shown count at e
  split at e
  · cases e; exact h.finish.dismiss
  obtain ⟨picks, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  cases picks.mapM id
  exacts [h.dispute hc, h.send (List.forall_mem_singleton.2 hc)]
end

variable (h : At g μ none m O) (hc : μ = some c.mu)
include h hc
theorem passed : Fine g μ m (O.passed g c) := by
  unfold Office.passed
  dsimp only
  split
  · obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 ‹_›
    have v := signature_ok e
    refine signed (finish (erase ?_)) hc v
    exact fold h.same fun _ _ k => k.owe
  · refine Fine.owed (lanes (β := none) ?_ ?_)
    exacts [of (O := Office.finish _ _ _) rfl (finish h.same), hc]
theorem step {got y} (e : O.step g c got = some y) : Fine g μ m y := by
  unfold Office.step at e
  split at e
  · cases e; exact h.finish.dismiss
  extract_lets +onlyGivenNames x at e
  have hx : μ = some x.1.mu := by
    unfold x
    split
    exacts [by rwa [opening_mu], hc]
  clear_value x
  dsimp only at e
  split at e
  · exact Option.some.inj e ▸ passed h.same hx
  · exact Option.some.inj e ▸ dispute h.same hx
  · exact goOn (β := none) (by exact h.same) hx e
theorem decoded {U y b} : Fine g μ m (O.decoded g t c U y b) := by
  unfold Office.decoded
  extract_lets z
  split
  · exact h.dismiss
  rename_i σ e
  split at e
  · cases e
  · exact h.erase.settle.signed hc (signature_ok e)
theorem placed {b got} : Fine g μ m (O.placed g t c b got) := by
  unfold Office.placed
  extract_lets
  split
  exacts [h.decoded hc, h.lanesWith hc]
end At

end Refine.FrazilRobust.Proof.Tasks
