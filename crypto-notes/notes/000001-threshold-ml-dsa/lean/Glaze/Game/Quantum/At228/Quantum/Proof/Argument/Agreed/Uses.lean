import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Quantum.Proof.Argument.Agreed.Uses
/-! # The board rarely differs: what each use returns -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Argument
export Glaze.Game.Quantum.Argument (Ghost)
end Glaze.Game.At228.Quantum.Argument
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Walks board_bind board_prove board_verify walks_bind walks_map walks_pure walks_sample)
end Glaze.Game.At228.Quantum.Argument.Agree
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {V : Trail Γ} {C : Finset (Party Γ.ρ)} {n : Noted Γ} {g : Bench Γ} {s : Ghost Γ}

theorem walks_accept {r B y} (h : Walks V.deep (runFive C n (.accept r B) (g, s)) y) :
    ∃ e g', y = ((), g', s.1, binds s.2.1 r none e, s.2.2) ∧ (g.found r = some e ∧ g' = g ∨
      g.found r = none ∧ g' = { g with found := update g.found r (some e) } ∧ (r.2.1 ∈ C → Walks V.deep (pull r B) e)) := by
  simp only [runFive, board_bind, walks_bind, walks_sample, walks_pure, PMF.support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨e, g'⟩, h, _, rfl, rfl⟩ := h
  refine ⟨e, g', rfl, ?_⟩
  unfold Bench.look at h
  rcases k : g.found r with _ | e' <;> rw [k] at h
  · obtain ⟨a, w, u⟩ := (walks_map ..).1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj u
    exact .inr ⟨rfl, rfl, fun c => by rwa [if_pos c] at w⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (e, g') = (e', g) from h)
    exact .inl ⟨rfl, rfl⟩
theorem walks_prove {id i c r y} (h : Walks V.deep (runFive C n (.prove id i c r) (g, s)) y) :
    g.faked (id, i) = none ∧ y.2 = (g, s) ∨ ∃ m, g.faked (id, i) = some m ∧ y.2.2.1 = s.1 ∧
      y.2.2.2.1 = notes C s.2.1 (some i) (id, i, m.tree.top) c r ∧
      (y.2.2.2.2 → s.2.2 ∨ ¬ (Takes C s.2.1 (some i) (id, i, m.tree.top) c r ↔ Able m.B (s.1 (id, i) c.n) c r)) ∧
      (Able m.B (s.1 (id, i) c.n) c r ∧ Walks V.deep (g.pen true (m.prove id i c.shown)) (y.1, y.2.1) ∨ y.2.1 = g) := by
  simp only [runFive] at h
  rcases k : g.faked (id, i) with _ | m <;> rw [k] at h
  · exact .inl ⟨rfl, by rw [show y = _ from h]⟩
  simp only [Option.elim_some, board_prove, walks_bind, walks_sample, walks_pure, PMF.support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, rfl, h⟩ := h
  split at h
  · next a =>
    obtain ⟨⟨o, g'⟩, w, rfl⟩ := (walks_bind ..).1 h
    exact .inr ⟨m, rfl, rfl, rfl, by simp, .inl ⟨a, by rwa [Bench.opening, k] at w⟩⟩
  · obtain rfl : y = _ := h
    exact .inr ⟨m, rfl, rfl, rfl, by simp, .inr rfl⟩
theorem walks_verify {r c o y} (h : Walks V.deep (runFive C n (.verify r c o) (g, s)) y) :
    let z := notes C s.2.1 none r c (radiusFor ((g.found r).getD fun _ => none) c)
    ∃ ok : Prop, Walks V.deep (g.reads (o.check r ((n.size r.1).getD 0) c.shown)) ok ∧
      (y.2 = (g, s) ∨ ok ∧ ∃ f : Prop, y.2 = (g, s.1, z, f) ∧ (f → s.2.2 ∨ z.proved (r, c.shown) = none)) := by
  simp only [runFive, walks_bind] at h
  obtain ⟨ok, h, k⟩ := h
  refine ⟨ok, h, ?_⟩
  split at k
  · next a =>
    simp only [board_prove, board_verify, walks_bind, walks_sample, walks_pure, PMF.support_pure, Set.mem_singleton_iff] at k
    obtain ⟨_, rfl, _, rfl, rfl⟩ := k
    exact .inr ⟨a, _, rfl, by simp⟩
  · exact .inl (by rw [show y = _ from k])

end Glaze.Game.At228.Quantum.Argument.Agree
