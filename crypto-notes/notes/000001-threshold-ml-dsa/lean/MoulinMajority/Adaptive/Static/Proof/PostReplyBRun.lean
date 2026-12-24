-- Counterpart under static corruption: `MoulinMajority.Proof.PostReplyBRun`.
import MoulinMajority.Adaptive.Static.Proof.PostReplyBLaw
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {ρ : Task G → Plan} {k : ℕ} {w : World G}

theorem drawnAt_put_keys (ω : Draw G) (I : SessionId G) (T T' : Table G) :
    ((w.put k ω).drawnAt I T).tables.map (·.1) = (w.drawnAt I T').tables.map (·.1) := by
  unfold World.drawnAt
  rw [if_congr (put_lookup_isSome ω I) rfl rfl]
  split_ifs <;> simp [put_keys]
theorem put_set' {c : ℕ} (X : PrepRun G) (τ : List (Tag G)) (ω : Draw G) :
    ({ w with runs := w.runs.set c X, tags := τ } : World G).put k ω =
      { w.put k ω with runs := (w.put k ω).runs.set c (w.putRun k ω X), tags := τ } := by
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  refine (put_runs ({ w with runs := w.runs.set c X, tags := τ } : World G) k ω).trans ?_
  show (w.runs.set c X).map (w.putRun k ω) = (w.put k ω).runs.set c (w.putRun k ω X)
  rw [List.map_set, put_runs]
theorem drawnAt_of_past (hw : w.Tidy ρ) {c : ℕ} {r : Broadcast G} {a : PrepRun G} (hc : w.runs[c]? = some a) {I : SessionId G}
    (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) (T : Table G) (h : a.transcript.past ≠ []) : w.drawnAt I T = w := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 ((hw.runs c a hc).mate h).2
  have hn' : w.index ⟨a.transcript.task, r :: a.transcript.past⟩ = some n := (index_rid (rid_cons r h)).trans hn
  unfold World.drawnAt
  rw [if_pos (lookup_of_index hn' hI)]
section
variable (hG : G.Ok) (hw : w.Tidy ρ) {c : ℕ} {r : Broadcast G} {a : PrepRun G} (hc : w.runs[c]? = some a) {I : SessionId G}
  (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) {L : Prop}
  (hL : (w.drawnAt I 0).index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k ↔ L)
  {X : PrepRun G} (hXd : X.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (hXs : X.party = a.party) (T : Table G) (δ : ℕ → Pair)
include hG hw hc hI hL hXd hXs
theorem dith_drew (ω : Draw G) (hd : (w.drawnAt I T).Drew k X) : w.dithFor k a L ω δ = ω.dith a.party := by
  obtain ⟨hlead, hidx, h2, htr⟩ := hd
  rw [hXd] at hidx h2 htr
  rw [hXd, hXs] at hlead
  simp only [List.length_cons] at h2
  have hp : a.transcript.past ≠ [] := by intro e; simp [e] at h2
  unfold World.dithFor
  by_cases h1 : a.transcript.past.length = 1
  · have hD : Draws a := ⟨h1, hlead, htr⟩
    have hl : L := hL.1 (by rw [← index_keys (drawnAt_keys I T 0)]; exact hidx)
    rw [if_pos hD, if_pos hl]
  · have hD : ¬ Draws a := fun t => h1 t.1
    have hdrew : w.Drew k a := by
      refine ⟨hlead, ?_, by omega, htr⟩
      rw [drawnAt_of_past hw hc hI T hp] at hidx
      exact (index_rid (rid_cons r hp).symm).trans hidx
    rw [if_neg hD, putRun_own2, if_pos hdrew]
omit hG in
theorem dith_off (ω ω' : Draw G) (hd : ¬ (w.drawnAt I T).Drew k X) : w.dithFor k a L ω δ = w.dithFor k a L ω' δ := by
  unfold World.dithFor
  by_cases hD : Draws a
  · rw [if_pos hD, if_pos hD]
    have hl : ¬ L := by
      intro hl
      have hidx := hL.2 hl
      refine hd ⟨by rw [hXd, hXs]; exact hD.2.1, ?_, by rw [hXd]; simp [hD.1], by rw [hXd]; exact hD.2.2⟩
      rw [hXd, index_keys (drawnAt_keys I T 0)]; exact hidx
    rw [if_neg hl, if_neg hl]
  · rw [if_neg hD, if_neg hD, putRun_own2, putRun_own2]
    have hn : ¬ w.Drew k a := by
      intro t
      obtain ⟨hlead, hidx, h2, htr⟩ := t
      have hp : a.transcript.past ≠ [] := by intro e; simp [e] at h2
      refine hd ⟨by rwa [hXd, hXs], ?_, by rw [hXd]; simp only [List.length_cons]; omega, by rw [hXd]; exact htr⟩
      rw [hXd, drawnAt_of_past hw hc hI T hp, index_rid (rid_cons r hp)]; exact hidx
    rw [if_neg hn, if_neg hn]
end
end MoulinMajority.Adaptive
