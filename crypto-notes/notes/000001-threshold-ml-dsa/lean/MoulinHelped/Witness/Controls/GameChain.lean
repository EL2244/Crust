import Common.Hops.Proof.LawSim
import MoulinHelped.Witness.Controls.GameDraw
import MoulinHelped.Witness.Controls.GameReachDefs
import MoulinHelped.Witness.Controls.GameWorld
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem lineOf_self (e : Vals) : lineOf G4.point i4 e i4 = e := by
  simp [lineOf, show (G4.point i4 : Twin) = 1 from by simp [G4, i4]]
theorem line_sent (b : Message G4) : line (.sent b) = (lineC (b.entry i4)) := rfl

theorem reach_next {n : ℕ} (hn : n < 10) {m : Outgoing G4 (PartyState G4)} {k : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4)}
    (h : Reach n (.send m k)) : m.spread = false ∧ ∀ e, Reach (n + 1) (k (rep n e).1 (rep n e).2) := by
  rw [Reach, if_pos hn] at h
  obtain ⟨m', k', he, hsp, hr⟩ := h
  cases he
  exact ⟨hsp, hr⟩

theorem val_lines (stop : Bool) (aim : Aim G4) (k₀ : ℕ) (σ : (U4 G4).σ) (T : Table G4) :
    ∀ j ≤ 8, ∀ (w : World G4) (m : Outgoing G4 (PartyState G4)) (k : Broadcast G4 → (Party G4 → Vals) → PreCommit G4 (PrepResult G4))
      (a : PrepRun G4), Inv (9 - j) T w m k a → Reach (9 - j) (.send m k) →
      ∃ w9 m9 k9 a9, Inv 9 T w9 m9 k9 a9 ∧ Reach 9 (.send m9 k9) ∧
        Hop.val (step ρ0 (μ4 stop aim k₀)) (fun x z => pay4 G4 x z.2) (lines (j + 1) (.sent (m.body (o4 T)))) (w, σ) =
          Hop.val (step ρ0 (μ4 stop aim k₀)) (fun x z => pay4 G4 x z.2) (lines 1 (.sent (m9.body (o4 T)))) (w9, σ) := by
  intro j
  induction j with
  | zero => intro _ w m k a h hr; exact ⟨w, m, k, a, h, hr, rfl⟩
  | succ j ih =>
    intro hj w m k a h hr
    have hn : 9 - (j + 1) < 10 := by omega
    obtain ⟨hsp, hnext⟩ := reach_next hn hr
    set e := (m.body (o4 T)).entry i4
    have h1 : 1 ≤ 9 - (j + 1) := by omega
    have hrep : rep (9 - (j + 1)) e = (lineC e, lineOf G4.point i4 e) := by rw [rep, if_neg (by omega)]
    have hR := hnext e
    rw [hrep] at hR
    have hlt : 9 - (j + 1) + 1 < 10 := by omega
    rw [Reach, if_pos hlt] at hR
    obtain ⟨m', k', hk', hsp', hR'⟩ := hR
    obtain ⟨w', a', hstep, hI'⟩ := reply_fly h1 h stop aim k₀ σ (lineC e) hsp (fun _ => lineOf_self e) hk'
    have hI'' : Inv (9 - j) T w' m' k' a' := by rw [show 9 - j = 9 - (j + 1) + 1 by omega]; exact hI'
    have hRR : Reach (9 - j) (.send m' k') := by
      rw [show 9 - j = 9 - (j + 1) + 1 by omega, Reach, if_pos hlt]; exact ⟨m', k', rfl, hsp', hR'⟩
    obtain ⟨w9, m9, k9, a9, h9, hr9, hv⟩ := ih (by omega) w' m' k' a' hI'' hRR
    refine ⟨w9, m9, k9, a9, h9, hr9, ?_⟩
    rw [← hv]
    simp only [lines, line_sent, val_ask]
    rw [hstep, ← pmf_pure', avg_pure_m]
    rfl
end MoulinHelped.Ablation.Game
