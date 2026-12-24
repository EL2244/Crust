import MoulinHelped.Proof.KeyConsistency.AboveKeepsJoin
import MoulinHelped.Proof.KeyConsistency.AboveKeepsNext
import MoulinHelped.Proof.KeyConsistency.StepLateFacts
import MoulinHelped.Proof.KeyConsistency.StepWorldLost
open Common.Hop
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (g : Oracles)
namespace Key.KP

def HkReply (G : Setup) (g : Oracles) : Prop := ∀ (z : Upst G), z.Inv g → ∀ (c : ℕ) (r : Broadcast G) (p : Private G)
  (a : PrepRun G) (k : PreCommit G (PrepResult G)), z.1.runs[c]? = some a → z.1.hears c r p = some (.inr k) →
    ∀ t ∈ (tabLaw z.1 ⟨a.transcript.task, r :: a.transcript.past⟩).support,
      ∃ m ∈ ({ z.1 with tables := t } : World G).index ⟨a.transcript.task, r :: a.transcript.past⟩, m < G.maxRuns

theorem shift_open (z : Upst G) (n : ℕ → Omega) (no : ℕ) (j : Party G) (h : Upst.shift z n no j ≠ 0) :
    ∃ I v ρ, z.1.committed[no]? = some (I, v) ∧ I.1 = .keygen ρ ∧ z.Pending no := by
  simp only [Upst.shift] at h
  revert h
  cases hp : z.1.committed[no]? with
  | none => simp
  | some Iv =>
    obtain ⟨I, v⟩ := Iv
    cases hI : I.1 with
    | keygen ρ =>
      intro h
      by_cases hpd : z.Pending no
      · exact ⟨I, v, ρ, rfl, hI, hpd⟩
      · simp [hI, hpd] at h
    | batch _ _ _ => simp [hI]
    | reshare _ _ _ => simp [hI]

theorem commute_first (wl : WellLate) (ok : G.Ok) (hk : HkReply G g) (x : Move G) (z : Upst G) (h : z.Inv g)
    (nr : ¬ Reveals g x z) (n : ℕ → Omega) (F : x.Reply × Upst G → ℝ≥0∞) (hF : ∀ a y, y.2.2 = true → F (a, y) = 0) :
    avg (upStep g x (z.plant n)) F =
      avg (upStep0 g x z) fun r => avg (unif Omega) fun ω => F (r.1, r.2.plant (update n z.makes ω)) := by
  obtain ⟨sane, below, hl | cl⟩ := h
  · have hl' : (z.plant n).2.2 = true := hl
    have l1 : avg (upStep g x (z.plant n)) F = 0 := by
      refine (avgOn (F' := fun _ => 0) fun r hr => ?_).trans (avg_const _ 0)
      exact hF r.1 r.2 (upLost g x (z.plant n) hl' r hr)
    have l0 : (avg (upStep0 g x z) fun r => avg (unif Omega) fun ω => F (r.1, r.2.plant (update n z.makes ω))) = 0 := by
      refine (avgOn (F' := fun _ => 0) fun r hr => ?_).trans (avg_const _ 0)
      have hr' : r.2.2.2 = true := SW.upLost0 g x z hl r hr
      refine (avgOn (F' := fun _ => 0) fun ω _ => ?_).trans (avg_const _ 0)
      exact hF r.1 _ hr'
    rw [l1, l0]
  · have lf := wl G g z ok cl
    cases x with
    | start j t => exact start_plant g j t z n F
    | look => exact look_plant g z n F
    | abort c => exact stop_plant g c z n F
    | reply c r p =>
      exact reply_plant g c r p z n (late_own_lt cl) (hk z ⟨sane, below, .inr cl⟩ c r p) (tag_passed cl) F hF
    | online y =>
      refine after_plant g y z n F ?_ ?_ ?_ ?_ (shift_after g y z n nr)
      · intro c r p e
        subst e
        exact quiet_after g c r p z n lf nr
      · intro c ts msg e a ha hψ
        obtain ⟨I, v, ρ, hp, hI, hpend⟩ := shift_open z n a.own.1 a.party hψ
        exact (lf.ready a.own.1 I v hp (by rw [hI]) hpend a (List.mem_of_getElem? ha) rfl).2.1
      · intro c ts msg x' e a ha hψ
        obtain ⟨I, v, ρ, hp, hI, hpend⟩ := shift_open z n a.own.1 a.party hψ
        exact (lf.ready a.own.1 I v hp (by rw [hI]) hpend a (List.mem_of_getElem? ha) rfl).2.1
      · intro c r x' e a ha hψ
        obtain ⟨I, v, ρ, hp, hI, hpend⟩ := shift_open z n a.own.1 a.party hψ
        exact lf.waits a.own.1 I v hp (by rw [hI]) hpend c a ha rfl
end Key.KP
end MoulinHelped
