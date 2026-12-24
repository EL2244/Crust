import Refine.MoulinMajorityFull.Proof.JoinPoints
import Refine.MoulinMajorityFull.Proof.JoinStop
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G} {c : ℕ} {p : Paused G β}

theorem stop_late_next {keep serve} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (hM : MirrorL k.K s c p keep serve fin rest) (L : Line) (hL : L.stopped = false) :
    next X (p.prog none) L = .done (.error .fail) L := by
  obtain ⟨l, e, a, kf, lock, -, hS, -, hat, -, -, -, hP, -⟩ := hM
  have h1 : p.prog none = Run.prog ((Here.ended lock >>= Here.onward (fun r l => late k.K keep serve (kf r l))) >>= rest) p.H := by
    unfold Paused.prog; rw [hP]; rfl
  rw [h1, next_run_bind, next_run_bind, ended_next X lock p.H L hL, if_neg fun h => by
    have := h.2.2.1; rw [← hS.side, hat] at this; cases this]
theorem stop_late' {keep serve} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (hM : MirrorL k.K s c p keep serve fin rest) (h : Host) (a : Option (Option Bytes)) (f : Feed) :
    next X (p.prog none) ⟨[], some h, [], none, a, false⟩ = .done (.error .fail) ⟨[], some h, [], none, a, false⟩ ∧
      (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).1 = none := by
  refine ⟨stop_late_next k X hM _ rfl, ?_⟩
  obtain ⟨l, e, a, kf, lock, hl, -, -, hat, -, -, -, -, -, -, ho, -⟩ := hM
  rw [wire_stop_vault k X ch hl ho, vaultAt_low]
  simp only [Vault.answer, hat]
  rfl
theorem stop_late_points {keep serve} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (hM : MirrorL k.K s c p keep serve fin rest) (L : Line) (pts : List Point) : PointsIn X (p.prog none) L pts := by
  obtain ⟨l, e, a, kf, lock, -, -, -, -, -, -, -, hP, -⟩ := hM
  apply pointsIn_nil
  have e : p.prog none = Run.prog (Here.ended lock : Run G β) p.H := by
    unfold Paused.prog; rw [hP]
    simp only [Here.answer, Here.ended_bind, Run.prog]
  rw [e, ended_points]
end Refine.MoulinMajorityFull
