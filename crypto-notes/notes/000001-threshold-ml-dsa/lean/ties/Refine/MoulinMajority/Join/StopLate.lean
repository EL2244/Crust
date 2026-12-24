import Refine.MoulinMajority.Join.Stop
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G} {c : ℕ} {p : Paused G β}

theorem stop_late_next {keep serve} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (hM : MirrorL k.K s c p keep serve fin rest) (L : Line) (hL : L.stopped = false) :
    next X (p.prog none) L = .done (.error .over) L := by
  obtain ⟨l, e, a, kf, lock, -, hS, -, hat, -, -, -, hP, -⟩ := hM
  have h1 : p.prog none = Run.prog ((Here.ended lock >>= Here.onward (fun r l => late k.K keep serve (kf r l))) >>= rest) p.H := by
    unfold Paused.prog; rw [hP]; rfl
  rw [h1, next_run_bind, next_run_bind, ended_step X lock p.H L hL, if_neg fun h => by
    have := h.2.2.1; rw [← hS.side, hat] at this; cases this]
theorem stop_late' {keep serve} {fin : γ → PostCommit G (Option ReadyBatch)} {rest : Last γ → Run G β}
    (hM : MirrorL k.K s c p keep serve fin rest) (h : Host) (a : Option (Option Bytes)) (f : Feed) :
    next X (p.prog none) ⟨h, a, none⟩ = .done (.error .over) ⟨h, a, none⟩ ∧
      (wireAt k X ch (.abort c) s.1.1 (s.1.2.2, s.2) f).1 = none := by
  refine ⟨stop_late_next k X hM _ rfl, ?_⟩
  obtain ⟨l, e, a, kf, lock, hl, -, -, hat, -, -, -, -, -, -, ho, -⟩ := hM
  rw [wire_stop_vault k X ch hl ho, vaultAt_low]
  simp only [Vault.answer, hat]
  rfl
theorem stop_early_fail {rest : Last (PrepResult G) → Run G β} (hM : MirrorE k.K s c p rest) {L L' : Line} (hL : L.stopped = false)
    (e : next X (p.prog none) L = .done (.error .over) L') : L' = L := by
  obtain ⟨l, _, a, kf, lock, -, -, -, -, -, -, -, hP, -⟩ := hM
  rw [stop_next k X hP L hL] at e
  split_ifs at e <;> cases e
  rfl
end Refine.Moulin
