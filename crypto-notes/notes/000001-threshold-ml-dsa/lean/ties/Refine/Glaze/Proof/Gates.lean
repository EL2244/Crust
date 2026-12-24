import Refine.Glaze.Statement.Gates
import Refine.Glaze.Proof.Top
import Refine.Glaze.Proof.Passed
/-! # Name and list at Pool1 -/
noncomputable section
namespace Refine.Glaze.Gates
open Aeneas Aeneas.Std Rust glaze Classical

theorem served {O Γ κ} {s : Signer} {m seed out s'} (h : s.start O Γ κ m seed = some (.ok out, s')) : ∃ y, admit O Γ κ s m = .ok y := by
  unfold Signer.start at h
  split at h
  · cases h
  · exact ⟨_, ‹_›⟩
theorem opens : Opens := by
  intro _ g K O ρ S s m seed out s' hs hm e Γ
  obtain ⟨y, h⟩ := served (hs.took S (a := .start m seed) hm e)
  unfold admit at h
  obtain ⟨⟨id, set, blocks⟩, -, h⟩ := ex_bind.1 h
  simp only [ex_bind, need_ok, orElse_ok, exists_const] at h
  obtain ⟨-, -, f, z, -, c, hc, t, -⟩ := h
  exact ⟨f.2.2.2.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.2.2.2.1, z, c, hc, t.2.2.2.2⟩
theorem shuts : Shuts := by
  intro O Γ κ s c m seed out s' hc h
  obtain ⟨y, h⟩ := served h
  unfold admit at h
  obtain ⟨⟨id, set, blocks⟩, p, h⟩ := ex_bind.1 h
  simp only [ex_bind, need_ok, orElse_ok, exists_const] at h
  obtain ⟨a, b, f, z, i, -⟩ := h
  have yes {p : Prop} {e} (h : p) : need p e = .ok () := if_pos h
  have no {p : Prop} {e} (h : ¬ p) : need p e = .error e := if_neg h
  refine ⟨fun x hx => ?_, fun rows sets hl => ?_, ?_, fun D hD => ?_⟩
  · intro t
    have : admit O Γ κ t m = .error .key := by
      unfold admit
      rw [p]
      simp only [Bind.bind, Except.bind, yes a, yes b, yes f, yes z, yes i, t, orElse, Option.elim]
      rw [no fun z => hx z.2.2.2.2]
    rw [Signer.start, this]
  · have : admit O Γ { κ with list := some (rows, sets) } s m = .error .key := by
      have n : ¬ Key.Fits O Γ { κ with list := some (rows, sets) } := fun z => by
        have := z.2.2.2.2.2.2.2.2.2.2.1
        simp only [Key.Serves] at this
        tauto
      unfold admit
      rw [p]
      simp only [Bind.bind, Except.bind, yes a, yes b, no n]
    rw [Signer.start, this]
  · have : admit O Γ { κ with apart := false } s m = .error .key := by
      have f' : Key.Fits O Γ { κ with apart := false } := f
      have n : ¬ Key.Sound Γ { κ with apart := false } := fun z => by cases z.2
      unfold admit
      rw [p]
      simp only [Bind.bind, Except.bind, yes a, yes b, yes f', no n]
    rw [Signer.start, this]
  · have : admit O Γ { κ with scale := D, restScale := D } s m = .error .key := by
      have n : ¬ Key.Sound Γ { κ with scale := D, restScale := D } := fun z => hD z.1
      unfold admit
      rw [p]
      by_cases f' : Key.Fits O Γ { κ with scale := D, restScale := D }
      · simp only [Bind.bind, Except.bind, yes a, yes b, yes f', no n]
      · simp only [Bind.bind, Except.bind, yes a, yes b, no f']
    rw [Signer.start, this]
theorem claim : Claim := ⟨opens, shuts⟩

end Refine.Glaze.Gates
