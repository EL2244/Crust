import Aggregate.Outer.Proof.Keccak.Lin
import Aggregate.Outer.Proof.Keccak.Low
import Aggregate.Outer.Proof.Keccak.TopAll

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Keccak

theorem fv_le {ly : Layout} (h : Fits ly) : ly.fv ≤ 24 := by
  obtain ⟨-, -, hmu, hlu, -, hb⟩ := h
  have : ly.lf ≤ ly.mu - 6 - ly.lu := (Nat.clog_le_iff_le_pow (by norm_num)).2 hb
  unfold Layout.fv
  omega

theorem tracks_step3 {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) {ly : Layout} {κ δ : ℚ} (W : ℕ → K) (h : Fits ly)
    (hB : Bounds E (13 + ly.fv) κ δ) :
    Tracks κ δ (Item5 β ly W) (fun o => Slices β ly.mu W o.1 o.2) (step3 (E := E) ly) := by
  have ht := (tracks_top hB h (wordsIn ly β W)).congr (item5_iff h β W).symm fun _ => Iff.rfl
  have low := fun i => tracks_lower (ly := ly) hB (wordsIn ly β W) i
  exact tracks_then_lincheck hB h β W
    (((((ht.bind (low 4)).bind (low 3)).bind (low 2)).bind (low 1)).bind (low 0))

theorem pass_powG_pos (d : ℕ) (hd : d ≤ 2 ^ 42) : 0 < pass (powG d) := by
  have h : Nat.clog 2 d ≤ 42 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hd
  have h0 : powG d / 64 = 0 := by unfold powG; omega
  unfold pass
  rw [h0]
  simp only [eighths, List.getD_cons_zero]
  positivity

theorem layers_sound : LayersStmt := by
  intro K E _ _ _ _ _ β ly κ W h hκ hW
  have hv := fv_le h
  have hd : 13 + ly.fv ≤ 2 ^ 42 := by omega
  exact (tracks_step3 (δ := 0) β W h ⟨hκ, le_rfl, pass_powG_pos _ hd, by omega, hd⟩).1 hW

theorem layers_complete : LayersCompleteStmt := by
  intro K E _ _ _ _ _ β ly δ W h h0 hδ hW
  have hv := fv_le h
  exact (tracks_step3 β W h ⟨le_rfl, h0, hδ, by omega, by omega⟩).2 hW

end Aggregate.Iop.Keccak
