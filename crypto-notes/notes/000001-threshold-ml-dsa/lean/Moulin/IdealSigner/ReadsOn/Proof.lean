import Moulin.IdealSigner.ReadsOn.Statement
import Moulin.IdealSigner.Proof.Lattices
import Fips204.ReadsOn.Proof.More
noncomputable section
namespace Moulin.IdealSigner.ReadsOn
open Common Common.Hop _root_.ReadsOn

theorem calls_wins (c) (new o σ) : Law.Calls c (wins (call <| Oracle.hash ·) new o σ : Prog Oracle Oracle.Answer Bool) 6 := by
  have one (y) : Law.Calls c (call (Oracle.hash y) : Prog Oracle Oracle.Answer Out) 1 := calls_one _
  unfold wins; split
  · trivial
  refine calls_add (n := 6) (m := 0) ?_ fun _ => trivial
  cases o.forgery with
  | none => trivial
  | some f =>
    exact calls_add (n := 4) (m := 2) (calls_add (m := 0) (calls_add (n := 3) (m := 1) (Shared.Gauss.Core.calls_recompute one ..)
      fun _ => calls_add (m := 0) (one _) fun _ => trivial) fun _ => trivial) fun _ =>
      calls_add (m := 0) (Proof.Chain.calls_digest one ..) fun _ => trivial
theorem step : Step := fun C new A v M hv hM => by
  refine within_on hash (fun x hx => ?_) (fun _ _ => trivial) (fun x s _ => Law.calls_map.2 (calls_any (calls_answer C ..)))
    (fun _ _ => Law.calls_mono (calls_wins ..) (by omega)) hv hM
  cases x with
  | oracle z => exact ⟨z, id, fun _ => rfl⟩
  | _ => cases hx
theorem lead_of (h : Released.Classical) : Lead := fun C α A n M r hn hM c =>
  have s (new) := step C new A _ M ((meets _ _ _ _ Call.isOracle).1 A n hn) hM
  have b := h C α A n M r hn hM c
  ⟨(s _).mono (add_le_add b.1 (counted_one _ _).le), (s _).mono (add_le_add b.2.1 (counted_one _ _).le),
    (s _).mono (add_le_add b.2.2 (counted_one _ _).le)⟩
theorem quantum_of (u : Released.Quantum) : Quantum := fun C α A n d h M r hn hM c =>
  have s (new) := step C new _ _ M ((meets _ _ _ _ Call.isOracle).2 A n d h hn) hM
  have b := u C α A n d h M r hn hM c
  ⟨(s _).mono (add_le_add b.1 (max_eq_right (sq_nonneg _)).le), (s _).mono (add_le_add b.2.1 (max_eq_right (sq_nonneg _)).le),
    (s _).mono (add_le_add b.2.2 (max_eq_right (sq_nonneg _)).le)⟩
end Moulin.IdealSigner.ReadsOn
