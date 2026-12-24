import Moulin.Proof.Chain.SetAll
import MoulinMajority.Proof.Reduction.SetLayer
open Common.Hop
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
namespace SetAt
open Moulin.Proof.Chain.SetAt
open Classical Function Shared.Games Common
open Shared.Gauss.Core.Anew (Low askLow asks)
variable (C : Caps)
theorem calls_opening (r pk msg Wq) : Law.Calls asks (opening r pk msg Wq) 34 :=
  calls_add (n := 2) (m := 32) (calls_digest asks_one ..) fun _ =>
    ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (calls_steer asks_one ..)⟩
attribute [local irreducible] opening
theorem tries_counts (s r pk T) (u : Use) (t : Attempts) : ∃ c, Law.Calls asks (tries C s r pk T u t) c ∧
    c ≤ (C.opens - t.mus.length) * 34 ∧ Leaves (fun y => (C.opens - (y.elim t Prod.snd).mus.length) * 34 + c ≤
      (C.opens - t.mus.length) * 34) (tries C s r pk T u t) := by
  cases u with
  | block no a => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | test no i c => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | release no i => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | commit no i msg Wq =>
    simp only [tries]
    rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩
    · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    · dsimp only; split_ifs with h
      · refine ⟨34, Law.calls_map.2 (calls_opening r pk msg Wq), by omega, leaves_map _ fun x => ?_⟩
        simp only [Option.elim, List.length_cons]; omega
      · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    all_goals exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
theorem host_counts (x : Ask) (σ : Pair × State) (hx : ¬ x.isOra) : ∃ c, Law.Calls asks (host C x σ) c ∧ c ≤ left C σ ∧
    Leaves (fun y => left C y.2 + c ≤ left C σ) (host C x σ) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | hashCall y => exact (hx rfl).elim
  | publish cls rho => exact ⟨0, trivial, Nat.zero_le _, by cases named <;> exact le_rfl⟩
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    obtain ⟨c, a, b, d⟩ := tries_counts C s cls.row ⟨rho, A, high T⟩ T u t
    refine ⟨c, Law.calls_map.2 a, b.trans (Nat.le_add_right ..), leaves_bind d fun y hy => ?_⟩
    cases y <;> simp only [Option.elim] at hy <;> (show _ + 6 + c ≤ _ + 6; dsimp only; omega)
end SetAt
open Moulin.Proof.Chain.SetAt hiding listed opening quiet tries host room down_opening quiet_eq tries_eq code_eq host_eq chance_eq calls_opening tries_counts host_counts in
open MoulinMajority.Reduction.SetAt in
theorem sets (T : Tools) : Sets := fun C B v bounds => by
  have := near (m := C.opens) (ε := eCell) (new := false) (f := begin) (h := host C) (l := close) T Ask.isOra (left C)
    (34 * C.opens + 6) (by unfold eCell; positivity) (fun x s hx => ?_) (fun y _ => by unfold left; omega) (host_counts C)
    (close_counts C) B v bounds
  · rw [Reduction.SetAt.chance_eq C false T, Reduction.SetAt.chance_eq C (!false) T] at this; exact this
  · cases x with
    | hashCall y => exact ⟨y, id, rfl⟩
    | publish => cases hx
    | use => cases hx
end MoulinMajority.Reduction
