import Moulin.Proof.Lines.Chain.SetLayer
import Moulin.Proof.Lines.Chain.TopBuilt
open Common.Hop
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain
namespace SetAt
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open Shared.Gauss.Core.Anew (Low askLow asks)
variable (C : Caps)
def left (σ : Pair × State) : ℕ := (C.opens - σ.2.tries.mus.length) * 34 + 6
theorem asks_one (y : Bytes) : Law.Calls asks (askLow (S := W) y) 1 := calls_one _
theorem calls_opening (r pk msg aw sh) : Law.Calls asks (opening r pk msg aw sh) 34 :=
  calls_add (n := 2) (m := 32) (calls_digest asks_one ..) fun _ =>
    ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (calls_steer asks_one ..)⟩
attribute [local irreducible] opening
theorem tries_counts (s r pk T) (u : Use) (t : Attempts) : ∃ c, Law.Calls asks (tries C s r pk T u t) c ∧
    c ≤ (C.opens - t.mus.length) * 34 ∧ Leaves (fun y => (C.opens - (y.elim t Prod.snd).mus.length) * 34 + c ≤
      (C.opens - t.mus.length) * 34) (tries C s r pk T u t) := by
  cases u with
  | draw no => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | block no a => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | test no i c => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | release no i => exact ⟨0, fun _ _ => trivial, Nat.zero_le _, fun y => by cases y <;> exact le_rfl⟩
  | commit no i msg aw sh =>
    simp only [tries]
    rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩
    · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    · dsimp only; split_ifs with h
      · refine ⟨34, Law.calls_map.2 (calls_opening r pk msg aw sh), by omega, leaves_map _ fun x => ?_⟩
        simp only [Option.elim, List.length_cons]; omega
      · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    all_goals exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
theorem host_counts (x : Ask) (σ : Pair × State) (hx : ¬ x.isOra) : ∃ c, Law.Calls asks (host C x σ) c ∧ c ≤ left C σ ∧
    Leaves (fun y => left C y.2 + c ≤ left C σ) (host C x σ) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | f y => exact (hx rfl).elim
  | opens cls rho => exact ⟨0, trivial, Nat.zero_le _, by cases named <;> exact le_rfl⟩
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    obtain ⟨c, a, b, d⟩ := tries_counts C s cls.row ⟨rho, A, high T⟩ T u t
    refine ⟨c, Law.calls_map.2 a, b.trans (Nat.le_add_right ..), leaves_bind d fun y hy => ?_⟩
    cases y <;> simp only [Option.elim] at hy <;> (show _ + 6 + c ≤ _ + 6; dsimp only; omega)
theorem close_counts (o : Claim) (σ : Pair × State) : Law.Calls asks (close o σ) (left C σ) :=
  Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (calls_ending o σ.2) asks_one) (Nat.le_add_left ..))
end SetAt
open Moulin.Proof.Lines.Chain.SetAt in
theorem sets (T : Tools) : Sets := fun C B v bounds => by
  have := Chain.SetAt.near (m := C.opens) (ε := eCell) (new := false) (f := begin) (h := host C) (l := close) T Ask.isOra (left C)
    (34 * C.opens + 6) (by unfold eCell; positivity) (fun x s hx => ?_) (fun y _ => by unfold left; omega) (host_counts C)
    (close_counts C) B v bounds
  · rw [Chain.SetAt.chance_eq C false T, Chain.SetAt.chance_eq C (!false) T] at this; exact this
  · cases x with
    | f y => exact ⟨y, id, rfl⟩
    | opens => cases hx
    | use => cases hx
end Moulin.Proof.Lines.Chain
