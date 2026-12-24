import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
/-! # Part (b) on real messages: the calls of the engine on exact draws to the later rounds -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Counting (serve_one)
open Net (Seat)
open Rounds (Joint marked moves_calls fewer)
set_option exponentiation.threshold 512
namespace Tally
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {h : Seat N}

theorem native_calls {o : Asked J.late T N F → Bool} {b : Bool} (e : ∀ σ, o (.inr σ) = b) (seat : ∀ j x, o (.inl (.seat j x)) = b)
    (order : ∀ i x x', o (.inl (.order i x)) = o (.inl (.order i x'))) {A : Rounds.Adversary T J F} {k : ℕ} {real s π}
    (v : Law.Calls (marked (o ∘ .inl) b) (A s) k) : Law.Calls o (native T J F h real s π A) k := by
  let m : Calls T F J → Bool := Sum.elim (o ∘ .inl) fun _ => false
  have all (w C x u) : Law.Calls m (Rounds.moves 1 (near T F J s w) C x u) (marked (o ∘ .inl) b x).toNat :=
    moves_calls (P := near T F J s w) (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ => ⟨Nat.zero_le _, fun _ => ⟨(congrArg Bool.toNat (seat ..)).le, fun _ => trivial⟩⟩) order ..
  have agrees (w x u) : Law.Calls m (agreeing (near T F J s w) x u) (marked (o ∘ .inl) b x).toNat := by
    cases x with
    | pass j i t => exact calls_ite (Law.calls_map.2 (all ..)) trivial
    | _ => exact Law.calls_map.2 (all ..)
  have below (C x u) : Law.Calls o (porch T J F h real s π C x u) (m x).toNat := by
    obtain ⟨t, g, f, y⟩ := u
    rcases x with x | (x | z) | ⟨j, x⟩ | ⟨w, z⟩
    · cases x with
      | seat j x =>
        exact Law.calls_map.2 (calls_ite ⟨(congrArg Bool.toNat ((e _).trans (seat j x).symm)).le, fun _ => trivial⟩ ⟨le_rfl, fun _ => trivial⟩)
      | _ => exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ _ => trivial
    · show Law.Calls o ((g z).elim _ _) _
      cases g z
      exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
  refine Law.calls_map.2 (serve_one (fun x u => ?_) v _)
  exact Law.calls_map.2 (serve_one (below _) (agrees _ x _) _)
end Tally
theorem counts : Counts := fun T N J E F h A qH q M m real s π u => by
  refine ⟨Tally.native_calls (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fewer (fun x => ?_) (u.hashes s)),
    Tally.native_calls (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) ?_⟩
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [marked, Wire.isHash]
  · convert u.later s using 2 with x; cases x <;> rfl
end Graupel.Adaptive.Keygen.RoundsBack
