import Model.Lighter.LowA
/-! The hops in a row, for one key and one matrix. -/
set_option exponentiation.threshold 5000
set_option maxHeartbeats 40000
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
attribute [local irreducible] unifNat draws prodF sumTo unif
theorem to_flat (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (ζ : Int) {T : Prog CallS AnsS Sol} {q Q : Nat} (hq : q ≤ 2 ^ 255) (hQ : Q ≤ 2 ^ 61)
    (h1 : Budget CallS.isHash T q) (h2 : Budget CallS.isSample T Q) (s : Nat → Int) (sd : Nat → Nat) :
    (draws wideN 0 (K.d + 86)).E (fun w => K.winS0 sb A ⟨s, sd, fun _ => 0, w⟩ ζ T) ≤
      K.winL sb A s false sd (fun _ => 0) ζ (K.lowP sb A T) + (Lighter.lossH q + Lighter.lossH q + Sp.bad K A) := by
  have c1 : (0 : Rat) ≤ Lighter.lossH q + Lighter.lossH q := Rat.add_nonneg (Lighter.lossH_nn q) (Lighter.lossH_nn q)
  have c0 : (0 : Rat) ≤ Lighter.lossH q + Lighter.lossH q + Sp.bad K A := Rat.add_nonneg c1 Sp.bad_nonneg
  have a : ∀ w, K.winS0 sb A ⟨s, sd, fun _ => 0, w⟩ ζ T ≤
      Sp.low K sb A ⟨s, sd, fun _ => 0, w⟩ ζ (K.lowP sb A T) + (Lighter.lossH q + Lighter.lossH q + Sp.bad K A) := fun w =>
    Sp.at_key (K := K) (sb := sb) (k := ⟨s, sd, fun _ => 0, w⟩) hK hF hL ζ (T := fun _ _ => T) hq hQ (fun _ => A) h1 h2
  have b : (draws wideN 0 (K.d + 86)).E (fun w => Sp.low K sb A ⟨s, sd, fun _ => 0, w⟩ ζ (K.lowP sb A T)) =
      K.winL sb A s false sd (fun _ => 0) ζ (K.lowP sb A T) := hop_flat (K := K) (sb := sb) (A := A) (s := s) sd (fun _ => 0) ζ (K.lowP sb A T)
  generalize (Lighter.lossH q + Lighter.lossH q + Sp.bad K A : Rat) = u at a c0 ⊢
  refine Rat.le_trans (E_mono _ a) ?_
  rw [E_add, b]
  exact Rat.add_le_add_left.2 (E_le_const _ c0 fun _ _ => Rat.le_refl)
end Lighter.Layer
