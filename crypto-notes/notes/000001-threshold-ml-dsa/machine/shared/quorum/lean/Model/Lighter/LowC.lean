import Model.Lighter.LowA
/-! The hops in a row, for one key and one matrix. -/
set_option exponentiation.threshold 5000
set_option maxHeartbeats 40000
namespace Lighter.Layer
open Skel Sig E2E Classical
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat}
attribute [local irreducible] unifNat draws prodF sumTo unif
theorem b1 {x y η d : Rat} (a : x ≤ y + η) (h : η + d ≤ x) : 0 ≤ x - (η + d) ∧ x - (η + d) ≤ y - d ∧ d ≤ y := by grind
theorem to_sim {H : Ana} (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hH : H.Holds K) (ζ : Int) {T : Prog CallS AnsS Sol} {q Q : Nat}
    (hq : q ≤ 2 ^ 255) (hQ : Q ≤ 2 ^ 61) (h1 : Budget CallS.isHash T q) (h2 : Budget CallS.isSample T Q) {s : Nat → Int} (sd : Nat → Nat)
    (hs : K.Short s) (hk : ∀ R ∈ K.rows, R.KeyTest s) (hA : H.bad A = false)
    (hδ : 1 / 2 ^ 5000 + Q * (H.F ^ 32 * H.δ) ≤ K.winL sb A s false sd (fun _ => 0) ζ (K.lowP sb A T)) :
    (K.winL sb A s false sd (fun _ => 0) ζ (K.lowP sb A T) - (1 / 2 ^ 5000 + Q * (H.F ^ 32 * H.δ))) ^ (H.b + 1) ≤
      H.C Q * K.winSim sb A H.toSims ζ (K.abar A s) sd (K.lowP sb A T) ^ H.b := by
  have C0 := C_nonneg hH Q
  obtain ⟨_, p1, p2, p3, p4, _, p6, p7⟩ := hH.pos
  obtain ⟨g1, g2⟩ := toLow_budget (K := K) hF (T := fun _ _ => T) (fun _ _ => ⟨h1, h2⟩) (fun _ => A) sb
  have a := hop_plant (sb := sb) (s := s) hK hL ⟨Rat.le_trans (by decide) p3, p4⟩ (fun R hR => hH.smooth R hR A hA) sd (fun _ => 0) ζ (by omega) hQ g1 g2
  rw [hop_rec] at a
  have b := hop_renyi (sb := sb) hK hH hA hs hk sd (fun _ => 0) ζ g2
  have c := hop_sim (K := K) (sb := sb) (A := A) (s := s) sd (fun _ => 0) (K.simLaws sb A H.toSims (K.abar A s)) ζ (K.lowP sb A T)
  obtain ⟨e1, e2, e3⟩ := b1 a hδ
  refine Rat.le_trans (pow_le_pow_left e1 e2 _) (Rat.le_trans (b e3) ?_)
  exact Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left (winOf_test ..).1 c _) C0
end Lighter.Layer
