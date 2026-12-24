import SpongeEnd.End
import SpongeEnd.EndT
import SpongeEnd.EndC
import SpongeEnd.ControlsC
/-! The bounds over the permutation, joined with the step to IND-CCA. -/
namespace Threshold.Moulin.Perm
open Skel Processor Sponge
open E2E (advMLWE succSTM)

/-- Each adversary against IND-CCA decapsulates c times at most and reads at most v points. -/
def Counted (C : Nat → Nat → Cca) (c v : Nat) : Prop :=
  ∀ u t e x y, (∀ O, (C u t O e x y).Budget (fun _ => 1) c) ∧ Reads (fun _ => id) (fun _ => id) v (C u t · e x y)
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (at_ : ι → Nat) (φ : OneOracle.Form)
/-- As Secure, on IND-CCA with one key and one ciphertext. -/
def SecureC (red : Nat → (Num → Com) → AdvP (CmdOn ι) Ans → Size → Nat → Red KemAt) (cca : (k r : Nat) → KemAt → Nat → Nat → Cca) : Prop :=
  ∀ m W A z l, (∀ d, (W d).Fit) → Stays W m → Keeps B code (fun f _ => f) A z l →
    let few := z.q + 2 ^ 33 * (z.n + 1); let all : Nat := 4 * z.q + 2 ^ 33 * (z.n + 1); let R := red m W A z l
    let C := cca z.k z.r R.kem; let c : Nat := 2 ^ 9 * z.n
    fixed B code at_ W A ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term few R.solve) + 1 / 2 ^ 195 + seeds few z.n) +
      (each z.k z.r C + z.k * z.r * (fails + (z.r + c) * (1 / 2 ^ 255)) + (z.k * z.r + 1) * (1 / 2 ^ 290)) +
      delta (1 / 2 ^ 255) all z.n (z.k * z.r) + meet z.k few + 1 / 2 ^ 289) + term (few + l / 136) ∧
    φ.calls few R.solve ∧ Counted C c (all + 250 * (c + z.k))
/-- As Under. -/
def UnderC (cca : (k r : Nat) → OpenAt → Nat → Nat → Cca) (x : Rat) (R : Red OpenAt) (m : Nat) (z : Size) (l ν : Nat) : Prop :=
  let few := z.q + 2 ^ 34 * (z.n + 1); let all : Nat := 4 * z.q + 2 ^ 34 * (z.n + 1)
  let C := cca z.k z.r R.kem; let c : Nat := 2 ^ 9 * z.n
  x ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term few R.solve) + 1 / 2 ^ 195 + seeds few z.n) + checks z ν +
    (each z.k z.r C + z.k * z.r * (fails + (2 * c * (1 / 2 ^ 255) + all / 2 ^ 256)) + (z.k * z.r + 1) * (1 / 2 ^ 290)) +
    deltaA (1 / 2 ^ 255) all z.n (z.k * z.r) + meet z.k few + 1 / 2 ^ 290) + term (few + l / 136) ∧
  φ.calls few R.solve ∧ Counted C c (all + 250 * (c + z.k))

theorem raise {x a v v' d t y p : Rat} (h : x ≤ 21 / 20 * (a + v + d + t + y) + p) (k : v ≤ v') : x ≤ 21 / 20 * (a + v' + d + t + y) + p := by grind
variable {B code at_ φ}
theorem secureC_of {red cca} (h : Secure B code at_ φ red) (s : Single cca) : SecureC B code at_ φ red cca := fun m W A z l a b c =>
  have k := h m W A z l a b c
  have j := s z.k z.r (2 ^ 9 * z.n) _ k.2.2.1
  ⟨raise k.1 j.1, k.2.1, fun u t e x y => ⟨(j.2 u t e x y).1, (j.2 u t e x y).2 _ k.2.2.2⟩⟩
theorem underC_of {cca x R m z l ν} (k : Under φ x R m z l ν) (s : SingleA cca) : UnderC φ cca x R m z l ν :=
  have j := s z.k z.r (2 ^ 9 * z.n) _ _ k.2.2.1
  ⟨raise k.1 j.1, k.2.1, fun u t e x y => ⟨(j.2 u t e x y).1, (j.2 u t e x y).2 _ k.2.2.2⟩⟩
/-- **Forgery over the permutation, down to IND-CCA**: static, adaptive, and adaptive with the clock. -/
theorem secureC : SecureC (moulin JCode.entry) JCode.entry moulinK OneOracle.dual reduction reductionC := secureC_of secure single
theorem secureCA (m W A z l ν) (a : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (b : Stays W m)
    (c : Keeps (moulin JCode.entry) JCode.entry Adaptive.cost A z l) :
    UnderC OneOracle.dual reductionCA (falling (moulin JCode.entry) JCode.entry moulinK W A) (reductionA m W A z l) m z l ν :=
  underC_of (secureA m W A z l ν a b c) singleA
theorem secureCT (m W C A z l ν) (a : ∀ d, (W d).Fit ∧ sets (W d).N (W d).spare ≤ ν) (b : Stays W m) (p : 0 < C.per)
    (c : Keeps (moulin JCode.entry) JCode.entry (fun f => Adaptive.cost (untimed f)) A z l) :
    UnderC OneOracle.dual reductionCA (ticking (moulin JCode.entry) JCode.entry moulinK W C A) (reductionT m W C A z l) m z l ν :=
  underC_of (secureT m W C A z l ν a b p c) singleA
namespace Control
set_option exponentiation.threshold 600
/-- The terms that the step to IND-CCA adds besides its advantages and failures, in SecureC and in UnderC. -/
def added (z : Size) : Rat := 21 / 20 * (z.k * z.r * ((z.r + (2 ^ 9 * z.n : Nat)) * (1 / 2 ^ 255)) + (z.k * z.r + 1) * (1 / 2 ^ 290))
def addedA (z : Size) : Rat := 21 / 20 * (z.k * z.r * (2 * (2 ^ 9 * z.n : Nat) * (1 / 2 ^ 255) + (4 * z.q + 2 ^ 34 * (z.n + 1) : Nat) / 2 ^ 256) +
  (z.k * z.r + 1) * (1 / 2 ^ 290))
theorem added_is {red cca m W A z l} (h : SecureC B code at_ φ red cca) (a : ∀ d, (W d).Fit) (b : Stays W m) (c : Keeps B code (fun f _ => f) A z l) :
    let R := red m W A z l
    fixed B code at_ W A ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term (z.q + 2 ^ 33 * (z.n + 1)) R.solve)) +
      each z.k z.r (cca z.k z.r R.kem) + z.k * z.r * fails) + (own z (z.g / m) l + added z) := by
  have k := (h m W A z l a b c).1
  unfold own added
  dsimp only at k ⊢
  grind
theorem addedA_is {cca x R m z l ν} (h : UnderC φ cca x R m z l ν) :
    x ≤ 21 / 20 * ((z.g / m : Nat) * (153 / 100 * (advMLWE R.dist + φ.term (z.q + 2 ^ 34 * (z.n + 1)) R.solve)) +
      each z.k z.r (cca z.k z.r R.kem) + z.k * z.r * fails) + (ownA z (z.g / m) l ν + addedA z) := by
  have k := h.1
  unfold ownA addedA
  dsimp only at k ⊢
  grind
/-- The sums of these terms at q = 2^a and n = 2^b: a, b, static, adaptive. -/
theorem tableC : ∀ x ∈ [(64, 40, 172, 161), (64, 59, 153, 142), (128, 40, 117, 105), (128, 59, 117, 105)],
    Between (own (size x.1 x.2.1) (2 ^ 10) 0 + added (size x.1 x.2.1)) x.2.2.1 ∧
      Between (ownA (size x.1 x.2.1) (2 ^ 10) 0 (2 ^ 127) + addedA (size x.1 x.2.1)) x.2.2.2 := by decide +kernel
end Control
/-- info: 'Threshold.Moulin.Perm.secureC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.secureC
/-- info: 'Threshold.Moulin.Perm.secureCA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.secureCA
/-- info: 'Threshold.Moulin.Perm.secureCT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.secureCT
/-- info: 'Threshold.Moulin.Perm.secureC_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.secureC_of
/-- info: 'Threshold.Moulin.Perm.underC_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.underC_of
/-- info: 'Threshold.Moulin.Perm.Control.added_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.Control.added_is
/-- info: 'Threshold.Moulin.Perm.Control.addedA_is' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.Control.addedA_is
/-- info: 'Threshold.Moulin.Perm.Control.tableC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Perm.Control.tableC
end Threshold.Moulin.Perm
