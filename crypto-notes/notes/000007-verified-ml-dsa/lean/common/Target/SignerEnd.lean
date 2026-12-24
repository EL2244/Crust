import Target.SignerStmt
import Target.SwapLaws
import Target.UsesLeaky
import OnProgram.Joined
import OnBinary.End
import Leaky.End
/-! The end theorems for the signer, from SelfTargetMSIS in the standard form. -/
namespace MlDsa.Signer.Std
open Skel Skel.Q Classical Target Processor
variable {T : Turn} {U : Quant.QRed → Solver} {F : Rat} {X : Type} {run : X → Exec} {off : X → Cmd → Nat}

attribute [local irreducible] Problems.succSTM Problems.advMLWE succMSIS termQ term
theorem adv_le {B : Red} {e : Rat} (h : Problems.succSTM B.solve ≤ e) (s : Bool) : B.adv s ≤ adv B e s :=
  Rat.add_le_add_right.2 (Rat.add_le_add_left.2 h)
theorem secure_of (h : Tight F T) {red} (o : Signer.Secure run off red) (u : ∀ A q k n, A.Budget (·.1.isXof) q → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isSign) n → ∀ g, Reads (all q k n) (red A g).toRed) : Secure T F run off red := fun s A q k n h0 h1 h2 h3 =>
  have w := o s A q k n h0 h1 h2 h3
  ⟨Rat.le_trans w.1 (lsum_le fun g _ => Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (adv_le (h.term (w.2 g)).1 s))),
    fun g => ⟨(h.term (w.2 g)).2, u A q k n h1 h2 h3 g⟩⟩
theorem up {e x y a b c d : Rat} (he : 0 < e) (h : x ≤ y) :
    (1 + e) * ((1 + 1 / 2 ^ 60) * x + a + b + c) + d ≤ (1 + e) * ((1 + 1 / 2 ^ 60) * y + a + b + c) + d :=
  Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (Rat.add_le_add_right.2
    (Rat.mul_le_mul_of_nonneg_left h (by decide +kernel))))) (by grind))
theorem secureQ_of (h : TightQ F U) {red} (o : Signer.SecureQ run off red) (u : ∀ G A q k n, Quant.Plain A → A.Budget (·.1.isXof) 1 q →
    A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isSign) 0 n → ∀ g, ReadsQ (all q k n) (red G A g).toQRed) : SecureQ U F run off red :=
  fun s G A x q k n e he hP h0 h1 h2 h3 =>
  have w := o s G A x q k n e he hP h0 h1 h2 h3
  have t := fun g => h.term (B := (red G A g).toQRed) (fun M t => ((w.2 g M).2 t).1) fun sb M t => ((w.2 g M).2 t).2 sb
  ⟨Rat.le_trans w.1 (lsum_le fun g _ => up he (adv_le (B := (red G A g).den) (t g).1 s)),
    fun g => ⟨⟨(t g).2, u G A q k n hP h1 h2 h3 g⟩, fun M => (w.2 g M).1⟩⟩

variable {J : Type} [FinSum.FinT J] [Nonempty J] {D : Skel.Dist (Maps J)} (hD : Fits D F)
include hD
open OnProgram (entry fine)
/-- **On the algorithm that shows more.** -/
theorem leaky : Secure (Target.reduce D) F (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Leaky.reduce :=
  secure_of (tight hD) Leaky.secure fun A _ _ _ a b c => Leaky.uses still A a b c
theorem leakyQ : SecureQ (Target.reduceQ D) F (fun _ : Unit => Leaky.exec) (fun _ _ => 0) Leaky.reduceQ :=
  secureQ_of (tightQ hD) Leaky.secureQ fun G A _ _ _ p a b c => Leaky.usesQ G A p a b c
end MlDsa.Signer.Std
