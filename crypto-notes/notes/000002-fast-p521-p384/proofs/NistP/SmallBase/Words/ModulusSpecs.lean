import NistP.Cert.Inv.Specs
import NistP.Spec.Params
/-! # What is checked of a subtraction by a certificate -/
namespace NistP.SmallBase.Words.Modulus
open NistP.Arith NistP.Cert.Inv

def diff : Spec where
  m := 0
  inp := side [] [] [limbs 64 0 9 1, limbs 64 9 9 1]
  out := side [bitRange 9] [] [(9, -2 ^ 576) :: limbs 64 0 9 1]
  prog := ⟨2, [.sub (.var 0) (.var 1)], [2]⟩

end NistP.SmallBase.Words.Modulus
