import Lang.KeccakProg
/-! Where Keccak itself is called. -/
namespace Threshold.KemApart
open Threshold.Lang

def noXof : Stmt → Bool
  | .seq a b | .ite _ a b => noXof a && noXof b
  | .for _ _ _ b | .call _ b .. => noXof b
  | .xof .. => false
  | _ => true
/-- Procedures of the sponge and of ML-KEM are reached only through the four procedures of ML-KEM, which ask no oracle. -/
def apart : Stmt → Bool
  | .seq a b | .ite _ a b => apart a && apart b
  | .for _ _ _ b => apart b
  | .call g b .. =>
    if ["kem_gen", "kem_enc", "kem_dec", "kem_ok"].contains g.name then noXof b
    else !["kem_".toList, "spon".toList, "kecc".toList, "stor".toList ++ ['e', '_']].any (·.isPrefixOf g.name.toList) && apart b
  | _ => true
end Threshold.KemApart
