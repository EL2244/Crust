import Selection.Spec.Mqom.Uniform
import Selection.Spec.MqomOne.Routines
import Selection.Spec.Sdith.Tree
/-! # The parameter sets, and the random function of `simulators:gen` -/
namespace Selection
open Faest
open Faest.Prog hiding pure bind

/-- The parameters of the specifications, and the lengths of the hash values for the fast sets. -/
def Parameters : Prop :=
  [Mqom.Params.fast, .short, .shorterCt, .shorterOt].map (fun P => [P.base, P.n, P.tau, P.ell, P.w, P.b, P.tail]) =
    [[4, 64, 17, 8, 9, 8, 128], [4, 64, 12, 11, 8, 16, 128], [1, 160, 10, 12, 18, 16, 32], [1, 160, 10, 13, 8, 16, 32]] ∧
  [Mqom.Params.fast, .short, .shorterOt].map MqomOne.tOpen = [119, 120, 110] ∧
  [Sdith.Params.fast, .fastCipher, .short, .shortCipher].map (fun P => (P.kappa, P.tau, P.tOpen, P.wPow, P.cipher)) =
    [(7, 18, 107, 4, false), (7, 17, 101, 11, true), (11, 11, 109, 9, false), (11, 11, 109, 9, true)] ∧
  [Mqom.Tag.xof0, .hash3, .xof5, .xof6, .hash7, .xof8].map (·.len .fast) = [128, 256, 448, 272, 256, 4096] ∧
  [Sdith.Tag.bavc, .aux, .lines, .matrix, .gamma, .indices, .keys, .cipherIndices].map (·.len .fast) =
    [256, 256, 256, 144000, 7680, 130, 512, 130]

/-- The values at distinct strings of 272 bits are independent and uniform, and all other values are those of `H`. -/
def Mqom.RandomKeysUniform : Prop := ∀ P (H : Hashes P),
  (∀ n (xs : Fin n → BitVec 272), (∀ j k, xs j = xs k → j = k) →
    Selection.SameLaw (do let H' ← randomKeys H; pure (Vector.ofFn fun j => H' .xof0 (toBits (xs j)))) (vec (bits _) n)) ∧
  Seeds.Always (fun H' => ∀ t x, t ≠ .xof0 ∨ x.length ≠ 272 → H' t x = H t x) (randomKeys H)

end Selection
