import Graupel.Proof.Gauss.Text
noncomputable section
namespace Graupel.Proof.Hops
open Classical Finset Function Common

structure Scheme where
  (VK SK Sig : Type) (gen : Key → VK × SK) (sign : SK → (ctx msg : Bytes) → Key → Option Sig)
  (verify : VK → (ctx msg : Bytes) → Sig → Bool)
structure Kem where
  (EK DK CT : Type) (gen : Dig → EK × DK) (valid : EK → Bool) (enc : EK → Key → CT × Key) (dec : DK → CT → Key)
abbrev Prf := Key → (purpose ctr : ℕ) → Dig → Block
inductive Use
  | id (ctr : ℕ) (lab : Dig) | nonce (lab : Dig) | mask (m : ℕ) (lab : Dig) | sd (lab : Dig) | rnd (lab : Dig)
  | coins (lab : Dig) | piece (lab : Dig) | seeds (lab : Dig) | dither (lab : Dig)
abbrev Use.Ans : Use → Type
  | id .. => Dig | mask .. => Fin 99 → Block | sd _ => Seed | rnd _ => Key | coins _ => Fin 160 → ByteString 8
  | seeds _ => Fin 160 → Seed × Seed | nonce _ | piece _ | dither _ => Strings
def Block.cut (b : Block) (a m : ℕ) : ByteString m := fun i => b (.ofNat _ (a + i))
def Prf.use (F : Prf) (K : Key) : (u : Use) → u.Ans
  | .id c lab => (F K 1 c lab).cut 0 64
  | .nonce lab => fun i => F K 2 i lab
  | .mask m lab => fun i => F K 3 (256 * m + i) lab
  | .sd lab => (F K 4 2 lab).cut 0 48
  | .rnd lab => (F K 4 3 lab).cut 0 32
  | .coins lab => fun i => (F K 5 i lab).cut 0 8
  | .piece lab => fun i => F K 7 i lab
  | .seeds lab => fun i => ((F K 8 i lab).cut 0 48, (F K 8 i lab).cut 48 48)
  | .dither lab => fun i => F K 9 i lab

end Graupel.Proof.Hops
