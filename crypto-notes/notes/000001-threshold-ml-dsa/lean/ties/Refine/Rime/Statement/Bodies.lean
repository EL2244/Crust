import Refine.Rime.Statement.Outside
import Refine.Mldsa.Abs
import Refine.Mldsa.Statement.Listed
import Rust.RimeHash.Funs
/-! # What hash.rs and the calls of ML-DSA-87 compute

The file hash.rs and four functions of ext.rs are translated a second time, down to Keccak-p. They meet the laws of
Computes at SHAKE256, SHAKE128, KMACXOF256 and FIPS 204, within the crate mldsa's bounds on loops. So of the outside calls ML-KEM-1024 alone keeps a law. The
sampler's tables use num-bigint, which Rust/Gauss/Models reads as the integers. -/
noncomputable section
namespace Rime.Tie
open Classical Fips204 Refine.Mldsa

/-- The instance with the translated bodies of F and ML-DSA-87, which the game keeps beside random tables. -/
abbrev keyed (X : rime.Ext) : rime.Ext :=
  have : rime_hash.Ext := { X.toExt with }
  { X with hash_f := rime_hash.hash.f, ext_identity := rime_hash.ext.identity, ext_sign := rime_hash.ext.sign
           ext_verify := rime_hash.ext.verify }
/-- The instance with the translated bodies of SHAKE256, SHAKE128 and the coordinator's Verify. -/
abbrev hashed (X : rime.Ext) : rime.Ext :=
  have : rime_hash.Ext := { X.toExt with }
  { X with hash_shake256 := rime_hash.hash.shake256, hash_shake128 := rime_hash.hash.shake128
           ext_verify_stock := rime_hash.ext.verify_stock }
/-- F is KMACXOF256 on the purpose, the counter and the label, and the scheme is ML-DSA-87 within the crate mldsa's bounds on loops, with the key of a seed. A blank
key neither signs nor verifies. -/
def Fns.stock (φ : Fns) : Fns :=
  { φ with
    F := fun k purpose n label i => Keccak.kmacXof256 k.bytes (.ofNat 256 purpose :: Rust.le 4 n ++ label.bytes) (ascii "rime") i
    made := fun k => (keyGen ml87 real used k.bytes).isSome
    pub := fun k => (keyGen ml87 real used k.bytes).elim 0 fun x => Rust.fix 2592 x.1
    sign := fun k ctx msg rnd => (keyGen ml87 real used k.bytes).bind fun x => if Filled ml87 x.1 then
      (Fips204.sign ml87 real used x.2 msg ctx rnd.bytes).join.map (Rust.fix 4627) else none
    verify := fun vk ctx msg sig => Filled ml87 vk.bytes ∧ Fips204.verify ml87 real used vk.bytes msg sig.bytes ctx = some (some true) }
/-- If X meets the laws at some functions and streams, then X with either group of bodies meets them at the standards'. -/
def Bodies : Prop := ∀ (X : rime.Ext) (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ κ), Computes (X := X) φ O →
  Computes (X := keyed X) φ.stock (⟨O.shake256, O.shake128⟩ : Oracles φ.stock κ) ∧
    Computes (X := hashed X) φ (⟨Keccak.shake256, Keccak.shake128⟩ : Oracles φ κ)
end Rime.Tie
