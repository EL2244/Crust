import Refine.Rime.Witness.Whole
import Refine.Rime.Statement.Bodies
import Refine.Rime.Witness.Real.Case
import Fips204.Witness.Vectors
/-! # A run on the true hashes

The translated code runs with the translated bodies of SHAKE256, SHAKE128, KMACXOF256 and ML-DSA, and with any calls of
ML-KEM that keep their law, since no step here calls ML-KEM. Rime.Tie.witness shows that such calls exist. The run starts from
recovery data that hold chosen secrets and certificates, so key generation does not run, and no identity key signs. The salts
are chosen too, and one value of fresh bytes serves both parties at Offer and Commit. It is one run. The claim fixes the seeds,
the head, rho and the message of Witness/Real/Case and two digests, and the proof takes the other bytes of that file. -/
noncomputable section
namespace RimeReal
open Classical Aeneas Aeneas.Std Result Rust rime Rime Rime.Tie Rime.Tie.Witness.Whole
open Common hiding fixed
open Fips204.Witness (hex)

/-- From the Reveal requests r to the signature sig. Each message passes as it was sent. -/
def Closes [rime.Ext] {n : ℕ} (y : group.Group) (x : Fin n → session.Signer) (sig : Text) (k : Fin n → session.Committed)
    (t : coordinator.Session) (r : Fin n → Text) (S : U16) (ctx msg : Slice U8) : Prop :=
  bytes ctx.val = [] ∧ bytes msg.val = message ∧ ∃ (p : Fin n → _) (z : Fin n → _) (e g a : Fin n → Text), ∃ t' v t'',
    (∀ j, session.Signer.read_reveal (x j) (k j) (r j).deref = ok (.Ok (p j)) ∧ session.Signer.reveal (x j) (p j) y.gid S ctx msg = ok (.Ok (z j, e j))) ∧
    Step (coordinator.Session.revealed t y) e g t' ∧ (∀ j, session.Signer.sign (x j) (z j) (g j).deref = ok (.Ok (a j))) ∧
    v.val = .ofFn a ∧ coordinator.Session.signed t' y v = ok (.Ok (some sig), t'')
/-- On a description with the head of Case, both parties recover their shares and sign the message with the coordinator. FIPS
204's Verify accepts the signature under the group's key. The key and the signature have these digests, which fix them.
Neither the matrix nor the high part of the key is zero, which alone does not make a key hard to sign under. -/
def Signs : Prop := ∀ (X : rime.Ext) (φ : Fns) (κ : Caps 2) (O : Oracles (ρ := rowAt 3) φ κ), Computes (X := X) φ O →
  let _ := keyed (hashed X)
  ∃ (d : Slice U8) (data : Text) (y : group.Group) (s : Fin 2 → _) (x : Fin 2 → _) (pk : Slice U8) (sig : Text),
    head <+: bytes d.val ∧ (∀ j, key (s j) = seed j) ∧ group.group d data.deref = ok (.Ok y) ∧
    (∀ j, session.Signer.recover (s j) d data.deref = ok (.Ok (x j))) ∧ Opens y x (Closes y x sig) ∧ group.Group.public_key y = ok pk ∧
    Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used (bytes pk.val) message (bytes sig.val) [] = some (some true) ∧
    Fips204.real.h (bytes pk.val) 32 = hex 32 0x8d1d9529edec2c864e5310f56376484c1fdfe37e4426cf0050643b31fc113241 ∧
    Fips204.real.h (bytes sig.val) 32 = hex 32 0xe0f4a05e2c38f866f6694c32efdb2bef94d84b1423997945b317ac97bfe5909f ∧
    ∃ A t, Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used rho.bytes = some A ∧ Fips204.toMat A ≠ 0 ∧
      bytes pk.val = (PK.mk rho (Fips204.toMat A) t).encode ∧ t ≠ 0
end RimeReal
