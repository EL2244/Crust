import Rust.Gen.Funs
import Rust.Spec.Contracts

/-!
# Keys as the claims read them

The fields of a key are private, so a key is a value that the crate's methods returned. It may come from
another call than the one in a claim, with other routines, addresses and random bytes.
-/

open Aeneas Aeneas.Std Result fastfrodo fastfrodo.frodo

namespace FrodoAsm.Verus.Kem

/-- The read number `n` of the random source. -/
def draw [o : Outside] (n : Nat) : Draw := ⟨o.read n, by8 ((List.range 112).map (o.drawn n))⟩

/-- `pk`. -/
def pkOf (key : kem.PublicKey) : Seq u8 := by8 key.pk.val

/-- `sk`. -/
def skOf (key : kem.SecretKey) : Seq u8 := by8 (held key.sk)

variable [Unspecified]

/-- A result that is `Ok` exactly if `c` holds, and then with a value that meets `post`. -/
def OkIff {α ε : Type} (c : Prop) (post : α → Prop) : core.result.Result α ε → Prop
  | .Ok x => c ∧ post x
  | .Err _ => ¬c

namespace Standard

def paramSet (alg : Algorithm) : ParamSet := ⟨vLevel alg.level, vPrg alg.prg, false⟩

/-- A private key, with the seeds that it was computed from, if any. -/
inductive Private : DecapsulationKey → Option (Seq u8) → Prop
  | generate [Outside] [Contracts] {alg key n m} : (DecapsulationKey.generate alg).run n = ok (.Ok key, m) →
      Private key (some (Seq.take (draw n).bytes (seed_len (params (paramSet alg)))))
  | from_seed [Outside] [Contracts] {alg bytes key} : DecapsulationKey.from_seed alg bytes = ok (.Ok key) →
      Private key (some (Seq.take (by8 bytes.val) (seed_len (params (paramSet alg)))))
  | from_bytes [Outside] [Contracts] {alg bytes key} : DecapsulationKey.from_bytes alg bytes = ok (.Ok key) →
      Private key none

inductive Public : EncapsulationKey → Prop
  | from_bytes [Outside] [Contracts] {alg bytes key} : EncapsulationKey.from_bytes alg bytes = ok (.Ok key) →
      Public key
  | of_private {dk seed key} : Private dk seed → dk.encapsulation_key = ok key → Public key
  | clone {key copy} : Public key → EncapsulationKey.Insts.CoreCloneClone.clone key = ok copy → Public copy

end Standard

namespace Ephemeral

def paramSet (alg : ephemeral.Algorithm) : ParamSet := ⟨vLevel alg.level, vPrg alg.prg, true⟩

inductive Private : ephemeral.DecapsulationKey → Option (Seq u8) → Prop
  | generate [Outside] [Contracts] {alg key n m} :
      (ephemeral.DecapsulationKey.generate alg).run n = ok (.Ok key, m) →
      Private key (some (Seq.take (draw n).bytes (seed_len (params (paramSet alg)))))
  | from_bytes [Outside] [Contracts] {alg bytes key} :
      ephemeral.DecapsulationKey.from_bytes alg bytes = ok (.Ok key) → Private key none

inductive Public : ephemeral.EncapsulationKey → Prop
  | from_bytes [Outside] [Contracts] {alg bytes key} :
      ephemeral.EncapsulationKey.from_bytes alg bytes = ok (.Ok key) → Public key

end Ephemeral

end FrodoAsm.Verus.Kem
