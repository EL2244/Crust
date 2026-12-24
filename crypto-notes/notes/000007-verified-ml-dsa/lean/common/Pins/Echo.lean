import Signer.Stmt
import Signer.Spec
import Orc.Under
import Pins.Fill
/-! Three oracles, a signer that shows its key, and an adversary that uses it. -/
namespace MlDsa.Witness
open Skel Signer

/-- SHAKE128 gives zeros. SHAKE256 repeats the first 32 bytes of its input, and gives the byte fill on a seed with two bytes after it. -/
def echo : XQ → Chunk
  | (.shake256, x, _) => fun i => if x.length = 34 then fill else .ofNat 256 (x.getD (i % 32) 0)
  | _ => fun _ => 0
/-- All bytes are 0, so that each mask is too long. -/
def zero : XQ → Chunk := fun _ _ => 0
/-- All bytes are 255, which every sampler refuses. -/
def dry : XQ → Chunk := fun _ _ => 255

/-- The specification, but a call with the flag first shows the private key, as the event ch. -/
noncomputable def telling (ch : Bytes → Ev) (flag : Bool) : Exec := fun e ins => (Spec.exec e ins).map fun l =>
  if flag then ch (if e = .keygen then (reply l).2 else ins.dropLast.getLastD []) :: l else l
def words : Ans → Bytes
  | .seen (.leak x :: _) | .seen (.reveal x :: _) | .seen (.hash _ x _ :: _) => x
  | _ => []
/-- Makes a key, gives the command c with the flag, and signs M with the first words that it sees as the key. -/
noncomputable def thief (c : Cmd) (M : Octets) : Prog (Cmd × Bool) Ans Forgery :=
  .ask (.make, false) fun _ => .ask (c, true) fun a => ((lift (Spec.sign false false (words a) M.nat (.replicate 32 0))).mapQ (·, false)).map
    fun l => (c.isMake, M, (reply l).1.map (.ofNat 256))
/-- The chance that A wins against this signer under echo. -/
noncomputable def stolen (ch : Bytes → Ev) (strong : Bool) (A : Prog (Cmd × Bool) Ans Forgery) : Rat :=
  (Orc.under echo ((A.via (fun w c => step (telling ch c.2) w c.1) {}).bind fun r => won strong r.1 r.2)).Pr id
end MlDsa.Witness
