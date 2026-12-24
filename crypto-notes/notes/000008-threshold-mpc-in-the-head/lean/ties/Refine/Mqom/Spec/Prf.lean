import Refine.Mqom.Spec.Wire
import Selection.Spec.Threshold
/-! # The threshold protocol for MQOM, with SHAKE256 as its PRF and second digest -/
namespace Selection.Mqom
open Faest
open Selection.Protocol hiding K
open Standards.Fips202 (SHAKE256)
variable {P : Params} {n : Nat}

def byte (i : Nat) : Bits := toBits (BitVec.ofNat 8 i)
def ascii (s : String) : Bits := s.toList.flatMap (byte ·.toNat)

/-- SHAKE256 of a name and fields, each after its length in bytes. -/
def tagged (name : String) (fields : List Bits) (len : Nat) : Bits :=
  (SHAKE256 ((ascii name :: fields).flatMap fun x => toBits (BitVec.ofNat 64 (x.length / 8)) ++ x) len).toList

def keyLabel (pk : PK P) : Bits :=
  tagged "tmqom key" [ascii (match P with | .fast => "gf16-fast-ct" | _ => "gf16-short-ct"), pk.bits] 256

def mu (P : Params) (msg : Bits) : Prog (O P) Bits := do pure (toBits (← hash .hash3 msg))

def bound (pk : PK P) (msg : Bits) : Prog (O P) (Vector K 2) := do
  let y := tagged "tmqom message" [keyLabel pk, ← mu P msg] 256
  pure #v[blockAt y 0, blockAt y 1]

/-- Holder `i` has the point `i + 1`. -/
abbrev protocol (P : Params) (seeded : Bool) [DecidableEq (PK P)] (n t : Nat) (corrupt : List (Fin n)) : Protocol :=
  ⟨withOwner P seeded, n, t, fun i => ⟨.ofNat _ (i.val + 1)⟩, corrupt, 256, mu P, bound⟩

/-- In `Protocol` a ticket has an entry for every holder. The crate keeps those of the signers, so theirs come first
in the output of the PRF, and those of the other holders lie beyond what the crate reads. -/
def slot (signers : List (Fin n)) (beyond j : Nat) : Nat :=
  let l := signers.map (·.val)
  if j ∈ l then l.idxOf j else l.length + beyond + j

/-- One hash gives eight rows. -/
def row (seed : BitVec 256) (pk : PK P) (name : Bits) (i r : Nat) : K :=
  blockAt (tagged "tmqom seed PRF" [toBits (BitVec.ofNat 32 (r / 8)) ++ toBits seed ++ keyLabel pk ++ name ++ byte i] 1024) (r % 8)

variable {seeded : Bool} [DecidableEq (PK P)] {t : Nat} {corrupt : List (Fin n)}

/-- The rows hold the MAC key, the pads of the ticket and the pads of the table, whose entry 0 is last. This is meant for up to 32
holders. `coins` does not hash the list of signers, as the game uses each seed on one input only. -/
def prf : Prf (protocol P seeded n t corrupt) where
  coins seed := fun (pk, sid, i) =>
    let R := row seed pk sid.name i.val
    { δ := .ofFn (R ·), β := R 6
      s := .ofFn fun c => R (if c.val < 4 then 7 + c.val else 11 + 3 * slot sid.signers P.entries ((c.val - 4) % n) + (c.val - 4) / n)
      p := .ofFn fun c => R (11 + 3 * sid.signers.length + (c.val + P.entries - 1) % P.entries) }
  mask key := fun (pk, sid, Q, Y) =>
    let x := tagged "tmqom pair PRF" [toBits key, keyLabel pk, sid.name, sid.signers.flatMap (byte ·.val),
      tab 32 (Q.getD · false), vecBits Y] (128 * (4 + sid.signers.length + n))
    .ofFn fun c => blockAt x (if c.val < 4 then c.val else 4 + slot sid.signers 0 (c.val - 4))

/-- `standard`, for either kind of owner. -/
def functions (D : K → K → K) : (withOwner P seeded).Functions
  | .other q => standard P D (.other q)
  | .g j x => standard P D (.g j x)
  | .last ι μ c => standard P D (.last ι μ c)

/-- With the functions of the standard, this PRF and the keys `ring`, the honest party of the game draws no coins and replies `a`. -/
def Replies (D : K → K → K) (pk : PK P) (w : Vector K 2) (ring : (protocol P seeded n t corrupt).Keyring)
    (s : State (protocol P seeded n t corrupt)) (q) (a : (protocol P seeded n t corrupt).Api.R q) : Prop :=
  let G := protocol P seeded n t corrupt
  ∃ s' ring', ((G.oracles pk w q s).simulate (G.realPrf prf) ring).lift (S' := Sig.empty)
    (fun q => .pure (functions D q)) = .pure ((a, s'), ring')

end Selection.Mqom
