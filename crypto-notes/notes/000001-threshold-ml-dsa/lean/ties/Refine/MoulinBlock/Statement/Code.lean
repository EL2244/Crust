import Refine.MoulinBlock.Statement.Online
import Refine.MoulinUnaided.Statement.Game
/-! # A party's messages, computed by the translated code

Key generation and resharing are the calls of moulin-unaided, as Refine.MoulinUnaided.Code runs them. The functions here are those of a
block and its attempts. Each takes what the model's function of the same name takes, hands these values to the code as Rust
values, runs the translated calls in the order of the session at the key's parameter set, and reads the result back. -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin Rust moulin_unaided Finset
open _root_.MoulinUnaided (Auth)
open Refine.MoulinUnaided (Setup Elt RowsAre readAs readF readSig)
open Refine.MoulinUnaided.Code (slice word ints key kept)
open _root_.Block (Fetched Val Field τ)
open MoulinTracked.Signer (Slot)
open moulin_core (field.Fq.Insts.Moulin_coreFieldScalar)
variable [g : Grade]

/-! ## The model's values in the form of a batch -/
/-- All that a party fetched but its attempts. -/
def keyed (me : Fetched) : _root_.MoulinUnaided.Fetched := ⟨me.keying, (me.batch.1, me.batch.2.1, 0), me.wide, (0, me.pads.2), 0, me.dealt, 0⟩
/-- A message without packed commitments, field by field. -/
def renamed (y : _root_.MoulinUnaided.Val) : Val
  | .load => y .load | .conv => y .conv | .seed => y .seed | .opened => y .opened | .dw => 0
  | .W => y .W | .v => y .v | .masked => y .masked | .z => y .z
def committee (c : Committee τ) : Committee _root_.MoulinUnaided.τ := ⟨c.T, c.parties, c.label⟩

namespace Code
variable (σ : Setup) [X : Ext] (me : Fetched) (first : Bool) (pk : PK)
/-! ## A block -/
def params := σ.hand fun p => ParamsAre p g.size
def rows (i : Slot) : online.AttemptRows := σ.hand (RowsAre (settingOf me true first pk 0 0 i) (me.pub i))
def hidden (i : Slot) :=
  batch.lifting.hide_commitment (params σ) (key σ pk).matrix (rows σ me first pk i)
    (slice σ (Fin.append (me.pads.1 i).1 (me.pads.1 i).2)) (ints σ (me.dithers i).1) (ints σ (me.dithers i).2)
def hiddenMessage (i : Slot) : Result Val := do
  let r ← hidden σ me first pk i
  ok (Field.dw.of (Pi.single i (readAs _ r.2.val)))
def batchFirst (l : Fp) (dealt D₀ : Auth) : Result Val := do
  let x ← MoulinUnaided.Code.load σ (kept σ (keyed me) first) l dealt D₀
  let w ← (univ : Finset Slot).toList.mapM (hiddenMessage σ me first pk)
  ok (renamed x + w.sum)

/-! ## An attempt -/
variable (i : Slot) (dw : Fin 768 → Fp)
def sentW := do
  let r ← hidden σ me first pk i
  let x ← batch.lifting.attempt (params σ) (rows σ me first pk i) r.1 (slice σ dw)
  online.open_w x
def openW : Result Val := do
  let r ← sentW σ me first pk i dw
  ok (Field.W.of (readAs _ r.2.val))
def openV (D : Auth) (msg : Bytes) (W' : Fin 768 → Fp) : Result (Option (online.SentV × U64)) := do
  let r ← sentW σ me first pk i dw
  let loaded ← batch.lifting.loaded (key σ pk) (params σ) (slice σ (MoulinUnaided.authValues D))
  let mu ← moulin_core.fips.PublicKey.mu (key σ pk) (σ.hand fun s => bytes s.val = msg)
  online.open_v r.1 loaded mu (σ.hand fun w => Below P w.val W')
def openCheck (s : online.SentV) (v' : Fp) : Result Val := do
  let r ← online.open_check s (params σ) (word σ v')
  ok (Field.masked.of (readF (n := 1) r.2.val 0))
/-- The share of s₁ is L_i sq_i plus its pad, where sq_i is the dealt point plus the dq of its session. -/
def respond (s : online.SentV) (v' : Fp) (σ' : F) (l : Fq) (dealt : Vec 5 Fq) (dq : Vec 5 ℤ) : Result Val := do
  let sq ← convert.shifted field.Fq.Insts.Moulin_coreFieldScalar (slice σ dealt) (slice σ (modq dq))
  let ks ← load.signing_share (word σ l) sq.deref
  let r ← online.open_check s (params σ) (word σ v')
  let z ← online.respond r.1 (σ.hand fun x => Elt x σ') (σ.hand fun x => Below q x.val (readAs q ks.val + me.pads.2))
  ok (Field.z.of (readAs _ z.val))
/-- The coordinator runs rounds 1 to 3 on zero shares, with the public part of the nonce as ties, and then assembles. The
outer none says that no offset passed. It is given D = 0 and its own v for the returned sums, which its result does not read. -/
def gather (pub : Vec 5 Fp × Vec 6 Fp) (msg : Bytes) (W' : Fin 768 → Fp) (Z : Vec 5 Fp) : Result (Option (Option Sig)) := do
  let x ← batch.lifting.attempt (params σ) (rows σ { (default : Fetched) with pub := fun _ => pub } false pk (0 : Fin 238))
    (alloc.vec.Vec.new _) (slice σ (0 : Fin 768 → Fp))
  let r ← online.open_w x
  let loaded ← batch.lifting.loaded (key σ pk) (params σ) (slice σ (MoulinUnaided.authValues 0))
  let mu ← moulin_core.fips.PublicKey.mu (key σ pk) (σ.hand fun s => bytes s.val = msg)
  let o ← online.open_v r.1 loaded mu (σ.hand fun w => Below P w.val W')
  match o with
  | none => ok none
  | some (s, v) => do
    let c ← online.open_check s (params σ) v
    let y ← online.assemble c.1 (key σ pk) mu (σ.hand fun z => Below P z.val Z)
    ok (some (y.map fun y => readSig (bytes y.val)))
end Code
end Refine.MoulinBlock
