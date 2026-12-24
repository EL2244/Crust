import Potluck.Spec.StaticGame
import Potluck.Spec.Sanity
/-! # The static game is not vacuous (proved in `Potluck/Static/Checks.lean`) -/
namespace Faest.Static.Sanity
open Prog hiding pure bind
open Checks (Plan combine1 combine2 lateSign AllGroups)
variable {G : Group}

def locally {α : Type} (p : Prog G.C.O α) : Prog (Api G) α := p.lift fun q => ask (S := Api G) (.ro q)

def foundIn : G.Reply → Option (G.C.Key × BitVec 32) | .pads c _ => some c | _ => none

/-- `Checks.online`, for this interface and without a search: the challenge and the counter come from the first
answer of Round 2. No member of the quorum is corrupt, so the known masks sum to zero. -/
def online (pk : PK G.C.P) (p : Plan G) (b : G.Blob) (msg : Bits) : Prog (Api G) (Option (Signature G.C.P)) := do
  let mu ← locally (G.C.digest pk msg)
  let ys ← mapList (β := Option G.Word) (fun i => ask (S := Api G) (.round1 p.sid i p.Q msg (.replicate _ 0))) (G.members p.Q)
  let w := combine1 G p.sid b mu (G.members p.Q) ys
  let a : Vector G.K 7 := Vector.ofFn fun j => w j
  let rs ← mapList (β := G.Reply) (fun i => ask (S := Api G) (.round2 p.sid i msg a (w (7 + i)))) p.R
  pure ((rs.head?.bind foundIn).map fun (ch3, ctr) => G.C.assemble b.pub a mu ch3 ctr (combine2 G p.sid b ch3 p.R rs))

/-- One key check, one session and the two rounds. -/
def coordinator (pk : PK G.C.P) (p : Plan G) (msg : Bits) : Prog (Api G) (Option (Signature G.C.P)) :=
  .query (.check p.sid.first default) fun _ =>
  .query (.presign 0 p.sid (.replicate _ ⟨default, default, 0, default⟩)) fun
    | .ok b _ => online pk p b msg
    | _ => pure none

def thresholdSign (E : Setup G) (F : Prf G) (p : Plan G) (k : G.C.Key) (pk : PK G.C.P) (lbl : G.C.Mu) (msg : Bits) :
    Prog G.C.O (Option (Signature G.C.P)) := withPrf F do
  let share ← G.deal ⟨k⟩
  pure (← (coordinator pk p msg).simulate (oracles E k pk lbl share) {}).1

/-- If the parties that input key shares or answer are honest, a first session with the table gives exactly the
distribution of a single signer with uniform coins, for any hash, any PRF and any labels. -/
def SameDistribution : Prop := AllGroups fun G => ∀ (E : Setup G) (p : Plan G), p.Valid → E.code p.sid = .table G →
  (∀ i ∈ p.sid.first.toList ++ G.members p.Q ++ p.R, i ∉ E.corrupt) → ∀ H F k pk lbl msg D,
  probWith H (thresholdSign E F p k pk lbl msg >>= D) = probWith H (lateSign G.C k pk msg >>= D)

/-- Interpolate the key from the shares of `victims`, and sign the empty message. -/
def thief (victims : Vector G.Party G.t) : Forger G := fun pk shares => do
  let x := G.interpolate victims fun p => (shares victims[p]).getD default
  let σ ← locally (G.C.sign' x[0].val pk [] 0)
  pure ([], [(σ.map Signature.toBits).getD []])

/-- With `t` corrupt parties this efficient forger wins as often as the owner of the key signs successfully. -/
def ThresholdSharp : Prop := AllGroups fun G => ∀ (E : Setup G) (victims : Vector G.Party G.t), victims.toList.Nodup →
  (∀ i ∈ victims.toList, i ∈ E.corrupt) → ∀ H F strong,
  probWith H (game E F strong (thief victims)) = probWith H do
    let (k, pk) ← G.C.keyGen
    let σ ← G.C.sign' k pk [] 0
    G.C.verifyBits' pk [] ((σ.map Signature.toBits).getD [])

/-- A name of `realPrf` has one uniform key, for both kinds of input, and another name has an independent key. -/
def OneKeyPerName : Prop := ∀ (G : Group) (F : Prf G) a b x y,
  withPrf F (.query (.coins a x) fun u => .query (.mask b y) fun v => pure (u, v)) = do
    let κ ← bits _
    let κ' ← if b = a then pure κ else bits _
    pure (F.coins κ x, F.mask κ' y)

end Faest.Static.Sanity
