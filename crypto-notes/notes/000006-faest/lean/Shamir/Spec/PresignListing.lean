import Shamir.Spec.Programs
import Rep3.Spec.PresignListing
/-!
# The listing for presigning at t-of-n

This follows Rep3/Spec/PresignListing.lean. The trees, the constraints and the hashes are those of that file. The key shares, the ticket
and the sharings are those of a group with any n and t. The proof is in Shamir/EndToEnd/Presign.lean.
-/
namespace Faest.Shamir
open Rep3 hiding Batch Presigning Presigner presignProgram
open List (range)

/-- What the listing depends on. -/
structure Presigner (G : Group) where
  H : Query → G.C.Ans
  pk : PK G.C.P
  batch : Batch G
  /-- the gadget for each layer of S-boxes, which may depend on the iv_pre of the sessions -/
  plan : (Nat → Bits) → List Stretch
  maskedH5 : Bool
  sched : Scheduler

namespace Presigner
section
variable {G : Group} (P : Presigner G)

/-- For the parts that do not depend on the signers. -/
def common : Rep3.Presigner G.C := ⟨P.H, P.pk, ⟨none, P.batch.size, false, P.batch.early, P.batch.compact⟩, P.plan, P.maskedH5, P.sched⟩

/-- The inputs and the coins, as wires. -/
def wires (s : State) : Presigning G :=
  ⟨P.H, P.pk, P.batch, fun i j => inputElement _ 0 (P.batch.blockAt i + j) s, fun j => coinElement _ j s⟩

def ivCoins : List Nat := tab P.batch.size fun j => P.batch.coinAt j + 1

/-- ω, and for each session r, with O2 also p, and without O1 also the coefficients. -/
def otherCoins : List Nat := (range (P.batch.coinAt P.batch.size)).filter fun n =>
  let c := (n - 1) % (9 + (G.t - 1) * P.batch.width)
  c = 0 ∨ (2 ≤ c ∧ c < 9 ∧ P.batch.early) ∨ (9 ≤ c ∧ !P.batch.normal)

/-- ⟨δ_i, (v, 0)⟩ for each session and signer, in the first round. -/
def timesKeys (v : Nat → Sec (Vector G.K 7)) : Build (Nat → G.Party → Sec G.K) :=
  range P.batch.size |> Build.each default fun j => P.batch.signers |> Build.each default fun i => do
    let z ← List.finRange 7 |> Build.each default fun c : Fin 7 => mulField 0 (fun s => (P.wires s).δ j i c) fun s => (v j s)[c]
    pure fun s => GF.sumOver fun c => z c s

/-- Presigning.maskedShares, as a linear function of a, the ⟨δ_i, (a, 0)⟩, the nodes, the inputs and the coins. -/
def maskedShares (R : Presigning G) (j : Nat) (a : Vector G.K 7) (δa : G.Party → G.K) (nodes : G.Nodes) : List G.K :=
  let b := P.batch
  let secret := a.toList ++ (b.signers.flatMap fun i => [R.β j i + δa i, R.δ j i 7, R.δ j i 8]) ++
    (b.code.encode nodes).toList.take b.treeWidth
  let offset i c := if b.normal then b.spread (fun h => secret.getD c 0 + R.pad j h c) i
    else GF.sumOver fun d : Fin (G.t - 1) => R.slope j d c * G.point i ^ (d.val + 1)
  b.receivers.flatMap fun i => tab b.width fun c => secret.getD c 0 + offset i c + R.pad j i c

def deal (S : Nat → Sec (Secrets G.C)) (a : Nat → Sec (Vector G.K 7)) (δa : Nat → G.Party → Sec G.K) : Listing :=
  .revealEach P.batch.size (P.batch.receivers.length * P.batch.width * G.C.P.lam)
    (fun j s => bitsK (P.maskedShares (P.wires s) j (a j s) (δa j · s) (S j s).nodes)) fun _ => .done

def tickets (S : Nat → Sec (Secrets G.C)) (a : Nat → Sec (Vector G.K 7)) (δp : Nat → G.Party → Sec G.K) : Listing :=
  if P.batch.early then
    .revealEach P.batch.size (7 * G.C.P.lam) (fun j s => bitsK (G.plus (a j s) ((P.wires s).p j)).toList) fun v =>
    P.deal S a fun j i s => δp j i s + GF.sumOver fun c : Fin 7 => (P.wires s).δ j i c * ⟨ofBits _ ((v j).drop (G.C.P.lam * c))⟩
  else .compute P.sched 1 (P.timesKeys a) (P.deal S a)

/-- All that follows a passed key check. -/
def respond (ivpre : Nat → Bits) (S : Nat → Sec (Secrets G.C)) (δp : Nat → G.Party → Sec G.K) : Listing :=
  .revealEach P.batch.size ((Rep3.Presigner.comSizes G.C).sum + Rep3.Presigner.cSize G.C + G.C.P.ell) (fun j s => (S j s).commitment) fun com =>
  .revealEach P.batch.size (8 * G.C.P.lam) (fun j s => (S j s).voleHashes (P.common.ch1 (ivpre j) (com j))) fun hashes =>
  P.tickets S (fun j s => (S j s).a (P.common.ch2 (ivpre j) (com j) (hashes j))) δp

/-- ω (θ + ξ (ξ² + k)), in two rounds. -/
def keyCheck (t : Nat) : Build (Sec G.K) := do
  let x s := (P.wires s).triple
  let tag ← mulField t (fun s => (x s)[1]) fun s => (x s)[1] * (x s)[1] + (x s)[0]
  mulField (t + 1) (fun s => (P.wires s).coin 0) fun s => (x s)[2] + tag s

end

variable {set : ParamSet} {T : Tables set.params} {sk : Bool} {n t f : Nat} {records : Bool}
  (P : Presigner ⟨faest set T sk, n, t, f, records⟩)

/-- The key check, the secrets of each session, and the ⟨δ_i, (p, 0)⟩. -/
def circuit (ivpre : Nat → Bits) :
    Build (Sec (faest set T sk).K × (Nat → Sec (Secrets (faest set T sk))) × (Nat → Fin n → Sec (faest set T sk).K)) := do
  let δp ← (if P.batch.early then P.timesKeys fun j s => (P.wires s).p j else pure default)
  let iv j := P.common.iv (ivpre j)
  let F ← forestCircuit set T sk (P.plan ivpre) 1 P.batch.size iv (fun j => withHash P.H ((faest set T sk).uhash (iv j))) P.pk.x
    (fun s => (P.wires s).triple[0].val) fun j s => (P.wires s).root j
  let r := 1 + ((P.plan ivpre).map Stretch.rounds).sum
  let S ← range P.batch.size |> Build.each (fun _ _ => {}) fun j => Rep3.Presigner.session P.common r (iv j) F j
  let check ← P.keyCheck (r + h5Rounds P.maskedH5 + 3)
  pure (check, S, δp)

def listing : Listing :=
  .drawElements (faest set T sk).P.lam P.ivCoins <|
  .revealEach P.batch.size 128 (fun j s => toBits ((P.wires s).ivpre j)) fun ivpre =>
  .drawElements (faest set T sk).P.lam P.otherCoins <|
  .compute P.sched 0 (P.circuit ivpre) fun (check, S, δp) =>
  .reveal (fun s => toBits (check s).val) fun v => if true ∈ v then .done else P.respond ivpre S δp

end Presigner

/-- For the four sets with λ = 128, any n and t, all hashes whose H₅ is SHAKE128, proper batches, sound schedulers and plans with the
right number of layers. -/
def PresignListingValid : Prop := ∀ (set : ParamSet) (T : Tables set.params) (sk : Bool) (n t f : Nat) (records : Bool),
  set.params.lam = 128 → ∀ P : Presigner ⟨faest set T sk, n, t, f, records⟩, IsShake P.H → P.batch.proper = true →
    (∀ ivpre, ((P.plan ivpre).map Stretch.depth).sum = forestDepth set) → P.sched.Sound →
    P.listing.Valid (presignProgram P.H P.pk P.batch)

end Faest.Shamir
