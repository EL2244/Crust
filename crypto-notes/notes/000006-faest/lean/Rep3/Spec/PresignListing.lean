import Rep3.Spec.Programs
import Rep3.Spec.Forest
import Rep3.Spec.KeccakCircuit
import Rep3.Spec.ConstraintCircuit
/-!
# The listing for presigning (`app:mpc-listing` of the paper)

It opens `iv_pre`, does all its products, checks them once, and then opens the key check, the commitments, the VOLE hashes, `a + p`
and the masked shares. Without option O2 the ticket needs one more layer and a second check. The stages and openings are in the order of the
implementation, which draws `r` and `ω` later. `ListingStatement.lean` has the claims.
-/
namespace Faest.Rep3
open List (range)

/-- Open `n` bits for each session, in one round. -/
def Listing.revealEach (size n : Nat) (x : Nat → Sec Bits) (next : (Nat → Bits) → Listing) : Listing :=
  .reveal (fun s => (range size).flatMap fun j => tab n fun c => (x j s).getD c false) fun v => next fun j => (v.drop (n * j)).take n

def pieces : List Nat → Bits → List Bits
  | [], _ => []
  | n :: ns, v => v.take n :: pieces ns (v.drop n)

/-- The secrets of one session, after the last product. -/
structure Secrets (C : Ctx) where
  /-- the leaf commitments, `c`, `c_mult` and `d` -/
  commitment : Bits := []
  (u V : Vector C.K C.P.ell := default)
  (ubar vbar : Vector C.K 10 := default)
  /-- one coefficient of every constraint -/
  z : Fin 7 → List C.K := default
  nodes : (trio C).Nodes := default

namespace Secrets
variable {C : Ctx} (S : Secrets C)

def voleHashes (ch1 : C.Ch1) : Bits := bitsK (C.voleHash ch1 S.u S.ubar).toList ++ bitsK (C.voleHash ch1 S.V S.vbar).toList

def a (ch2 : C.Ch2) : Vector C.K 7 := Vector.ofFn fun j =>
  C.zkHash ch2 (S.z j) ((if j.val = 0 then 0 else S.ubar.getD (j - 1) 0) + if j.val = 6 then 0 else S.vbar.getD j 0)

end Secrets

/-- What the listing depends on. -/
structure Presigner (C : Ctx) where
  H : Query → C.Ans
  pk : PK C.P
  batch : Batch
  /-- the gadget for each layer of S-boxes, which may depend on the `iv_pre` of the sessions, as the width of a layer does -/
  plan : (Nat → Bits) → List Stretch
  maskedH5 : Bool
  sched : Scheduler

namespace Presigner
section
variable {C : Ctx} (P : Presigner C)

/-- The inputs and the coins, as wires. -/
def wires (s : State) : Presigning C := ⟨P.H, P.pk, P.batch, fun i j => inputElement _ i j s, fun j => coinElement _ j s⟩

def ivCoins : List Nat := tab P.batch.size fun j => P.batch.coinAt C j + 1

/-- `ω`, and for each session `r`, with O2 also `p`, and without O1 also the slopes. -/
def otherCoins : List Nat := (range (P.batch.coinAt C P.batch.size)).filter fun n =>
  let c := (n - 1) % (9 + P.batch.width C)
  c = 0 ∨ (2 ≤ c ∧ c < 9 ∧ P.batch.early) ∨ (9 ≤ c ∧ !P.batch.normal)

/-! ## In the clear -/

def hash (tag : Tag) (x : Bits) (n : Nat) : BitVec n := withHash P.H (C.hash tag x n)
def label : C.Mu := withHash P.H (C.label P.pk)
def iv (ivpre : Bits) : BitVec 128 := P.hash .H4 (ivpre ++ toBits P.label) 128

/-- The bits of the leaf commitments of each vector, and those of `c` and `c_mult`. -/
def comSizes (C : Ctx) : List Nat := tab C.P.tau fun i => C.P.N i * C.P.ncom
def cSize (C : Ctx) : Nat := (C.P.tau - 1) * C.P.ell + 10 * C.P.nmult

def ch1 (ivpre commitment : Bits) : C.Ch1 :=
  let com : C.Mu := P.hash .H1 (bitsL ((pieces (comSizes C) commitment).map fun l => P.hash .H1 l (2 * C.P.lam))) _
  P.hash .H21 (toBits P.label ++ toBits com ++ (commitment.drop (comSizes C).sum).take (cSize C) ++ ivpre) _

def ch2 (ivpre commitment hashes : Bits) : C.Ch2 :=
  P.hash .H22 (toBits (P.ch1 ivpre commitment) ++ hashes ++ (commitment.drop (comSizes C).sum).drop (cSize C)) _

/-! ## Step P4 -/

/-- `⟨δ_i, (v, 0)⟩` for each session and signer, in the first round. -/
def timesKeys (v : Nat → Sec (Vector C.K 7)) : Build (Nat → Party → Sec C.K) :=
  range P.batch.size |> Build.each default fun j => P.batch.signers |> Build.each default fun i => do
    let z ← List.finRange 7 |> Build.each default fun c : Fin 7 => mulField 0 (fun s => (P.wires s).δ j i c) fun s => (v j s)[c]
    pure fun s => GF.sumOver fun c => z c s

def receivers : List Party := if P.batch.normal then P.batch.signers.tail else P.batch.signers

/-- `Presigning.maskedShares`, as a linear function of `a`, the `⟨δ_i, (a, 0)⟩`, the nodes, the inputs and the coins. -/
def maskedShares (R : Presigning C) (j : Nat) (a : Vector C.K 7) (δa : Party → C.K) (nodes : (trio C).Nodes) : List C.K :=
  let b := P.batch
  let secret := a.toList ++ (b.signers.flatMap fun i => [R.β j i + δa i, R.δ j i 7, R.δ j i 8]) ++
    ((b.code C).encode nodes).toList.take (b.treeWidth C)
  let slope c := if b.normal then (secret.getD c 0 + R.pad j b.first[0] c) * ((trio C).point b.first[0]).inverse
    else R.coin (b.coinAt C j + (9 + c))
  P.receivers.flatMap fun i => tab (b.width C) fun c => secret.getD c 0 + slope c * (trio C).point i + R.pad j i c

def deal (S : Nat → Sec (Secrets C)) (a : Nat → Sec (Vector C.K 7)) (δa : Nat → Party → Sec C.K) : Listing :=
  .revealEach P.batch.size (P.receivers.length * P.batch.width C * C.P.lam)
    (fun j s => bitsK (P.maskedShares (P.wires s) j (a j s) (δa j · s) (S j s).nodes)) fun _ => .done

def tickets (S : Nat → Sec (Secrets C)) (a : Nat → Sec (Vector C.K 7)) (δp : Nat → Party → Sec C.K) : Listing :=
  if P.batch.early then
    .revealEach P.batch.size (7 * C.P.lam) (fun j s => bitsK ((trio C).plus (a j s) ((P.wires s).p j)).toList) fun v =>
    P.deal S a fun j i s => δp j i s + GF.sumOver fun c : Fin 7 => (P.wires s).δ j i c * ⟨ofBits _ ((v j).drop (C.P.lam * c))⟩
  else .compute P.sched 1 (P.timesKeys a) (P.deal S a)

/-- All that follows a passed key check. -/
def respond (ivpre : Nat → Bits) (S : Nat → Sec (Secrets C)) (δp : Nat → Party → Sec C.K) : Listing :=
  .revealEach P.batch.size ((comSizes C).sum + cSize C + C.P.ell) (fun j s => (S j s).commitment) fun com =>
  .revealEach P.batch.size (8 * C.P.lam) (fun j s => (S j s).voleHashes (P.ch1 (ivpre j) (com j))) fun hashes =>
  P.tickets S (fun j s => (S j s).a (P.ch2 (ivpre j) (com j) (hashes j))) δp

/-! ## The products -/

/-- `ω (θ + ξ (ξ² + k))`, in two rounds. -/
def keyCheck (t : Nat) : Build (Sec C.K) := do
  let x s := (P.wires s).triple
  let tag ← mulField t (fun s => (x s)[1]) fun s => (x s)[1] * (x s)[1] + (x s)[0]
  mulField (t + 1) (fun s => (P.wires s).coin 0) fun s => (x s)[2] + tag s

/-- `H₅` of each gate label plus `offset`, side by side. -/
def gateHashes (t : Nat) (iv : BitVec 128) (Y : Sec C.Cols) (offset : Sec C.Key) : Build (Sec (List (BitVec 10))) := do
  let h ← range C.P.nmult |> Build.each default fun e => h5Circuit C P.maskedH5 t iv e fun s => (C.labels (Y s)).getD e 0 ^^^ offset s
  pure fun s => tab C.P.nmult (h · s)

/-- One round for the ticket, those of the trees and of `H₅`, three for the constraints and two for the key check. -/
def rounds (ivpre : Nat → Bits) : Nat := 1 + ((P.plan ivpre).map Stretch.rounds).sum + h5Rounds P.maskedH5 + 3 + 2

end

variable {set : ParamSet} {T : Tables set.params} {sk : Bool} (P : Presigner (faest set T sk))

/-- From the leaves of session `j` to its secrets. -/
def session (t : Nat) (iv : BitVec 128) (F : Forest (faest set T sk)) (j : Nat) : Build (Sec (Secrets (faest set T sk))) := do
  let C := faest set T sk
  let pre s := C.signerPre (F.streams j s) (F.uhi j s)
  let h₀ ← P.gateHashes t iv (fun s => (pre s).Y) fun _ => 0
  let h₁ ← P.gateHashes t iv (fun s => (pre s).Y) fun s => (pre s).u.setWidth _
  let z ← constraintCircuit set T sk (t + h5Rounds P.maskedH5) P.pk F.witness fun s => C.liftRows (pre s).Y
  pure fun s => {
    commitment := bitsL (F.coms j s).flatten ++ bitsL (pre s).c.toList ++ bitsL (C.cmultOf (pre s).ubar (h₀ s) (h₁ s)).toList ++
      toBits (F.witness s ^^^ (pre s).u)
    u := C.bitsToField (pre s).u, V := C.liftRows (pre s).Y
    ubar := (pre s).ubar, vbar := C.maskShares (pre s).Y (C.gateRow (h₀ s))
    z := fun c => z c s, nodes := Vector.ofFn fun α => ⟨F.node j (α + 1) s⟩ }

/-- The key check, the secrets of each session, and the `⟨δ_i, (p, 0)⟩`. -/
def circuit (ivpre : Nat → Bits) :
    Build (Sec (faest set T sk).K × (Nat → Sec (Secrets (faest set T sk))) × (Nat → Party → Sec (faest set T sk).K)) := do
  let δp ← (if P.batch.early then P.timesKeys fun j s => (P.wires s).p j else pure default)
  let iv j := P.iv (ivpre j)
  let F ← forestCircuit set T sk (P.plan ivpre) 1 P.batch.size iv (fun j => withHash P.H ((faest set T sk).uhash (iv j))) P.pk.x
    (fun s => (P.wires s).triple[0].val) fun j s => (P.wires s).root j
  let t := 1 + ((P.plan ivpre).map Stretch.rounds).sum
  let S ← range P.batch.size |> Build.each (fun _ _ => {}) fun j => P.session t (iv j) F j
  let check ← P.keyCheck (t + h5Rounds P.maskedH5 + 3)
  pure (check, S, δp)

def listing : Listing :=
  .drawElements (faest set T sk).P.lam P.ivCoins <|
  .revealEach P.batch.size 128 (fun j s => toBits ((P.wires s).ivpre j)) fun ivpre =>
  .drawElements (faest set T sk).P.lam P.otherCoins <|
  .compute P.sched 0 (P.circuit ivpre) fun (check, S, δp) =>
  .reveal (fun s => toBits (check s).val) fun v => if true ∈ v then .done else P.respond ivpre S δp

end Presigner
end Faest.Rep3
