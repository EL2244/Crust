import Faest.Spec.QStatement
/-!
# Strong unforgeability against quantum forgers

The theorems are proved in `Faest/QMainSuf.lean` and `Faest/QProof`. The scope and the reading of the
bounds are those of `QStatement.lean`. Verification accepts only strings of the exact length and checks
the zero padding of the opening; a verifier that does not is not covered.

One more assumption is needed, A4 (second preimages of the PRG on the revealed part of the tree, as in
`SUF.lean`). It is efficiently falsifiable and does not follow from PRP security, so the modes `mu` and
`prp` still need it. It is stronger than the paper's A4' (the adversary chooses `δ`, and leaves count
with a `2λ`-bit prefix). For FAEST-EM the paper derives it from A3 with a loss of about `L/τ`. Its intended value
is statistical, about `2 λ L D qs / 2^λ` (at most `2^-37, 2^-99, 2^-163` at `2^64` signatures), proved for an
ideal cipher (`QIdealSPR`) and heuristic for AES. The reduction runs on a uniform public key, so the advantage is
multiplied by at most `22 (λ + 1)` at `η = 2^-10`; the paper avoids this factor. The mode `prp` says
nothing for `λ = 128` at `2^64` signatures.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- The signing oracle, keeping the messages with the signatures returned. -/
def qSufOracles (rho : Prog C.O C.Key) (k : C.Key) (pk : PK C.P) :
    (q : WQ) → List (Bits × Option Bits) → Prog C.O (C.WSig.R q × List (Bits × Option Bits))
  | .ro q, s => (ask (S := C.O) q).bind fun a => .pure (a, s)
  | .sign msg, s => rho.bind fun ρ => (C.sign k pk msg ρ).bind fun σ =>
      .pure (σ.map Signature.toBits, (msg, σ.map Signature.toBits) :: s)

def qSufWith (rho : Prog C.O C.Key) (A : C.QForger) (k : C.Key) (pk : PK C.P) :
    QProg C.O C.P.M A.d Bool :=
  ((A.run pk).simulate (C.qSufOracles rho k pk) (fun _ _ => none) []).bind fun ((msg, σ), signed) =>
    .ofProg do
      let ok ← C.verifyBits pk msg σ
      pure (ok && !signed.contains (msg, some σ))

/-- Randomised signing. -/
def advQSUF (A : C.QForger) : Rat :=
  probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) => C.qSufWith (bits _) A k pk)

/-- Deterministic signing with a public constant `ρ`. -/
def advQSUFDet (ρ : C.Key) (A : C.QForger) : Rat :=
  probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) => C.qSufWith (.pure ρ) A k pk)

/-- A variant that is not in the specification: deterministic signing with a secret `ρ`. -/
def advQSUFSecret (A : C.QForger) : Rat :=
  probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) => (QProg.ofProg (bits _)).bind fun ρ =>
    C.qSufWith (.pure ρ) A k pk)

/-- A4, as `advSPR`. -/
def advQSPR {d : Nat} (B : QProg C.SprSig C.P.M d (SprCall C × (Nat × Nat) × C.Key)) : Rat :=
  probQROM ((B.simulate C.sprOracles (fun _ _ => none) []).bind fun ((t, n, k'), calls) => .ofProg do
    let iv ← C.hash .H4 (C.zH4 t.ivpre t.mu) 128
    pure (calls.contains t && C.tweaked.contains n &&
      C.secondPreimage iv t.δ (C.openedKeys iv t.δ t.nodes) n k'))

/-! ## The reductions -/

/-- An accepted signature such that the pair of `μ` and the signature was not issued. -/
def finSuf (pk : PK C.P) (r : Bits × Bits) (v : C.View) : Prog C.O Bool := do
  let ok ← C.verifyBits pk r.1 r.2
  let mu ← C.hash .H20 (C.z0 pk r.1) (2 * C.P.lam)
  pure (ok && v.all fun x => !(x.1 == mu && x.2.2.2 == some r.2))

/-- `qSimBody` with given `iv_pre` and keys of the revealed nodes, and without answers at the hidden
labels (no key is tested). -/
def qSprBody (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (ivpre : BitVec 128)
    (nodes : List C.Key) : Prog C.O (Transcript C × C.Gate) := do
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms nodes c cmult
  pure ({ ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut
          vt := C.dTilde ch1 rc (C.delta δ) ut, d := d
          a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
          coms := coms, nodes := nodes, labels := rc.labels }, fun _ _ => 0)

/-- Compare the tree opened by `σ` with that of each issued signature that differs from it only in
the node keys (as `sprAdv`). -/
def sprPick (mu : C.Mu) (iv : BitVec 128) (σ : Signature C.P) (v : C.View) :
    Option (SprCall C × (Nat × Nat) × C.Key) :=
  let δ : C.Chal := σ.ch3.setWidth _
  let forged := C.openedKeys iv δ σ.nodes.toList
  v.findSome? fun x => x.2.2.2.bind fun s =>
    let σ' := Signature.read C.P s
    if x.1 = mu ∧ { σ' with nodes := σ.nodes } = σ then
      let nodes := σ'.nodes.toList.take (C.revealed δ).length
      let keys := C.openedKeys iv δ nodes
      (C.tweaked.find? fun n => C.secondPreimage iv δ keys n (forged.getD n.1 0)).map fun n =>
        ((⟨mu, δ, σ.ivpre, nodes⟩ : SprCall C), n, forged.getD n.1 0)
    else none

/-- The adversary for A4, on a uniform public key. It does not check that the forgery is accepted. -/
def qSprAdv {d : Nat} (F : C.QFam d (Bits × Bits)) :
    QProg C.SprSig C.P.M d (SprCall C × (Nat × Nat) × C.Key) :=
  (QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y =>
    C.qSimRun C.sprRO (C.override fun _ => false) ⟨x, y⟩
      (fun mu δ ch1 ch2 => (ask (S := C.SprSig) (.new mu δ)).bind fun o =>
        .pure (C.qSprBody ⟨x, y⟩ mu δ ch1 ch2 o.1 o.2))
      (F (fun _ => false) ⟨x, y⟩) fun r v => do
        let σ := Signature.read C.P r.2
        let mu ← C.hash .H20 (C.z0 ⟨x, y⟩ r.1) (2 * C.P.lam)
        let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
        pure ((C.sprPick mu iv σ v).getD (⟨mu, 0, 0, []⟩, (0, 0), 0))

/-! ## The bound -/

variable (rt : Rat → Rat) (q : Tag → Nat) (qs : Nat)

/-- Soundness when the forgery may extend a simulated transcript. -/
def qEpsFSSuf : Rat :=
  let l := C.P.lam
  let n1 := q .H1 + (C.P.tau + 1) * (qs + 2)
  let n21 := q .H21 + 2
  let n22 := q .H22 + 2
  let n23 := q .H23 + 1
  let n : Rat := (n1 + n21 + n22 + n23 + 2 * qs : Nat)
  let δ1 : Rat := (1 + ((C.P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) * 2 ^ (3 * C.P.nD) / 2 ^ (4 * l)
    + 2 * n / 2 ^ (8 * l + 64)
  let δ2 : Rat := (1 + 1 / 2 ^ 38) / 2 ^ l + 2 * n / 2 ^ (3 * l + 64)
  (qs * qs : Nat) / 2 ^ C.P.ell + (qs * qs : Nat) / 2 ^ (8 * l + 64) +
  (rt (qs * (δ1 + δ2)) + n1 * rt (5 * (3 * n / 2 ^ (2 * l))) + n21 * rt (5 * δ1) + n22 * rt (5 * δ2)
    + n23 * rt (5 * (7 / 2 ^ l)) + rt (n / 2 ^ C.P.M)) ^ 2

noncomputable def qOmegaSuf {d : Nat} (mode : TreeMode) (η g : Rat) (F : C.QFam d (Bits × Bits)) : Rat :=
  C.qOmega rt q qs mode η g F C.finSuf (C.qEpsFSSuf rt q qs + C.advQSPR (C.qSprAdv F) +
    if C.P.em then C.advQInj (C.qInjAdv F C.finSuf) else C.qEpsAmb rt q qs)

end Ctx

/-- Randomised signing, with at most `qrep` signatures for each message. The textbook game has
`qrep = qs`; see the rows `rand` of `QSufConcrete`. -/
def QSufCma : Prop := QForAll fun C A q qs mode η g rt => ∀ qrep : Nat, C.QRepeats A qrep →
  let ζ := 2 * q .H3 * rt (qrep / 2 ^ C.P.lam)
  let ω := C.qOmegaSuf rt q qs mode η g (C.famRand A)
  C.advQSUF A ≤ C.qEpsColl rt q qs + (ω + ζ) ^ 2 ∧
  C.advQSUF A ≤ C.qEpsColl rt q qs +
    (ω + ζ * C.qOmega rt q qs mode η g (C.famPick A (q .H3)) C.finBit 0) ^ 2

/-- Deterministic signing with a public constant `ρ` (the specification takes zero); see the rows `det`
of `QSufConcrete`. -/
def QSufCmaDet : Prop := QForAll fun C A q qs mode η g rt => ∀ ρ,
  C.advQSUFDet ρ A ≤ C.qEpsColl rt q qs + (C.qOmegaSuf rt q qs mode η g (C.famPunct A)
    + rt (q .H3) * C.qOmega rt q qs mode η g (C.famFind A) C.finBit 0) ^ 2

/-- The variant with a secret `ρ`, which is not in the specification. -/
def QSufCmaSecret : Prop := QForAll fun C A q qs mode η g rt =>
  C.advQSUFSecret A ≤ C.qEpsColl rt q qs + (C.qOmegaSuf rt q qs mode η g (C.famFixed A)
    + 2 * q .H3 * rt (1 / 2 ^ C.P.lam)) ^ 2

/-- Oracle calls of the reductions; `famPick` and `famFind` are covered by `QResources`. -/
def QSufResources : Prop := QForAll fun C A q qs _ _ _ _ =>
  let h (t : Tag) := q t + (2 * C.P.nmult + C.P.tau + 2) * (qs + 3)
  ∀ F ∈ [C.famRand A, C.famFixed A, C.famPunct A], FamResources C F C.finSuf q qs ∧
    QCounts (fun t (x : Query) => x.tag = t) h q (C.qInjAdv F C.finSuf) ∧
    QCounts Ctx.sprTag h q (C.qSprAdv F) ∧ (C.qSprAdv F).AtMost C.isSprNew (fun _ => false) qs

/-- The strong games contain the plain ones, and extend the classical ones. -/
def QSufExtends : Prop := ∀ C : Ctx,
  (∀ A, C.advQEUF A ≤ C.advQSUF A ∧ (∀ ρ, C.advQEUFDet ρ A ≤ C.advQSUFDet ρ A) ∧
    C.advQEUFSecret A ≤ C.advQSUFSecret A) ∧
  (∀ B, C.advQSPR (d := 1) (.ofProg B) = C.advSPR B) ∧
  ∀ A : C.WForger, let B : C.QForger := ⟨1, fun pk => .ofProg (A pk)⟩
    C.advQSUF B = C.advSUFWire false A ∧ C.advQSUFDet 0 B = C.advSUFWire true A

/-- The games count and answer superposition queries: a classical forger has a copy that asks the oracle only in
superposition, within the same bounds and with the same advantages. -/
def QCoherent : Prop := ∀ (C : Ctx) (A : C.WForger), ∃ B : C.QForger,
  (∀ pk t, (B.run pk).AtMost (Ctx.WQ.isRO t) (fun _ => false) 0) ∧
  (∀ q qs, C.WBounded A q qs → C.QBounded B q qs) ∧
  C.advQEUF B = C.advEUFWire false A ∧ C.advQEUFDet 0 B = C.advEUFWire true A ∧
  C.advQSUF B = C.advSUFWire false A ∧ C.advQSUFDet 0 B = C.advSUFWire true A

/-- Every quantum program with `n` queries to the oracle is a forger within the bounds, whatever its superpositions, and
it wins exactly if its output verifies. -/
def QEmbeds : Prop := ∀ (C : Ctx) (d n : Nat) (p : PK C.P → QProg C.O C.P.M d (Bits × Bits)),
  let B : C.QForger := ⟨d, fun pk => (p pk).lift fun x => Prog.ask (S := C.WSig) (.ro x)⟩
  let valid := probQROM ((QProg.ofProg C.keyGen).bind fun (_, pk) => (p pk).bind fun r => .ofProg (C.verifyBits pk r.1 r.2))
  ((∀ pk, (p pk).AtMost (fun _ => true) (fun _ => true) n) → C.QBounded B (fun _ => n) 0) ∧
  C.advQEUF B = valid ∧ C.advQSUF B = valid

/-- The rows of `QConcrete` also hold for strong unforgeability, with the statistical value for A4. -/
def QSufConcrete : Prop :=
  QRowsHold Ctx.finSuf
    (fun C _ F qs => C.advQSPR (C.qSprAdv F) ≤ (1 + 2 * C.P.lam * C.P.L * C.D * qs : Nat) / 2 ^ C.P.lam)
    Ctx.advQSUF Ctx.advQSUFDet Ctx.advQSUFSecret

end Faest
