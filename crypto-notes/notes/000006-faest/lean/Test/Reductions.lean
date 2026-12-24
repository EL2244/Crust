import Test.Potluck.Common
import Faest.Spec.CappedSUF
import Faest.Spec.Wire
/-! The reductions of `Faest/Spec`, run at full parameters with a tape for the coins. usage: reductions SET PART -/
open Faest Test
open Prog hiding pure bind

/-- Run a program without oracles. -/
def execCoins {α : Type} (tape : Nat → Nat) (p : Prog Sig.empty α) : IO α := exec (m := 0) (fun _ => 0) tape p.noOracle

def Faest.Ctx.sprGame (C : Ctx) (B : Prog C.SprSig (Ctx.SprCall C × (Nat × Nat) × C.Key)) : Prog C.O Bool := do
  let ((t, n, k'), calls) ← B.simulate C.sprOracles []
  let iv ← C.hash .H4 (C.zH4 t.ivpre t.mu) 128
  pure (calls.contains t && C.tweaked.contains n && C.secondPreimage iv t.δ (C.openedKeys iv t.δ t.nodes) n k')
example (C : Ctx) (B) : C.advSPR B = probROM (C.sprGame B) := rfl

namespace Forgers
variable (C : Ctx)

def m1 : Bits := unpackBits ⟨#[1]⟩
def m2 : Bits := unpackBits ⟨#[2]⟩
def junk : Signature C.P := Signature.read _ []
def locally {α} (p : Prog C.O α) : Prog C.AdvSig α := p.lift fun q => ask (S := C.AdvSig) (.ro q)
def signed : Prog C.AdvSig (Signature C.P) := (·.getD (junk C)) <$> ask (S := C.AdvSig) (.sign m1 0)
def own (p : Prog C.O (Option (Signature C.P))) : Prog C.AdvSig (Bits × Signature C.P) :=
  (m2, ·.getD (junk C)) <$> locally C p

def replay : C.Forger := fun _ => (m1, ·) <$> signed C

/-- Sign another message, if the oracle's signature verifies. -/
def checks (k : C.Key) : C.Forger := fun pk => do
  if ← locally C (C.verify pk m1 (← signed C)) then own C (C.sign k pk m2 0) else pure (m2, junk C)

/-- Ask `H₃` at the key, and give up. -/
def asksH3 (k : C.Key) : C.Forger := fun pk => do
  let _ ← signed C
  let _ ← locally C (C.hash .H3 (C.zH3 pk.x k 0 0) 0)
  pure (m2, junk C)

/-- Sign another message with a root and a salt that do not come from `H₃`. -/
def avoidsH3 (k : C.Key) : C.Forger := fun pk => do
  let _ ← signed C
  own C ((C.sign k pk m2 0).lift fun (q : Query) => if q.tag = .H3 then .pure (BitVec.allOnes _) else ask (S := C.O) q)

/-- Ask `H₅` at a hidden label of the oracle's signature, and give up. -/
def asksLabel (k : C.Key) : C.Forger := fun pk => do
  let σ ← signed C
  let (_, iv, lv) ← locally C (C.reopen pk m1 σ)
  let labels := C.labels (C.verifierCols (σ.ch3.setWidth _) σ.c (C.streams iv lv))
  let _ ← locally C (C.h5 iv 5 (labels.getD 5 0 ^^^ σ.d.setWidth _ ^^^ k))
  pure (m2, junk C)

/-- Take the start of `d` for the key. -/
def readsD : C.Forger := fun pk => do own C (C.sign ((← signed C).d.setWidth _) pk m2 0)

/-- Change the lowest bit of a revealed key. -/
def flips : C.Forger := fun _ => do
  let σ ← signed C
  pure (m1, { σ with nodes := σ.nodes.setIfInBounds 0 (σ.nodes.getD 0 0 ^^^ 1) })

end Forgers
open Forgers

def main (args : List String) : IO Unit := do
  let [set, part] := args | throw (.userError "usage")
  let some s := [("128f", ParamSet.f128f), ("EM-128f", .em128f)].lookup set | throw (.userError set)
  let C := ctx s
  let tape := seeded 7
  let run {α} (p : Prog C.O α) := exec (shakeOf C) tape p
  let say (name : String) (want got : Bool) := check s!"{set} {name}: {got}" (want == got)
  -- The games and the distinguishers draw this key first.
  let (k, pk) ← run C.keyGen
  match part with
  | "inverter" | "strong-inverter" =>
    let I := if part == "inverter" then C.inverterCapped else C.sufInverterCapped
    for (name, A) in [("asks H3 at the key", asksH3 C k), ("forges without H3", avoidsH3 C k),
        ("asks H5 at a hidden label", asksLabel C k)] do
      say s!"{part} finds the key of a forger that {name}" true ((← execCoins tape (I A pk)) == k)
    -- A search in increasing order would find this key at once.
    say s!"{part} finds the key 4 from a replay" false ((← execCoins tape (I (replay C) ⟨0, C.owf 0 4⟩)) != .allOnes _)
  | "simulators" =>
    let ((_, _, ok), st) ← run (C.simGame (replay C) pk)
    say "the signature simulated without the key verifies" true (ok && !st.bad)
    let verifies : Prog C.AdvSig Bool := do locally C (C.verify pk m1 (← signed C))
    say "so does that of the simulator for strong unforgeability" true
      (← run ((verifies.simulate (C.sufOracles pk) {}).lift C.sprAnswer)).1
    say "the adversary for A3 names the opened leaves of a forgery" true
      ((← run (C.injAdv (avoidsH3 C k))).2.2.length == C.P.L - C.P.tau)
    if !C.P.em then
      for (name, D) in [("first", C.owPrp1), ("second", C.owPrp2)] do
        say s!"the {name} distinguisher for A0 accepts AES under the forger's key" true
          (← execCoins tape ((D 1 (C.inverterCapped (asksH3 C k))).lift (S := PrpSig) fun x => .pure (C.E k x)))
  | "trees" =>
    for (name, world) in [("real", C.treeReal), ("ideal", C.treeIdeal)] do
      say s!"{name} tree, signature verifies" true (← run ((C.treeAdv (checks C k)).lift world))
      say s!"{name} tree, replay" false (← run ((C.treeAdv (replay C)).lift world))
      say s!"{name} tree, strong form, replay" false (← run ((C.sufTreeAdv (replay C)).lift world))
  | "hybrids" =>
    for l in [0, C.D - 1, C.D, C.nh - 1].eraseDups do
      let B := C.muAdv (C.treeAdv (checks C k)) l
      say s!"level {l}, uniform blocks, signature verifies" true (← run (B.lift (C.muOracle false)))
      say s!"level {l}, one key from the PRP oracle, signature verifies" true
        (← execCoins tape ((C.prpAdv B (min l 1)).lift (S := PrpSig) fun x => .pure (C.E 9 x)))
  | "broken" =>
    let Z : Ctx := { C with T := ⟨fun _ => 0, 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0, .replicate _ 0⟩ }
    for (D, want, name) in [(C, false, "FAEST"), (Z, true, "zero tables")] do
      say s!"{name}: a wrong key forges" want (← exec (shakeOf D) tape (D.eufGame fun pk => own D (D.sign 4 pk m2 0)))
    let K : Ctx := { C with E := fun _ x => x }
    for (D, want, name) in [(C, false, "FAEST"), (K, true, "cipher without a key")] do
      say s!"{name}: the key is read from a signature" want (← exec (shakeOf D) tape (D.eufGame (readsD D)))
    say "the distinguisher for A2* accepts that cipher" true (← run ((K.treeAdv (readsD K)).lift K.treeReal))
    say "it accepts uniform strings" false (← run ((K.treeAdv (readsD K)).lift K.treeIdeal))
    let F : Ctx := { C with E := fun k => C.E (k ||| 1) }
    for (D, want, name) in [(C, false, "FAEST"), (F, true, "cipher that ignores a key bit")] do
      say s!"{name}: a signature is altered" want (← exec (shakeOf D) tape (D.sufGame (flips D)))
      say s!"{name}: the adversary for A4 wins" want (← exec (shakeOf D) tape (D.sprGame (D.sprAdv (flips D))))
  | _ => throw (.userError part)
