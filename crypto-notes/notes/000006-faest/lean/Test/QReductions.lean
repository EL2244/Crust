import Test.QTape
import Faest.Spec.QGuess
import Faest.QProof.CoherentDefs
/-! usage: qreductions [EM-128f | 128f] [tree | mu | prp | key | other]

The quantum reductions, run at full parameters with SHAKE and a tape for the coins. The forgers know the key or replay a
signature. They ask the oracle classically or, in the runs marked so, only through the register. -/
open Faest Test
open Prog hiding pure bind

/-- A tape whose dice are as wide as an answer of the oracle. -/
def wide (seed i : Nat) : Nat := natOfBytes (shake 168 (bytesOfNat (seed * 2 ^ 64 + i) 16) 600)

def run (s : ParamSet) (part : String) : IO Unit := do
  let C := ctx s
  let H := shakeOf C
  let tape := wide 7
  let (k, pk0) ← exec H tape C.keyGen
  let m1 : Bits := unpackBits ⟨#[1]⟩
  let m2 : Bits := unpackBits ⟨#[2]⟩
  let ro {α} (p : Prog C.O α) : Prog C.WSig α := p.lift fun q => ask (S := C.WSig) (.ro q)
  let own (pk : PK C.P) (m : Bits) : Prog C.WSig Bits :=
    (ro (C.sign k pk m 5)).bind fun o => .pure ((o.map Signature.toBits).getD [])
  let sg (m : Bits) : Prog C.WSig Bits := (ask (S := C.WSig) (.sign m)).bind fun o => .pure (o.getD [])
  let say (name : String) (want got : Bool) := check s!"{repr s} {name}: {got}" (want == got)
  let q (A : C.WForger) : C.QForger := ⟨1, fun pk => .ofProg (A pk)⟩
  let ways := [("", q), (", through the register", C.coherentForger)]
  -- The oracle's answers at both labels of each gate give `c_mult` for the masks that the key and the signature determine.
  let gates (pk : PK C.P) (σb : Bits) : Prog C.O Bool := do
    let σ := Signature.read C.P σb
    let δ : C.Chal := σ.ch3.setWidth _
    let (mu, ch1, ch2) ← C.chals pk m1 σ
    let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
    let rc ← C.reconstruct iv (← C.uhash iv) δ σ.coms σ.nodes.toList σ.c σ.cmult
    let t : Ctx.Transcript C :=
      { ivpre := σ.ivpre, iv := iv, com := rc.com, c := σ.c, cmult := σ.cmult, ut := σ.ut
        vt := σ.ut, d := σ.d, a0 := 0, a := σ.a, coms := σ.coms, nodes := [], labels := rc.labels }
    let ubar := C.unmask pk (C.ext pk.x k) rc (C.delta δ) ch1 ch2 t
    let u : C.Key := σ.d.setWidth _ ^^^ k
    let h0 ← mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) rc.labels.zipIdx
    let h1 ← mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 (le.1 ^^^ u)) (rc.labels.zipIdx.take 8)
    pure ((C.cmultOf ubar h0 h1).map (·.setWidth 8) == σ.cmult.map (·.setWidth 8))
  -- It forges only if the issued signature verifies and its first eight gates are right.
  let checks : C.WForger := fun pk => (sg m1).bind fun σ => (ro (C.verifyBits pk m1 σ)).bind fun ok =>
    (ro (gates pk σ)).bind fun ok' => if ok && ok' then (own pk m2).bind fun σ => .pure (m2, σ) else .pure ([], [])
  let replay : C.WForger := fun _ => (sg m1).bind fun σ => .pure (m1, σ)
  let h3 : C.WForger := fun pk => (ask (S := C.WSig) (.ro ⟨.H3, C.zH3 pk.x k 0 0⟩)).bind fun _ => .pure ([], [])
  let tree := C.qTreeAdv (C.famRand (q checks)) C.finEuf
  match part with
  | "tree" =>
    for (way, q) in ways do
      say s!"the checking forger wins the real game{way}" true
        (← qexec H tape ((QProg.ofProg C.keyGen).bind fun (k, pk) => C.qEufWith (bits _) (q checks) k pk))
      for (n, o) in [("real", C.treeReal), ("ideal", C.treeIdeal)] do
        say s!"A2*, {n} tree, checking forger{way}" true
          (← qexec H tape ((C.qTreeAdv (C.famRand (q checks)) C.finEuf).lift o))
        say s!"A2*, {n} tree, replay{way}" false (← qexec H tape ((C.qTreeAdv (C.famRand (q replay)) C.finSuf).lift o))
        say s!"A2*, {n} tree, key in H3{way}" true (← qexec H tape ((C.qTreeAdv (C.famFind (q h3)) C.finBit).lift o))
  | "mu" =>
    for h in [0, C.nh - 1] do
      for real in [true, false] do
        say s!"A2, level {h}, real {real}" true (← qexec H tape ((C.qMuAdv tree h).lift (C.muOracle real)))
  | "prp" =>
    -- Independent blocks stand for the random permutation, whose sampler lists all blocks.
    let blocks : (x : Ctx.QPrpQ) → Prog C.O (C.QPrpSig.R x)
      | .ro x => ask (S := C.O) x
      | .prp _ => bits 128
    for (h, J) in [(1, 0), (C.nh - 1, C.P.tau - 1)] do
      for (n, o) in [("AES", C.qPrpRealOracle 9), ("independent blocks", blocks)] do
        say s!"PRP, level {h}, key {J}, {n}" true (← qexec H tape ((C.qPrpAdv (C.qMuAdv tree h) J).lift o))
  | "key" =>
    -- The first die is `s`: 0 selects every valid key, λ almost surely none.
    let first (s i : Nat) := if i = 0 then s else wide 8 i
    for (way, q) in ways do
      let B := C.qPrgAdv (C.famRand (q checks)) C.finEuf
      say s!"A1, key selected{way}" true (← qexec H (first 0) (B pk0))
      say s!"A1, key not selected{way}" false (← qexec H (first C.P.lam) (B pk0))
      say s!"A1, other public key{way}" false (← qexec H (first 0) (B ⟨pk0.x, pk0.y ^^^ 1⟩))
      say s!"A1, key in H3{way}" true (← qexec H (first 0) (C.qPrgAdv (C.famFind (q h3)) C.finBit pk0))
    say "A1, key in the query picked" true (← qexec H (first 0) (C.qPrgAdv (C.famPick (q h3) 1) C.finBit pk0))
  | "other" =>
    let (_, _, l) ← qexec H tape (C.qInjAdv (C.famRand (q replay)) C.finEuf)
    say "A3, replay gives no list" true l.isEmpty
    let (t, n, k') ← qexec H tape ((C.qSprAdv (C.famRand (q replay))).lift C.sprAnswer)
    say "A4, replay gives no node" true (t.nodes.isEmpty && n == (0, 0) && k' == 0)
    let some σ ← exec H tape (C.sign k pk0 m1 0) | throw (IO.userError "no signature")
    let mu ← exec H tape (C.hash .H20 (C.z0 pk0 m1) (2 * C.P.lam))
    let root ← exec H tape (C.hash .H3 (C.zH3 pk0.x k mu 0) (C.P.lam + 128))
    let iv ← exec H tape (C.hash .H4 (C.zH4 σ.ivpre mu) 128)
    say "firstCorr is the first correction of the signature" true (C.firstCorr (root.setWidth _) iv == σ.c.getD 0 0)
    for iv in [0, iv, BitVec.allOnes 128] do
      let cs := (List.range 24).map fun r => C.firstCorr (BitVec.ofNat _ r) iv
      say "firstCorr differs on 24 neighbouring roots" true (cs.eraseDups.length == 24)
    let (ivpre, mu', c) ← qexec H tape (C.qGuessAdv (C.famRand (q replay)) 1)
    let iv' ← exec H tape (C.hash .H4 (C.zH4 ivpre mu') 128)
    -- Dice: three for the key, the position, ρ, then the answer in the place of H₃.
    say "A5, the signer's iv_pre, μ and c₁ are named" true
      (mu' == mu && c == C.firstCorr (BitVec.ofNat _ (tape 5)) iv')
  | _ => throw (IO.userError "unknown part")

def main (args : List String) : IO Unit :=
  match args with
  | ["EM-128f", part] => run .em128f part
  | ["128f", part] => run .f128f part
  | _ => throw (IO.userError "usage: qreductions SET PART")
