import Test.Potluck.Common
import Faest.Spec.Wire
import Faest.Spec.PRP
/-! Signatures that fail exactly one check of the verifier: `verify` rejects each, and accepts it once that check is left out.
The program prints them, in the format of `kats_rejected.json`, for all sets or for those named. -/
open Faest Test
open Prog hiding pure bind

namespace Faest.Ctx
variable (C : Ctx)

def grindWith (ok : C.Key → Bool) (ch2 : C.Ch2) (a : List C.K) : (left ctr : Nat) → Prog C.O (Option (C.Key × BitVec 32))
  | 0, _ => .pure none
  | left + 1, ctr =>
    (C.hash .H23 (C.z3 ch2 a (BitVec.ofNat 32 ctr)) C.P.lam).bind fun ch3 =>
      if ok ch3 then .pure (some (ch3, BitVec.ofNat 32 ctr)) else grindWith ok ch2 a left (ctr + 1)

/-- `sign`, with `ok` as the test of `chall₃`. The children of the nodes in `S` have the key 0. -/
def signWith (ok : C.Key → Bool) (S : Nat → Bool) (k : C.Key) (pk : PK C.P) (msg : Bits) (rho : C.Key) :
    Prog C.O (Option (Signature C.P)) := do
  let mu ← C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)
  let t ← C.hash .H3 (C.zH3 pk.x k mu rho) (C.P.lam + 128)
  let r : C.Key := t.extractLsb' 0 _
  let ivpre : BitVec 128 := t.extractLsb' C.P.lam _
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let keys := C.expandTree iv S (C.noKeys.setIfInBounds 0 r)
  let lv := C.leaves uh iv keys
  let com ← C.hashComs (lv.map (·.map (·.2)))
  let pre := C.signerPre (C.streams iv lv) (C.prg r iv (2 ^ 31 - 1) _)
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h0 ← C.h5 iv le.2 le.1
      let h1 ← C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)
      pure (h0, h1)) (C.labels pre.Y).zipIdx
  let cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let ch1 ← C.hash .H21 (C.z1 mu com pre.c cmult ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 V vbar
  let w := C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  let a := C.owfProve pk w V pre.ubar vbar ch2
  match ← C.grindWith ok ch2 a.toList (2 ^ 32) 0 with
  | none => pure none
  | some (ch3, ctr) =>
    let δ : C.Chal := ch3.setWidth _
    let opened := (C.revealed δ).map fun α => keys.getD α 0
    pure (some
      { c := pre.c, cmult := cmult, ut := ut, d := d
        a := Vector.ofFn fun j => a.getD (j + 1) 0
        coms := Vector.ofFn fun i => ((lv.getD i []).getD (C.idx δ i) (0, 0)).2
        nodes := Vector.ofFn fun t => opened.getD t 0
        ch3 := ch3, ivpre := ivpre, ctr := ctr })

theorem grindWith_admissible (ch2 a n ctr) : C.grindWith C.admissible ch2 a n ctr = C.grind ch2 a n ctr := by
  induction n generalizing ctr with
  | zero => rfl
  | succ n ih => simp only [grindWith, grind, ih]

example : C.signWith C.admissible (fun _ => false) = C.sign := by
  funext k pk msg rho
  simp only [signWith, sign, grindWith_admissible, bind, pure]
  repeat (with_reducible refine congrArg (Prog.bind _) (funext fun _ => ?_))
  split <;> with_reducible rfl

/-- `verify`, with other tests of `chall₃` and of the opening, and another last comparison. -/
def verifyWith (grindOk : C.Key → Bool) (openingOk : C.Chal → List C.Key → Bool) (pk : PK C.P) (msg : Bits)
    (σ : Signature C.P) (same : C.Key → C.Key → Bool := (· == ·)) : Prog C.O Bool := do
  let mu ← C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  let δ : C.Chal := σ.ch3.setWidth _
  if !grindOk σ.ch3 then pure false else
  let uh ← C.uhash iv
  if !openingOk δ σ.nodes.toList then pure false else
  let rc ← C.reconstruct iv uh δ σ.coms σ.nodes.toList σ.c σ.cmult
  let ch1 ← C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta δ) σ.ut) σ.d) _
  let a0 := C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a
  let ch3 ← C.hash .H23 (C.z3 ch2 (a0 :: σ.a.toList) σ.ctr) C.P.lam
  pure (same ch3 σ.ch3)

example : (C.verifyWith C.grindOk C.openingOk · · ·) = C.verify := rfl

/-- `revealed`, computed from the paths of the hidden leaves, for the search of a counter. The program compares the two. -/
def fastRevealed (δ : C.Chal) : List Nat :=
  let path (α : Nat) := (List.range (depth α)).map fun up => (α + 1) >>> up
  let marked := ((List.range C.P.tau).flatMap fun i => path (C.P.pos i (C.idx δ i))).mergeSort (· ≥ ·) |>.eraseReps
  (marked.map (· ^^^ 1)).filter (!marked.contains ·) |>.map (· - 1)

end Faest.Ctx

def hex (l : Bits) : String :=
  String.join ((packBits l).toList.map fun x => String.ofList [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

/-- Five independent jobs for a set, which give five signatures. -/
def rejected (name : String) (s : ParamSet) : IO (List (IO (List String))) := do
  let C := ctx s
  let run {α} (p : Prog C.O α) := exec (shakeOf C) (seeded 7) p
  let m : Bits := unpackBits ⟨#[1]⟩
  let δ (c : C.Key) : C.Chal := c.setWidth _
  let opened (c : C.Key) := C.fastRevealed (δ c)
  let compare (c : C.Key) : IO Unit := if opened c == C.revealed (δ c) then pure () else throw (.userError s!"{name}: fastRevealed")
  let sign (D : Prog C.O (Option (Signature C.P))) := do
    let σ ← (← run D).getDM (throw (.userError "no counter"))
    compare σ.ch3
    pure σ
  let line (what : String) (pk : PK C.P) (σ : Signature C.P) (lax : Prog C.O Bool) := do
    if (← run (C.verifyBits pk m σ.toBits)) || !(← run lax) then throw (.userError s!"{name}: {what}")
    pure s!"\{\"set\": \"{name}\", \"fails\": \"{what}\", \"x\": \"{hex (toBits pk.x)}\", \"y\": \"{hex (toBits pk.y)}\", \"msg\": \"{hex m}\", \"sig\": \"{hex σ.toBits}\"}"
  let (k, pk) ← run C.keyGen
  let compared := do
    for c in [0, .allOnes _] ++ (← run (vec (bits _) 8)).toList do compare c
    pure []
  let grinding := do
    let σ ← sign (C.signWith (fun c => !C.grindOk c && (opened c).length ≤ C.P.Topen) (fun _ => false) k pk m 0)
    let cleared := { σ with ch3 := (δ σ.ch3).setWidth _ }
    pure [← line "grinding" pk σ (C.verifyWith (fun _ => true) C.openingOk pk m σ),
      ← line "grinding bits in the last comparison" pk cleared
        (C.verifyWith C.grindOk C.openingOk pk m cleared (δ · == δ ·))]
  -- The key that does not fit is that of a node of depth `top`, and these keys are 0.
  let top := if name.endsWith "s" then 3 else 4
  let length := do
    let σ ← sign (C.signWith (fun c => C.grindOk c && (opened c).length == C.P.Topen + 1 &&
      Ctx.depth ((opened c).getLastD 0) == top) (Ctx.depth · < top) k pk m 0)
    pure [← line "length of the opening" pk σ
      (C.verifyWith C.grindOk (fun δ l => (l.drop (C.revealed δ).length).all (· == 0)) pk m σ)]
  let padding := do
    let short ← sign (C.signWith (fun c => C.grindOk c && (opened c).length < C.P.Topen) (fun _ => false) k pk m 0)
    let σ := { short with nodes := short.nodes.setIfInBounds (C.P.Topen - 1) 1 }
    pure [← line "padding of the opening" pk σ
      (C.verifyWith C.grindOk (fun δ l => (C.revealed δ).length ≤ l.length) pk m σ)]
  -- Constraint number `ℓ` is `k[0] · k[1] = 0`. It enters the signature, so the signer leaves it out too.
  let pk' : PK C.P := ⟨pk.x, C.owf pk.x (k ||| 3)⟩
  let D : Ctx := { C with cons := fun A pk w => (C.cons A pk w).eraseIdx C.P.ell }
  let keyBits := do
    pure [← line "low bits of the key" pk' (← sign (C.sign (k ||| 3) pk' m 0))
      (D.verify pk' m (← sign (D.sign (k ||| 3) pk' m 0)))]
  pure [compared, grinding, length, padding, keyBits]

def main (names : List String) : IO Unit := do
  let sets := [("128f", ParamSet.f128f), ("EM-128f", .em128f), ("192f", .f192f), ("EM-192f", .em192f),
    ("256f", .f256f), ("EM-256f", .em256f), ("128s", .f128s), ("EM-128s", .em128s), ("192s", .f192s),
    ("EM-192s", .em192s), ("256s", .f256s), ("EM-256s", .em256s)]
  let sets := sets.filter fun (name, _) => names.isEmpty || names.contains name
  let jobs ← sets.mapM fun (name, s) => rejected name s
  -- The longest jobs start first.
  let tasks ← jobs.flatten.reverse.mapM (IO.asTask ·)
  let lines ← tasks.reverse.mapM fun task => do IO.ofExcept task.get
  IO.println s!"[{",\n".intercalate lines.flatten}]"
