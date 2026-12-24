import Test.Potluck.Common
import Rep3.Spec.Callers
/-!
The end-to-end game of `Rep3/Spec/RealGame.lean` with FAEST-EM-128f, SHAKE, one corrupt party, a batch of two compact
presignatures and an insecure protocol in the place of the MPC. Honest runs give valid signatures, which are no
forgery, and the key that the protocol leaks wins unless single use is broken. Further cases run the callers of
`Callers.lean`, a late corruption in the game of `AdaptiveGame.lean`, and the streams on a vector of NIST SP 800-38A.
usage: game (a|b|c|d|callers|late|ctr)
-/
open Faest Faest.Rep3 Faest.Rep3.E2E Faest.Static Test
open Prog hiding pure bind

partial def exec0 {α : Type} (tape : Nat → Nat) (p : Prog Sig.empty α) (i : Nat := 0) : IO α :=
  match p with
  | .pure a => pure a
  | .unif n k => exec0 tape (k (Fin.ofNat (n + 1) (tape i))) (i + 1)
  | .query q _ => nomatch q

abbrev C : Ctx := ctx .em128f
abbrev G : Group := trio C
def H := shakeOf C

def stream (input : String) (m : Nat) : Vector C.K m :=
  let bytes := shake 168 input.toUTF8 (16 * m)
  Vector.ofFn fun j => ⟨.ofNat _ (natOfBytes (bytes.extract (16 * j) (16 * j + 16)))⟩
def coinsFrom (x : String) : G.Coins := ⟨stream ("s" ++ x) _, stream ("d" ++ x) _, (stream ("b" ++ x) 1)[0], stream ("p" ++ x) _⟩
def shakePrf : Prf G where
  coins κ x := coinsFrom s!"{κ} {x.1} {x.2.1.name} {x.2.1.first.toList} {x.2.1.signers} {x.2.2}"
  mask κ x := stream s!"m{κ} {x.1} {x.2.1.sid.name} {x.2.1.sid.first.toList} {x.2.1.sid.signers} {x.2.1.Q.toList} {x.2.1.mu} {x.2.2}" _

initialize outCache : IO.Ref (List (UInt64 × Output)) ← IO.mkRef []
unsafe def memoU (key : UInt64) (f : Unit → Output) : Output := unsafeBaseIO do
  match (← outCache.get).lookup key with
  | some o => pure o
  | none => let o := f (); let l := (List.finRange 3).map o.given; let o : Output := ⟨o.opened, fun i => l.getD i.val []⟩
            outCache.modify ((key, o) :: ·); pure o
@[implemented_by memoU] def memo (_ : UInt64) (f : Unit → Output) : Output := f ()

def pubCoins (n : Nat) : BitVec n := .ofNat n (natOfBytes (shake 168 "public coins".toUTF8 (n / 8)))

@[noinline] def runOn (P : Program) (v : List Nat) (c : BitVec P.coins) : Output := P.run (fun j => .ofNat _ (v.getD j.val 0)) c
/-- An insecure "MPC": everybody announces its input, and the coins are public. -/
def clear (P : Program) : Protocol := fun i _ input _ _ =>
  .round (some input) (some input) true true fun a b =>
    let x (j : Party) : Bits := if j = i then input else if j = i + 2 then a else b
    .done ((memo (hash (P.coins, x 0, x 1, x 2)) fun _ => runOn P ((List.finRange 3).map fun j => (ofBits (P.inputs j) (x j)).toNat) (pubCoins P.coins)).to i)

abbrev scen (dealt : Bool) (helper corrupt : Option Party) : Scenario :=
  Scenario.mk C H shakePrf (fun s => s.name) (fun _ => []) (BitVec.ofNat 128) dealt 20 helper
    (fun job pk => clear (match job with | .keyGen => withholding helper (keyGenProgram C 20) | .presign b _ => presignProgram C H pk b)) corrupt 4

def decode (iv : BitVec 128) (ch3 : C.Key) (released : List C.K) : List C.Key := Id.run do
  let δ : C.Chal := ch3.setWidth _
  let revealed := C.revealed δ
  let mut keys := C.noKeys
  for h in Sketch.heights C.P do
    let layer := Sketch.layer C.P h
    for a in layer.filter (!C.hidden δ ·) do
      let s := C.prg keys[a]! iv a (2 * C.P.lam)
      keys := (keys.set! (2 * a + 1) (s.extractLsb' 0 _)).set! (2 * a + 2) (s.extractLsb' C.P.lam _)
    let v : G.Nodes := Vector.ofFn fun j => ⟨keys[j.val + 1]!⟩
    let known : List (List C.K) := [0, 1].map fun b => (List.range (Sketch.rank C.P h)).map (Sketch.syndrome G v h b)
    for (c, y) in revealed.zip released do
      if (c - 1) / 2 ∈ layer then
        let n : List C.K := Sketch.locator G δ h ((c - 1) / 2)
        let gain : C.K := Ctx.horner (Sketch.point G h ((c - 1) / 2)) n.reverse
        let rest : List C.K := n.zipWith (· * ·) (known.getD ((c - 1) % 2) [])
        keys := keys.set! c (rest.foldl (· + ·) y * gain.inverse).val
  revealed.map (keys[·]!)

abbrev M := ExceptT String (Prog (E2E.Api C))
def call (q : E2E.Call C) : M ((E2E.Api C).R q) := ExceptT.lift (ask (S := E2E.Api C) q)
def message (i : Nat) : Bits := toBits (BitVec.ofNat 32 i)

/-- The honest parties join, and the corrupt one sends its set-up, identifier and input. -/
def job (c : Option Party) (j : Job) (input : Bits) : M (View Bits) := do
  let hon := (List.finRange 3).filter (c ≠ some ·)
  for i in hon do
    let some _ ← (call (.join j i []) : M (Option (View Bits))) | throw s!"join refused {i}"
  for m in [List.replicate 256 true, [], input] do
    for i in hon do
      let _ ← call (.send j i m)
      for k in hon do let _ ← call (.deliver j i k)
  call (.deliver j 0 0)

structure Res where
  pk : PK C.P
  sigs : List (Bits × Bits)
  forged : Bits

/-- Rust's options (normal, early, compact). Signers 0 and 1, batch of 2. Sign `msgs` as (session, message). -/
def attack (c : Option Party) (msgs : List (Nat × Nat)) (start : Dealt C) : M Res := do
  let kg := (keyGenProgram C 20).run (fun _ => 0) (pubCoins _)
  let hon : Party := if c = some 0 then 1 else 0
  let (pk, share) : PK C.P × G.Triple ← match start with
    | some (pk, sh) => pure (pk, sh.getD default)
    | none => do
      let v ← job c .keyGen []
      let some o := outputs v hon | throw "no key"
      let some h := readKey C (o, kg.given (c.getD 0)) | throw "gave up"
      pure h
  let b : Batch := ⟨some 2, 2, true, true, true⟩
  let own (j : Nat) : G.Coins := coinsFrom s!"corrupt {j}"
  let v ← job c (.presign b [true]) (if c.any (· ∈ b.signers) then signerInput b (c.getD 0) share [own 0, own 1] else [])
  let some opened := outputs v hon | throw "no presignature"
  let mut sigs := []
  for (j, m) in msgs do
    let ses : Session := ⟨b, [true], j⟩
    let some pub := readPub C H pk 2 opened j | throw "key check"
    let msg := message m
    let mu := withHash H (C.digest pk msg)
    let lbl := withHash H (C.label pk)
    let Q : G.Quorum := #v[true, true, false]
    let ys ← [0, 1].mapM fun (i : Party) => do
      if c = some i then pure (wordPart b (G.round1 (own j) i Q mu [shakePrf.mask 5 (lbl, ⟨ses.sid C, Q, mu⟩, (0, 1))]))
      else match ← (call (.round1 ses i Q msg 5) : M (Option (List C.K))) with
        | some y => pure y | none => throw "round 1"
    let tk (e : Nat) : C.K := Checks.total (([0, 1] : List Party).zip ys) fun (i, y) =>
      y.getD e 0 + G.weight [0, 1] i * Sanity.valueAt C mu (Sanity.masked C ses opened i) e
    let a : Vector C.K 7 := Vector.ofFn fun e => tk e
    let some (ch3, ctr) := withHash H (C.challenge pub.ch2 a mu) | throw "counter"
    let code := b.code C
    let rs ← [0, 1].mapM fun (i : Party) => do
      let pads ← if c = some i then pure (code.release ch3 (own j).pad) else
        match ← (call (.round2 ses i msg a (tk (7 + i.val))) : M G.Reply) with
        | .pads _ l => pure l | .badMac => throw "bad mac" | _ => throw "round 2"
      let kh : G.Nodes := Vector.ofFn fun e => if e.val < b.treeWidth C then Sanity.masked C ses opened i (13 + e.val) else 0
      pure ((code.release ch3 kh).zipWith (fun x y => G.weight [0, 1] i * (x + y)) pads)
    let iv := withHash H (C.hash .H4 (C.zH4 pub.ivpre lbl) 128)
    let nodes := decode iv ch3 ((rs.getD 0 []).zipWith (· + ·) (rs.getD 1 []))
    sigs := sigs ++ [(msg, (C.assemble pub a mu ch3 ctr nodes).toBits)]
  -- The key, from what the corrupt party was sent.
  let sh (i : Party) : C.K := if c = some i then share[0] else ⟨slice ((v.messages i (c.getD 2)).getD 2 []) 0 _⟩
  let k : C.K := G.weight [0, 1] 0 * sh 0 + G.weight [0, 1] 1 * sh 1
  let f := ((withHash H (C.sign' k.val pk (message 99) 0)).map Signature.toBits).getD []
  pure ⟨pk, sigs, f⟩

def go (dealt : Bool) (helper c : Option Party) (msgs : List (Nat × Nat)) (signed : Nat) (keyWins : Bool) : IO Unit := do
  let D := scen dealt helper c
  let (owner, r, s) ← exec0 (seeded 1) (Sanity.play D fun st => (attack c msgs st).run)
  let .ok r := r | throw (.userError "the forger gave up")
  let (m0, σ0) := r.sigs.headD ([], [])
  let name := s!"dealt {dealt}, helper {helper}, corrupt {c}, (session, message) {msgs}"
  check s!"{name}: valid signatures" (r.sigs.all fun (m, σ) => withHash H (C.verifyBits' r.pk m σ))
  check s!"{name}: N(msg) = {signed}" (D.timesSigned s m0 == signed)
  check s!"{name}: a replay loses" (!D.wins owner false (m0, [σ0]) s && !D.wins owner true (m0, [σ0]) s &&
    !D.wins owner true (m0, (r.sigs.filter (·.1 = m0)).map (·.2)) s)
  check s!"{name}: the leaked key {if keyWins then "wins" else "loses"}"
    ([false, true].all fun strong => D.wins owner strong (message 99, [r.forged]) s == keyWins)
  check s!"{name}: the leaked key forges" (forged D owner false (message 99, [r.forged]) s)

/-- Behind callers that approve the quorum `Q` only. -/
def guarded (dealt : Bool) (c : Option Party) (Q : G.Quorum) (msgs : List (Nat × Nat)) : IO (Except String Res × Bool) := do
  let D := scen dealt none c
  let (owner, (r, _), s) ← exec0 (seeded 1)
    (Sanity.play D fun st => (attack c msgs st).run.simulate (E2E.callers D (fun _ Q' => Q' = Q) true (st.map (·.1))) [])
  pure (r, r.toOption.any fun r => r.sigs.all (fun (m, σ) => withHash H (C.verifyBits' r.pk m σ)) &&
    D.wins owner false (message 99, [r.forged]) s)

def callersTest : IO Unit := do
  let refused (r : Except String Res × Bool) := r.1 matches .error "round 1"
  check "callers pass two sessions and a retry" (← guarded false (some 1) #v[true, true, false] [(0, 1), (1, 2), (0, 1)]).2
  check "callers refuse a second message" (refused (← guarded false (some 1) #v[true, true, false] [(0, 1), (0, 2)]))
  check "callers refuse another quorum" (refused (← guarded true (some 1) #v[false, true, true] [(0, 1)]))

/-- With nobody corrupt, party 1 answers Round 1 for message 1 and party 0 for message 2. Then party 0 is corrupted. -/
def late : IO Unit := do
  let D := scen true none none
  let b : Batch := ⟨some 2, 2, true, true, true⟩
  let j : Job := .presign b [true]
  let Q : G.Quorum := #v[true, true, false]
  let get (q : Adaptive.Request C) := ask (S := Adaptive.Requests C) q
  let A (pk : Option (PK C.P)) : Prog (Adaptive.Requests C) (Option (G.Triple × Bool × C.K)) := do
    let pk := pk.getD ⟨0, 0⟩
    let _ ← (job none j []).run.lift (S := E2E.Api C) fun q => get (.call q)
    let _ ← get (.call (.round1 ⟨b, [true], 0⟩ 1 Q (message 1) 0))
    let ses : Session := ⟨b, [true], 1⟩
    let y : Option (List C.K) ← get (.call (.round1 ses 0 Q (message 2) 0))
    let early : Option G.Seed ← get (.key (D.seedLabel (ses.sid C), [0]))
    let some e ← (get (.corrupt 0) : Prog _ (Option (Adaptive.Exposed C))) | pure none
    let some seed ← (get (.key (D.seedLabel (ses.sid C), [0])) : Prog _ (Option G.Seed)) | pure none
    let some pair ← (get (.key (D.pairLabel (ses.sid C), [0, 1])) : Prog _ (Option G.Seed)) | pure none
    let other : Option G.Seed ← get (.key (D.seedLabel (ses.sid C), [1]))
    let lbl := withHash H (C.label pk)
    let mu := withHash H (C.digest pk (message 2))
    let again := G.round1 (shakePrf.coins seed (lbl, ses.sid C, 0)) 0 Q mu [shakePrf.mask pair (lbl, ⟨ses.sid C, Q, mu⟩, (0, 1))]
    let first (l : Bits) : C.K := ⟨slice l 0 _⟩
    pure (e.share.map (·, early.isNone && other.isNone && y == some (wordPart b again),
      G.weight [0, 1] 0 * first ((e.joins j).elim [] (·.input)) + G.weight [0, 1] 1 * first ((e.received j 1).getD 2 [])))
  let run : Prog Sig.empty _ := do
    let owner ← D.drawOwner
    let r ← ((A (owner.map (·.pk))).simulate (Adaptive.oracles D (Adaptive.realBox D) owner) {}).simulate (Adaptive.drawKeys C _) []
    pure (owner, r.1)
  let (some o, some (share, keys, k), s) ← exec0 (seeded 1) run | throw (.userError "the attacker gave up")
  check "late corruption: the dealt shares" (share == o.share 0)
  check "late corruption: the party's keys and no others, which give its answer" keys
  check "late corruption: its input and messages give the leaked key" (k.val == o.k)
  let wins (m : Nat) := Adaptive.wins D (some o) false
    (message m, ((withHash H (C.sign' k.val o.pk (message m) 0)).map Signature.toBits).toList) s
  check "late corruption: a request that it completes counts as signed" (!wins 1)
  check "late corruption: the answer of the corrupted party does not" (wins 2)

/-- F.5.1, the first two output blocks. -/
def ctr : IO Unit := do
  let bytes (n : Nat) : BitVec 128 := .ofNat _ (natOfBytes ⟨(bytesOfNat n 16).data.reverse⟩)
  let start := 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff
  let σ := ctrStream (fun j => bytes start ^^^ bytes (start + j)) (bytes start ++ bytes 0x2b7e151628aed2a6abf7158809cf4f3c)
  check "counter mode" (bvOfFn 256 σ == bytes 0x362b7c3c6773516318a077d7fc5073ae ++ bytes 0xec8cdf7398607cb0f2d21675ea9ea1e4)

def main : List String → IO Unit
  | ["a"] => go false (some 2) (some 0) [(0, 1), (1, 1)] 2 true
  | ["b"] => go false (some 2) (some 2) [(1, 1)] 1 true
  | ["c"] => go true none (some 1) [(0, 1), (0, 2)] 1 false
  | ["d"] => go false none (some 1) [(1, 3)] 1 true
  | ["callers"] => callersTest
  | ["late"] => late
  | ["ctr"] => ctr
  | _ => throw (.userError "usage")
