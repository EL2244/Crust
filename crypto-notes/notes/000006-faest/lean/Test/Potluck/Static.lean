import Test.Potluck.Common
import Potluck.Spec.StaticSketch
import Potluck.Spec.StaticStatement
import Potluck.Spec.StaticSanity
import Potluck.Spec.UnmodifiedDirect
/-!
The sketch against the Rust code, and explicit attackers in the game of `Potluck/Spec/StaticGame.lean` with
FAEST-EM-128f and SHAKE, for 2 of 3 signers with party 0 corrupt.
usage: static vectors FILE | static games | static probes | static reductions
-/
open Faest Faest.Static Test
open Prog hiding pure bind

abbrev grp (C : Ctx) : Group := ⟨C, 3, 2, 1, true⟩
variable (C : Ctx)

/-- The revealed nodes from the release of the sketch, from the root down. -/
def decode (iv : BitVec 128) (ch3 : C.Key) (released : List C.K) : List C.Key := Id.run do
  let δ : C.Chal := ch3.setWidth _
  let revealed := C.revealed δ
  let mut keys := C.noKeys
  for h in Sketch.heights C.P do
    let layer := Sketch.layer C.P h
    for a in layer.filter (!C.hidden δ ·) do
      let s := C.prg keys[a]! iv a (2 * C.P.lam)
      keys := (keys.set! (2 * a + 1) (s.extractLsb' 0 _)).set! (2 * a + 2) (s.extractLsb' C.P.lam _)
    let v : (grp C).Nodes := Vector.ofFn fun j => ⟨keys[j.val + 1]!⟩
    let known : List (List C.K) := [0, 1].map fun b => (List.range (Sketch.rank C.P h)).map (Sketch.syndrome (grp C) v h b)
    for (c, y) in revealed.zip released do
      if (c - 1) / 2 ∈ layer then
        let n : List C.K := Sketch.locator (grp C) δ h ((c - 1) / 2)
        let gain : C.K := Ctx.horner (Sketch.point (grp C) h ((c - 1) / 2)) n.reverse
        let rest : List C.K := n.zipWith (· * ·) (known.getD ((c - 1) % 2) [])
        keys := keys.set! c (rest.foldl (· + ·) y * gain.inverse).val
  revealed.map (keys[·]!)

def vectors (line : String) : IO Unit := do
  let [name, iv, ch3, nodes, sketch, released] := line.splitOn " " | throw (.userError "format")
  let C := ctx (if name = "EM-128f" then .em128f else .em128s)
  let parse (s : String) : Array C.K := (s.splitOn ",").toArray.map fun x => ⟨.ofNat _ x.toNat!⟩
  let pad (a : Array C.K) : (grp C).Nodes := Vector.ofFn (a.getD · 0)
  let ch3 : C.Key := .ofNat _ ch3.toNat!
  let (nodes, sketch, released) := (pad (parse nodes), parse sketch, (parse released).toList)
  let code := Code.sketch (grp C)
  check s!"{name}: the sketch ({sketch.size} entries) is Rust's" (code.encode nodes == pad sketch && sketch.size == Sketch.width C.P)
  check s!"{name}: the release ({released.length} entries) is Rust's" (code.release ch3 (pad sketch) == released)
  check s!"{name}: it decodes to the revealed nodes"
    (decode C (.ofNat _ iv.toNat!) ch3 released == ((grp C).select nodes ch3).map (·.val))

def stream (input : String) (m : Nat) : Vector C.K m :=
  let bytes := shake 168 input.toUTF8 (16 * m)
  Vector.ofFn fun j => ⟨.ofNat _ (natOfBytes (bytes.extract (16 * j) (16 * j + 16)))⟩
def coinsFrom (x : String) : (grp C).Coins :=
  ⟨stream C ("s" ++ x) _, stream C ("d" ++ x) _, (stream C ("b" ++ x) 1)[0], stream C ("p" ++ x) _⟩

def shakePrf : Prf (grp C) where
  coins κ x := coinsFrom C s!"{κ} {x.1} {x.2.1.name} {x.2.1.first.toList} {x.2.1.signers} {x.2.2}"
  mask κ x := stream C s!"m{κ} {x.1} {x.2.1.sid.name} {x.2.1.sid.first.toList} {x.2.1.sid.signers} {x.2.1.Q.toList} {x.2.1.mu} {x.2.2}" _
def constantPrf : Prf (grp C) := ⟨fun _ _ => ⟨default, default, 0, default⟩, fun _ _ => default⟩

abbrev M := ExceptT String (Prog (Api (grp C)))
def call (q : Call (grp C)) : M C ((Api (grp C)).R q) := ExceptT.lift (ask (S := Api (grp C)) q)
def ro {α} (p : Prog C.O α) : M C α := ExceptT.lift (p.lift fun q => ask (S := Api (grp C)) (.ro q))
def message (i : Nat) : Bits := toBits (BitVec.ofNat 32 i)
def sidOf (i : Nat) : (grp C).Sid := ⟨message i, #v[0, 2], [0, 1, 2]⟩
def own : (grp C).Coins := coinsFrom C "party 0"

/-- One seed for all sessions and long-term pair keys. Session 0 uses the sketch, the others `code`. -/
def setup (code : Code (grp C)) : Setup (grp C) :=
  ⟨[0], fun _ => [], fun _ => [], fun sid => if sid.name = message 0 then .sketch _ else code⟩

/-- Releases the two children of the root, which is not safe. -/
def leaky : Code (grp C) := ⟨id, fun _ => [0, 1].map fun α => Vector.ofFn fun j => if j.val = α then 1 else 0⟩

def keyCheck (share : (grp C).Triple) : M C (Option C.K) := call C (.check #v[0, 2] (.replicate _ share))
def presign (b i : Nat) : M C (grp C).Blob := do
  let .ok blob _ ← call C (.presign b (sidOf C i) (.replicate _ (own C))) | throw "not presigned"
  pure blob
def ivOf (pk : PK C.P) (b : (grp C).Blob) : M C (BitVec 128) := ro C do C.hash .H4 (C.zH4 b.pub.ivpre (← C.label pk)) 128

/-- Session `i` on message 0: Round 1 with `Q`, which contains party 0, and Round 2 with parties 0 and 1 and with
`shift` added to `a`. -/
def rounds (pk : PK C.P) (code : Code (grp C)) (i : Nat) (b : (grp C).Blob) (Q : List (Fin 3)) (shift : C.K := 0) :
    M C (C.Key × List C.K × (List C.Key → Bits)) := do
  let G := grp C
  let mu ← ro C (C.digest pk (message 0))
  let set : Vector Bool 3 := Vector.ofFn (Q.contains ·)
  let mask (j : Fin 3) : G.Word := stream C s!"chosen {j}" _
  let w ← Q.foldlM (init := (default : G.Word)) fun w j => do
    let y : Option G.Word ← if j = 0 then pure (some (G.round1 (own C) j set mu ((Q.erase 0).map mask)))
      else call C (.round1 (sidOf C i) j set (message 0) (mask j))
    let some y := y | throw "Round 1 refused"
    let l := G.weight Q j
    pure (G.plus w (G.plus y ((G.eval (b.s.getD j default) mu).map (l * ·))))
  let a : Vector C.K 7 := Vector.ofFn (w.getD · 0 + shift)
  let some (ch3, ctr) ← ro C (C.challenge b.pub.ch2 a mu) | throw "no counter"
  let .pads _ pads ← call C (.round2 (sidOf C i) 1 (message 0) a (w.getD 8 0)) | throw "Round 2 failed"
  let (l0, l1) := ((grp C).weight [0, 1] 0, (grp C).weight [0, 1] 1)
  let rest : (grp C).Nodes := ((grp C).plus (b.k.getD 0 default) (own C).pad).zipWith (l0 * · + l1 * ·) (b.k.getD 1 default)
  pure (ch3, (code.release ch3 rest).zipWith (· + l1 * ·) pads, fun nodes => (C.assemble b.pub a mu ch3 ctr nodes).toBits)

abbrev Attacker := PK C.P → (grp C).Triple → M C (Nat × List Bits)

/-- A failed key check, then two sessions from one check. It stops unless both signatures are valid. -/
def batch : Attacker C := fun pk share => do
  if (← keyCheck C (share.map (· + 1))) ∈ [none, some 0] then throw "a wrong share passed"
  let .aborted _ ← call C (.presign 0 (sidOf C 0) (.replicate _ (own C))) | throw "not aborted"
  if (← keyCheck C share) ≠ some 0 then throw "the true share failed"
  let (b0, b1) := (← presign C 1 0, ← presign C 1 1)
  let (ch3, released, sig0) ← rounds C pk (.sketch _) 0 b0 [0, 1, 2]
  let (_, nodes, sig1) ← rounds C pk (.table _) 1 b1 [0, 2]
  let σs := [sig0 (decode C (← ivOf C pk b0) ch3 released), sig1 (nodes.map (·.val))]
  for σ in σs do if !(← ro C (C.verifyBits' pk (message 0) σ)) then throw "invalid signature"
  pure (0, σs)

/-- Take `top` to start with nodes 1 and 2, compute the key, and sign message 1. -/
def forge (pk : PK C.P) (b : (grp C).Blob) (top : List C.K) : M C (Nat × List Bits) := do
  let iv ← ivOf C pk b
  let keys := C.expandTree iv (· == 0) ((C.noKeys.set! 1 top[0]!.val).set! 2 top[1]!.val)
  let k : C.Key := (b.pub.d ^^^ (C.signerPre (C.streams iv (C.leaves 0 iv keys)) 0).u).setWidth _
  let some σ ← ro C (C.sign' k pk (message 1) 0) | throw "no counter"
  pure (1, [σ.toBits])

/-- Assumes that the honest signers' pads are zero. -/
def readBlob : Attacker C := fun pk share => do
  let _ ← keyCheck C share
  let b ← presign C 0 1
  forge C pk b ([0, 1].map fun j => (grp C).weight [1, 2] 1 * b.k[1]!.getD j 0 + (grp C).weight [1, 2] 2 * b.k[2]!.getD j 0)

def readRelease (code : Code (grp C)) : Attacker C := fun pk share => do
  let _ ← keyCheck C share
  let b ← presign C 0 1
  forge C pk b (← rounds C pk code 1 b [0, 1]).2.1

/-- An attacker that gives up aborts the test (LEAN_ABORT_ON_PANIC), so `false` means that it ran to its end and lost. -/
def forger (A : Attacker C) : Forger (grp C) := fun pk shares => do
  match ← (A pk (shares 0).get!).run with
  | .ok (m, σs) => pure (message m, σs)
  | .error e => pure (panic e)

def run {α} (p : Prog C.O α) : IO α := exec (shakeOf C) (seeded 0) p

def wins (code : Code (grp C)) (F : Prf (grp C)) (A : Attacker C) : IO Bool := run C (game (setup C code) F true (forger C A))

/-- The outcomes of the game, of the game with random functions for the PRF, of the reduction and of the collision finder. -/
def terms (name : String) (E : Setup (grp C)) (F : Prf (grp C)) (A : Forger (grp C)) (expected : List Bool) : IO Unit := do
  let got := [← run C (game E F true A), ← run C (withRandom (experiment E true A)), ← run C (C.preGame true (reduction E A)),
    ← run C (C.collisionGame (collisionFinder E A))]
  check s!"{name}: game, random functions, reduction, collision = {got}" (got == expected)

/-- What a party 0 that has passed the key check observes. -/
def sees (E : Setup (grp C)) (F : Prf (grp C)) (A : PK C.P → (grp C).Triple → M C Bool) : IO Bool := do
  let (_, (m, _), _) ← run C (withPrf F (play E (forger C fun pk share => do
    let _ ← keyCheck C share
    pure ((← A pk share).toNat, []))))
  pure (m == message 1)

/-- Party 1 answers the same quorum and message alike in sessions 0 and 1. -/
def sameAnswers : PK C.P → (grp C).Triple → M C Bool := fun _ _ => do
  let ys ← [0, 1].mapM fun i => do
    let _ ← presign C 0 i
    let some y ← call C (.round1 (sidOf C i) 1 #v[false, true, true] (message 0) default) | throw "Round 1 refused"
    pure y
  pure (ys[0]! == ys[1]!)

def secondDigest (records : Bool) : IO Bool := do
  let G : Group := ⟨C, 3, 2, 1, records⟩
  let sid : G.Sid := ⟨message 0, #v[1, 2], [0, 1, 2]⟩
  let zero : G.Coins := ⟨default, default, 0, default⟩
  let vote (m : Nat) : Call G := .round1 sid 1 #v[false, true, true] (message m) default
  let A : Forger G := fun _ _ =>
    .query (.check #v[1, 2] default) fun _ => .query (.presign 0 sid (.replicate _ zero)) fun _ =>
    .query (vote 0) fun a => .query (vote 1) fun b => pure ([Option.isSome a, Option.isSome b], [])
  let (_, (m, _), _) ← run C (withPrf ⟨fun _ _ => zero, fun _ _ => default⟩ (play ⟨[0], fun _ => [], fun _ => [], fun _ => .table _⟩ A))
  pure (m == [true, true])

/-- In the game of direct signing, two runs with one wrong share fail the key check and show different values. -/
def directChecks : IO Bool := do
  let A : Unmodified.Forger (grp C) := fun _ shares =>
    let q : Unmodified.Call (grp C) := .run #v[0, 2] (.replicate _ (message 0)) (.replicate _ ((shares 0).get!.map (· + 1)))
    .query q fun a => .query q fun b => match a, b with
      | .badKey _ v, .badKey _ w => pure ([v != w], [])
      | _, _ => pure ([], [])
  pure ((← run C (Unmodified.play [0] A)).2.1.1 == [true])

/-- A forger that is told the key has the owner sign the listed messages, collects the listed votes (quorum, message,
voters) in one session, and makes `count` signatures on message 0. -/
def probe (name : String) (expected : Bool) (corrupt : List (Fin 3)) (strong : Bool) (count : Nat) (owner : List Nat)
    (votes : List (List (Fin 3) × Nat × List (Fin 3))) : IO Unit := do
  let (k, _) ← exec (shakeOf C) (seeded 0) C.keyGen
  let sid : (grp C).Sid := ⟨message 0, #v[1, 2], [0, 1, 2]⟩
  let forger (pk : PK C.P) : M C (List Bits) := do
    let _ ← call C (.check #v[1, 2] default)
    for m in owner do
      let some σ ← call C (.sign (message m) 7) | throw "the owner did not sign"
      if !(← ro C (C.verifyBits' pk (message m) σ.toBits)) then throw "the owner's signature is invalid"
    let .ok _ _ ← call C (.presign 0 sid (.replicate _ (own C))) | throw "not presigned"
    for (Q, m, voters) in votes do
      for j in voters do
        let some _ ← call C (.round1 sid j (Vector.ofFn (Q.contains ·)) (message m) default) | throw "Round 1 refused"
    (List.range count).mapM fun i => do
      let some σ ← ro C (C.sign' k pk (message 0) (.ofNat _ i)) | throw "no counter"
      pure σ.toBits
  let won ← exec (shakeOf C) (seeded 0) (game ⟨corrupt, fun _ => [], fun _ => [], fun _ => .table _⟩ (shakePrf C) strong
    fun pk _ => do
      match ← (forger pk).run with
      | .ok σs => pure (message 0, σs)
      | .error e => pure (panic e))
  check s!"{name} {if expected then "wins" else "loses"}" (won == expected)

def main : List String → IO Unit
  | ["vectors", file] => do for line in ← IO.FS.lines file do vectors line
  | ["probes"] => do
    let C := ctx .em128f
    probe C "keyAfterOne" true [] false 1 [] [([1, 2], 0, [1])]
    probe C "keyAfterSplit" true [] false 1 [] [([1, 2], 0, [1]), ([1, 2], 1, [2])]
    probe C "keyAfterTwoQuorums" true [] false 1 [] [([1, 2], 0, [1]), ([0, 1, 2], 0, [0, 2])]
    probe C "keyAfterAll" false [] false 1 [] [([1, 2], 0, [1, 2])]
    probe C "corruptCompletes" false [0] false 1 [] [([0, 1], 0, [1])]
    probe C "corruptOutsideQuorum" true [0] false 1 [] [([1, 2], 0, [1])]
    probe C "keyAfterRetry" true [] true 2 [] [([1, 2], 0, [1, 2]), ([0, 1], 0, [0, 1])]
    probe C "reuse" false [0] false 1 [] [([0, 1], 1, [1]), ([0, 2], 2, [2])]
    probe C "ownerSignsOther" true [] false 1 [1] []
    probe C "ownerSignsSame" false [] false 1 [0] []
    probe C "ownerSignsSame, two more" true [] true 2 [0] []
    let table := Code.table (grp C)
    let labels (f : (grp C).Sid → Bits) : Setup (grp C) := ⟨[0], f, f, fun _ => table⟩
    let seedOnly : Prf (grp C) := { constantPrf C with coins κ _ := coinsFrom C s!"{κ}" }
    let maskOnly : Prf (grp C) := { constantPrf C with mask κ _ := stream C s!"{κ}" _ }
    check "equal seed labels share a seed" (← sees C (labels fun _ => [true]) seedOnly (sameAnswers C))
    check "different seed labels do not" (!(← sees C (labels (·.name)) seedOnly (sameAnswers C)))
    check "equal pair labels share a key" (← sees C (labels fun _ => [true]) maskOnly (sameAnswers C))
    check "different pair labels do not" (!(← sees C (labels (·.name)) maskOnly (sameAnswers C)))
    check "with records, a second digest is refused" (!(← secondDigest C true))
    check "without records, it is answered" (← secondDigest C false)
    check "two failed key checks show different values" (← sees C (setup C table) (shakePrf C) fun _ share => do
      pure ((← keyCheck C (share.map (· + 1))) != (← keyCheck C (share.map (· + 1)))))
    check "Round 2 refuses another a" (← sees C (setup C table) (shakePrf C) fun pk _ => do
      try discard (rounds C pk table 1 (← presign C 0 1) [0, 1] (shift := 1)); pure false
      catch e => pure (e == "Round 2 failed"))
    check "direct signing: two failed key checks show different values" (← directChecks C)
  | ["reductions"] => do
    let C := ctx .em128f
    let table := Code.table (grp C)
    terms C "batch" (setup C table) (shakePrf C) (forger C (batch C)) [false, false, false, false]
    terms C "constant PRF" (setup C table) (constantPrf C) (forger C (readBlob C)) [true, false, false, false]
    terms C "unsafe code" (setup C (leaky C)) (shakePrf C) (forger C (readRelease C (leaky C))) [true, true, false, false]
    terms C "t corrupt" { setup C table with corrupt := [0, 1] } (shakePrf C) (Sanity.thief #v[0, 1]) [true, true, false, false]
  | _ => do
    let C := ctx .em128f
    let table := Code.table (grp C)
    check "a batch (sketch and table, corrupt signer in both quorums) gives two valid signatures, which are no forgery"
      (!(← wins C table (shakePrf C) (batch C)))
    check "a constant PRF loses the key" (← wins C table (constantPrf C) (readBlob C))
    check "the same attacker fails against SHAKE" (!(← wins C table (shakePrf C) (readBlob C)))
    check "an unsafe code loses the key" (← wins C (leaky C) (shakePrf C) (readRelease C (leaky C)))
    check "the same attacker fails against the table" (!(← wins C table (shakePrf C) (readRelease C table)))
