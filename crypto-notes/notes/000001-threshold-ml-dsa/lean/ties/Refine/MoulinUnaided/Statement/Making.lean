import Refine.MoulinUnaided.Statement.Batching
import Refine.MoulinUnaided.Statement.Dealing
/-! # Key generation and resharing on bytes

Sections 6 and 9. After the final check the messages are those of KeyingShare in the model, written in the code's order
and padded. One specification serves key generation and the old signers of a resharing, and a second one the new parties. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

/-- What the program leaves: the holder's shares in the model's form and, in key generation, the opened shift K - R. -/
abbrev KeyKept := KeyingShare × Auth
/-- The program of a key session: the shares that a signer deals, from its fresh values, and the rounds, on its shares as
in a batch, the opened products and toss 4. The first round opens six sums of the test on dealt shares and more. -/
structure KeyRun (ω : Type) where
  masks : List Fp → Bool → Fin 5901 → Fp
  run : Option (List Fp × List Fp × Bool) → List Fp → Coin → Except Abort (List Fp × (List Fp → Steps (KeyKept × ω)))
/-- The returned sums of loading and conversion. -/
structure Sums where (D : Auth) (a : Vec 5 Fp) (db : Fin 21 → Fp)
inductive KeyPhase (ω : Type)
  | nonces | upload (mine : List (Bytes × Bytes)) | key | products
  | dealTest (next : List Fp → Steps (KeyKept × ω)) | program (next : List Fp → Steps (KeyKept × ω))
  | final (r : ℕ) (x : KeyKept) (w : ω) | convert (x : KeyKept) | seed (x : KeyKept) (u : Sums)
  | seedCommit (x : KeyKept) (u : Sums) (sd : LateSeed) (k : Checking)
  | seedOpen (x : KeyKept) (u : Sums) (sd : LateSeed) (k : Checking) (l : Landed)
  | claims (x : KeyKept) (u : Sums) (sd : LateSeed)
  | claimsCommit (x : KeyKept) (u : Sums) (sd : LateSeed) (y : Landed) (k : Checking)
  | claimsOpen (x : KeyKept) (u : Sums) (sd : LateSeed) (y : Landed) (k : Checking) (l : Landed)
  | handed | stored (g : Group) (s : Option Share)
/-- A key session. In key generation old is none, and new is the committee. ctx is the context of the pair keys. -/
structure Making (ε ω : Type) where
  (old : Option (Com × Group × Auth)) (new : Com) (ctx kem : Bytes) (coins : Coins) (prep : Prep ε) (fourth : Option (Landed × ℕ))
  (points : Points) (wide : Fin 1301 → ℤ) (phase : KeyPhase ω)
def wideOf {R : Type} (x : Fin 1301 → R) : _root_.MoulinUnaided.Wide R :=
  (fun i => x (i.castLE (by norm_num)), fun l => x ⟨1280 + l, by omega⟩)
def ciphertexts (src dst : Side) : Field := plain .handed [.bytes 1568] src dst
def dealt (dst : Side) : Field := plain .handed [.mod P 5901, .mod q 1301] .signers dst
def listedQ (src : Side) : Field := plain .listed [.mod q 21] src .all
/-- The fields of rounds 1 to 3 around those of the engine, in key generation (gen) and in a resharing. -/
def keyFields {ε ω : Type} (E : Engine ε ω) (gen : Bool) (n : ℕ) : ℕ → List Field
  | 1 => if gen then commitments 4 .signers .signers :: E.fields .upload n ++ [ciphertexts .signers .signers] else
      commitments 1 .new .all :: commitments 3 .signers .signers :: E.fields .upload n ++
        [ciphertexts .signers .new, ciphertexts .new .all]
  | 2 => if gen then tossing' 1 .signers .signers :: E.fields .jointKey n ++ [dealt .signers] else
      { tossing' 1 .all .all with newEntry := [] } :: E.fields .jointKey n ++ [dealt .new]
  | _ => (if gen then tossing' 4 .signers .signers else tossing' 4 .new .all) :: E.fields .multiply n
/-- The last n private fields of a reply. -/
def Landed.tail (l : Landed) (n : ℕ) : Bytes := (l.own.drop (l.fields.length - n)).flatten
variable (O : Calls) (expand : Rho → Mat)
/-- The digest takes in the weights, each plus 128 as one byte. -/
def Chan.bind (ch : Chan) (g : Weights) : Chan := { ch with dg := O.digest "weights" (ch.dg :: List.ofFn fun l => List.ofFn (g l)) }
/-- The digest takes in the vectors of toss 4. -/
def Chan.tossed (ch : Chan) (g : List (Fin 5895 → Fp)) : Chan :=
  { ch with dg := O.digest "vectors" (ch.dg :: g.map fun v => packMod (List.ofFn v)) }
/-- t~ from its returned slots. -/
def tildeOf (y : Fin 1536 → Fp) : Vec 6 Fp := epsilon fun t => ∀ g, slotsAt t g = group y (finProdFinEquiv g)
def listsOf (v : List Fq) (i : Fin 128) (j : Fin 21) : Fq := v.getD (21 * i + j) 0
def sumsOf (gen : Bool) (v : List Fp) : Sums :=
  let c := wideOf (chunk 1301 (if gen then v else v.drop 5895) 0); ⟨if gen then 0 else authOf v, c.1, c.2⟩
def stored (g : Side) : Round := ⟨[echo "stored" [] g g], [[]]⟩
def handed : Field := echo "crs-seed" [.bytes 64] .signers .new

variable {ε ω : Type} (K : Kem) (E : Engine ε ω) (R : KeyRun ω)
namespace Making
variable (ch : Chan) (s : Making ε ω) (l : Landed)
def gen : Bool := s.old.isNone
def dst : Side := if s.gen then .signers else .new
def opening (r : ℕ) (d : List Bytes) : Round := withFirst (keyFields E s.gen ch.parties.signers.length r) d
/-- An empty entry for the field that new parties send first in a resharing. -/
def gap : List Bytes := if s.gen then [] else [[]]
def reveal (fs : List Field) (x : List Fp) : Round := withFirst fs [packMod (ch.pad O "reveal" [ch.dg] x)]
/-- The first message after the final check. -/
def convert (x : KeyKept) : Round × Making ε ω :=
  let v := x.1.first s.gen (wideOf s.wide) (ch.parties.weight Fp ch.place • (s.old.map (·.2.2)).getD 0)
  let y := (if s.gen then [] else List.ofFn (authValues (v .load))) ++ List.ofFn (wideValues (v .conv))
  (withFirst [toAll y.length] (if ch.party then
    [packMod (ch.pad O "load" (ch.dg :: if s.gen then [] else [ch.parties.lw O]) y)] else []), { s with phase := .convert x })
def final (r : ℕ) (x : KeyKept) (w : ω) : Except Abort (Round × Making ε ω) :=
  if r = 5 then pure (s.convert O ch x) else do
    let (p, c, round) ← s.prep.finalCheck O E ch s.coins l w r
    pure (round, { s with prep := p, coins := c, phase := .final r x w })
def proceed : Steps (KeyKept × ω) → Except Abort (Round × Making ε ω)
  | .round x next => pure (Prep.opening O ch x, { s with phase := .program next })
  | .done b => do let (x, w) ← b; s.final O E ch l 0 x w
def mine (δ : F) : Option (Coins × F) := if ch.party then some (s.coins, δ) else none
/-- The values that the last opening returned: the test bits, the 21 sums and t~. -/
def opened (y : Landed) : F × (Fin 21 → Fp) × Vec 6 Fp :=
  let v := y.values P 0
  if s.gen then (coords.symm (chunk 3 v 0), chunk 21 (v.drop 3) 0, tildeOf (chunk 1536 (v.drop 24) 0)) else (0, chunk 21 v 0, 0)
/-- The rounds that keep the channel and send on. -/
def next : Except Abort (Round × Making ε ω) :=
  let g := weightsOf O ch.sid
  match s.phase with
  | .nonces => if ch.party then do
      let c := (← s.coins.derive O ch.sid).erase .dither
      let mine ← encapsulate O K ch c ((s.old.map (·.1)).getD s.new) s.new
      let (p, d) ← s.prep.upload O E ch c (if s.gen then 4 else 3)
      pure (s.opening E ch 1 (s.gap ++ d ++ [mine.flatMap (·.1)]), { s with coins := c, prep := p, phase := .upload mine })
    else pure (s.opening E ch 1 [], { s with phase := .upload [] })
  | .key => if ch.party then do
      let (p, d) ← s.prep.multiply O E ch s.coins l
      let x ← if s.gen then addDealt O ch s.points (l.tail 1) else pure s.points
      pure (s.opening E ch 3 ((if s.gen then p.rnds.getD 3 [] else []) :: d), { s with prep := p, points := x, phase := .products })
    else pure (s.opening E ch 3 [], { s with phase := .products })
  | .dealTest next => do testDegree l s.new.T; s.proceed O E ch l (next (l.values P 0 ++ l.values P 2))
  | .program next => s.proceed O E ch l (next (l.values P 0))
  | .final r x w => s.final O E ch l (r + 1) x w
  | .convert x => pure (reveal O ch [toAll 12] (List.ofFn (ungroup (m := 12) (x.1.seed .seed))),
      { s with phase := .seed x (sumsOf s.gen (l.values P 0)) })
  | .seedCommit x u sd k => pure (k.open ⟨[], []⟩, { s with phase := .seedOpen x u sd k l })
  | .seedOpen x u sd k commits => do
    k.settle O ch.sid commits l
    let v := x.1.opened s.gen (g sd) (expand sd.rho) .opened
    let sums := List.ofFn (ungroup (m := 21) (v.1 + if ch.party ∧ ch.place = 0 then fun ι : Fin 7 => group (shift (g sd) u.D u.db) ι else 0))
    let s := { s with phase := .claims x u sd }
    if s.gen then
      let y := List.ofFn (coords v.2.1) ++ sums ++
        List.ofFn (ungroup (m := 1536) fun r : Fin (256 * 2) => v.2.2 (finProdFinEquiv.symm r))
      let r := reveal O ch [toAll y.length] y
      pure (⟨r.fields ++ [listedQ .signers], r.data ++ [packMod (List.ofFn (listing (g sd) (wideOf s.points.2)))]⟩, s)
    else pure (reveal O ch [toAll 21, echo "weights" [] .signers .new] sums, s)
  | .claims x u sd => do
    let (b, Xi, t) := s.opened l
    let (k, r) ← Checking.start O ch (if s.gen then "key-commit" else "convert-commit") (if s.gen then "key-open" else "convert-open")
      (s.mine ch (x.1.openedCheck s.gen (g sd) (expand sd.rho) (Xi - shift (g sd) u.D u.db) b t))
    pure (r, { s with coins := s.coins.erase .check, phase := .claimsCommit x u sd l k })
  | .claimsCommit x u sd y k =>
    pure (k.open (if s.gen then ⟨[], []⟩ else ⟨[listedQ .new], [[]]⟩), { s with phase := .claimsOpen x u sd y k l })
  | _ => .error .OutOfTurn
/-- Round 2: the pair keys, the dealt points and the engine's key step. -/
def keys (mine : List (Bytes × Bytes)) : Except Abort (Next × Chan × Making ε ω) := do
  let s := { s with prep := { s.prep with listed := some (l, if s.gen then 0 else 1) }, fourth := some (l, 0), phase := .key }
  if ch.party then
    let ch ← setKeys O K ch s.kem s.ctx mine (l.tail (if s.gen then 1 else 2))
    let wide := wideMasks O (← s.coins.stream O .early "wide" 0 [])
    let (y, own) ← dealOut O ch s.coins s.dst s.new (R.masks s.prep.fresh (ch.place = 0)) wide
    let (p, d) ← s.prep.key O E ch s.coins l (if s.gen then 1 else 2)
    pure (.round (s.opening E ch 2 (d ++ [y])), ch, { s with prep := p, points := own, wide := wide })
  else pure (.round (s.opening E ch 2 []), ch, s)
/-- After the last check: C6, C10 and C11, and then the stored share or the handed seed. -/
def close (x : KeyKept) (u : Sums) (sd : LateSeed) (y : Landed) (k : Checking) (commits : Landed) :
    Except Abort (Next × Chan × Making ε ω) := do
  k.settle O ch.sid commits l
  let (b, Xi, t) := s.opened y; let g := weightsOf O ch.sid sd; let dq := dqOf u.D u.a
  if s.gen then
    check .KeyRefused (Accepted b t)
    check .DegreeModQ (Conforms s.new.model g Xi dq (listsOf (y.listed q 1)))
    let G : Group := ⟨s.new.hash O, ch.dg, sd.rho, expand sd.rho, reduceQ t, s.prep.seed⟩
    let z : Share := ⟨G, s.new, ch.parties.index ch.place, authOf (List.ofFn s.points.1) + x.2,
      (wideOf s.points.2).1 + modq dq, storedKeys O ch .signers⟩
    pure (.store (if ch.party then z.write O else []) (stored .signers), ch,
      { s with phase := .stored G (if ch.party then some z else none) })
  else
    check .DegreeModQ (Conforms s.new.model g Xi dq (listsOf (l.listed q 1)))
    let r : Round := ⟨[handed], [s.prep.seed]⟩
    pure (if ch.party then .last r else .round r, ch, { s with phase := .handed })
def step : Except Abort (Next × Chan × Making ε ω) := match s.phase with
  | .upload mine => s.keys O K E R ch l mine
  | .products => do
    let (k, i) ← due s.fourth
    let t ← toss O ch.sid k i (if s.gen then 3 else 0) l 0 4
    let p ← s.prep.takeProducts E ch l 1
    let (x, next) ← R.run (if ch.party then some (p.fresh, p.products, decide (ch.place = 0)) else none) (l.values P 1) t
    let ch := ch.tossed O (← dealWeights O t)
    let listed ← if ch.party ∧ s.gen then testValues O t s.points else pure []
    pure (.round (testRound (Prep.pending O ch x) s.dst listed), ch, { s with prep := { p with products := [] }, phase := .dealTest next })
  | .seed x u => do
    let sd := chunk 12 (l.values P 0) 0; let ch := ch.bind O (weightsOf O ch.sid sd)
    let (k, r) ← Checking.start O ch "seed-commit" "seed-open" (s.mine ch (x.1.seedCheck s.gen sd u.D))
    pure (.round r, ch, { s with phase := .seedCommit x u sd k })
  | .claimsOpen x u sd y k commits => s.close O expand ch l x u sd y k commits
  | .handed => do
    let (_, G, _) ← due s.old
    let G := { G with committee := s.new.hash O, title := ch.dg, seed := s.prep.seed }
    pure (.round (stored .new), ch, { s with phase := .stored G none })
  | .stored .. => pure (.done, ch, s)
  | _ => do let (r, s) ← s.next O expand K E ch l; pure (.round r, ch, s)
end Making
/-- Key generation and the old side of a resharing. A party of key generation ends with its share, and the coordinator with
the public part. An old signer ends with its last message. -/
def making : Session (Making ε ω) Share Group where
  step ch s l := s.step O expand K E R ch l
  handOut ch _ := E.handOut ch.parties.signers.length
  atParty s := match s.phase with | .stored _ z => due z | _ => .error .OutOfTurn
  atCoordinator s := match s.phase with | .stored G _ => .ok G | _ => .error .OutOfTurn

/-! ## The new parties of a resharing -/
inductive JoinPhase
  | nonces | upload (mine : List (Bytes × Bytes)) (rnd : Bytes) | key (commits : Landed) (rnd : Bytes) | products (commits : Landed)
  | dealTest | program | final (r : ℕ) | load | seed (u : Sums) | seedCommit (u : Sums) (g : Weights) | seedOpen (u : Sums) (g : Weights)
  | sums (u : Sums) (g : Weights) | sumsCommit (u : Sums) (g : Weights) (Xi : Fin 21 → Fp) | sumsOpen (u : Sums) (g : Weights) (Xi : Fin 21 → Fp)
  | handed (u : Sums) | stored (z : Share)
structure Joining where (old new : Com) (group : Group) (ctx kem : Bytes) (coins : Coins) (points : Points) (phase : JoinPhase)
/-- A new party encapsulates, draws its piece of toss 4, takes its points, lists its test values and stores its share. -/
def joining : Session Joining Share Unit where
  step ch s l :=
    let n := ch.parties.signers.length
    let go (fs : List Field) (d : List Bytes) (p : JoinPhase) := (Next.round (withFirst fs d), ch, { s with phase := p })
    match s.phase with
    | .nonces => do
      let c ← s.coins.derive O ch.sid
      let mine ← encapsulate O K ch c s.old s.new
      let (y, rnds) ← tossing O ch c [4]
      let r := withFirst (keyFields E false n 1) [y]
      pure (.round ⟨r.fields, r.data.dropLast ++ [mine.flatMap (·.1)]⟩, ch,
        { s with coins := { c with key := fun _ => none }, phase := .upload mine (rnds.headD []) })
    | .upload mine rnd => do
      pure (.round (withFirst (keyFields E false n 2) []), ← setKeys O K ch s.kem s.ctx mine (l.tail 2), { s with phase := .key l rnd })
    | .key commits rnd => do
      pure (.round (withFirst (keyFields E false n 3) [rnd]), ch,
        { s with points := ← addDealt O ch s.points (l.tail 1), phase := .products commits })
    | .products commits => do
      let t ← toss O ch.sid commits 0 0 l 0 4
      let ch := ch.tossed O (← dealWeights O t)
      pure (.round (withFirst (dealFields .new 0) [[], ← testValues O t s.points]), ch, { s with phase := .dealTest })
    | .dealTest => do testDegree l s.new.T; pure (go [.values 0] [] .program)
    | .program => pure (go (Prep.checkFields E n 0) [] (.final 0))
    | .final r => pure (if r = 4 then go [toAll 7196] [] .load else go (Prep.checkFields E n (r + 1)) [] (.final (r + 1)))
    | .load => pure (go [toAll 12] [] (.seed (sumsOf false (l.values P 0))))
    | .seed u =>
      let g := weightsOf O ch.sid (chunk 12 (l.values P 0) 0)
      pure (.round (withFirst [echo "seed-commit" [.bytes 81] .signers .signers] []), ch.bind O g, { s with phase := .seedCommit u g })
    | .seedCommit u g => pure (go [echo "seed-open" [.bytes 64] .signers .signers] [] (.seedOpen u g))
    | .seedOpen u g => pure (go [toAll 21, echo "weights" [] .signers .new] [] (.sums u g))
    | .sums u g => pure (go [echo "convert-commit" [.bytes 81] .signers .signers] [] (.sumsCommit u g (chunk 21 (l.values P 0) 0)))
    | .sumsCommit u g Xi => pure (go [echo "convert-open" [.bytes 64] .signers .signers, listedQ .new]
        [[], packMod (List.ofFn (listing g (wideOf s.points.2)))] (.sumsOpen u g Xi))
    | .sumsOpen u g Xi => do
      check .DegreeModQ (Conforms s.new.model g Xi (dqOf u.D u.a) (listsOf (l.listed q 1)))
      pure (go [handed] [] (.handed u))
    | .handed u => do
      check .Echo (∀ j < n, l.entry 0 j = l.entry 0 0)
      let z : Share := ⟨{ s.group with committee := s.new.hash O, title := ch.dg, seed := l.entry 0 0 }, s.new,
        ch.parties.index ch.place, authOf (List.ofFn s.points.1) + u.D, (wideOf s.points.2).1 + modq (dqOf u.D u.a),
        storedKeys O ch .new⟩
      pure (.store (z.write O) (stored .new), ch, { s with phase := .stored z })
    | .stored _ => pure (.done, ch, s)
  handOut _ _ _ := []
  atParty s := match s.phase with | .stored z => .ok z | _ => .error .OutOfTurn
  atCoordinator _ := .error .OutOfTurn

/-! ## The starts -/
def Making.fresh (old : Option (Com × Group × Auth)) (new : Com) (ctx kem : Bytes) (c : Coins) : Making ε ω :=
  ⟨old, new, ctx, kem, c, .start, none, 0, 0, .nonces⟩
def Com.job (c : Com) : Job := ⟨1, 0, c.hash O, c.indices, [], []⟩
def noKey (_ : ℕ) : Bytes := List.replicate 32 0
def keygenParty (ready : Job → Prop) (id : Identity) (com : Com) (y fresh : Bytes) : Except Abort (Party (Making ε ω) × Bytes) := do
  check .Task (com.order = le 8 0)
  let j := com.job O; let c : Coins := ⟨id.hk, fresh, fun _ => none⟩
  check .Task (encode j.parts = y)
  let ch := j.channel 0 (← com.place id.pub) noKey true none
  check .Task (ready j)
  begin O ch (.fresh none com (com.hash O) id.kem c) ⟨nonces .signers, [← c.nonce O j.parts]⟩
def keygenCoordinator (com : Com) : Except Abort (Coordinator (Making ε ω) × Bytes) := do
  check .Task (com.order = le 8 0)
  pure (opens ((com.job O).channel 0 0 noKey false none) (.fresh none com (com.hash O) [] .empty) (nonces .signers), encode (com.job O).parts)
/-- C1: the task that moves the key g from the signers S of the old committee to the new one. -/
def moving (old : Com) (g : Group) (S : List ℕ) (new : Com) : Except Abort Job := do
  check .Task (g.committee = old.hash O ∧ old.Quorum S ∧ old.Serves S.length ∧ old.set = new.set ∧ new.Follows old)
  pure ⟨3, 0, g.committee, S, g.title, [new.hash O, g.keyHash O]⟩
def admitMove (old : Com) (g : Group) (new : Com) (y : Bytes) : Except Abort Job := do
  let j ← moving O old g (← Job.admit y).signers new
  check .Task (encode j.parts = y); pure j
def reshareParty (ready : Job → Prop) (id : Identity) (s : Share) (new : Com) (y fresh : Bytes) : Except Abort (Party (Making ε ω) × Bytes) := do
  let j ← admitMove O s.com s.group new y; let c : Coins := ⟨id.hk, fresh, fun _ => none⟩
  check .Task ((← s.com.place id.pub) + 1 = s.index)
  let ch := j.channel new.N (← j.place s.index) (s.keyFor j.signers) true s.group.seed
  check .Task (ready j)
  begin O ch (.fresh (s.com, s.group, s.sh) new (O.digest "task" j.parts) id.kem c) ⟨nonces .all, [← c.nonce O j.parts]⟩
def reshareCoordinator (old : Com) (g : Group) (S : List ℕ) (new : Com) : Except Abort (Coordinator (Making ε ω) × Bytes) := do
  let j ← moving O old g S new
  pure (opens (j.channel new.N 0 noKey false g.seed) (.fresh (some (old, g, 0)) new (O.digest "task" j.parts) [] .empty) (nonces .all),
    encode j.parts)
def joinParty (id : Identity) (old : Com) (g : Group) (new : Com) (y fresh : Bytes) : Except Abort (Party Joining × Bytes) := do
  let j ← admitMove O old g new y; let c : Coins := ⟨id.hk, fresh, fun _ => none⟩
  let ch := j.channel new.N (j.signers.length + (← new.place id.pub)) noKey true g.seed
  begin O ch ⟨old, new, g, O.digest "task" j.parts, id.kem, c, 0, .nonces⟩ ⟨nonces .all, [← c.nonce O j.parts]⟩
end Refine.MoulinUnaided.Wire
