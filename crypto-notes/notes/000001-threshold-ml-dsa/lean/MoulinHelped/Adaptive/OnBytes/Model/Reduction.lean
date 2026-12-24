import MoulinHelped.Adaptive.OnBytes.Model.Game
/-! # The two reductions: to ML-KEM, and to the game with falls over ideal channels

The solver against ML-KEM guesses an ordered pair of hosts, takes the key of the second and all encapsulations of the pair from the challenger, reads
private tables under each secret whose two ends stand, and stops when either host falls. It reports whether a call met a secret of the pair.

The relay answers for the safe. It draws the ML-KEM keys and runs ML-KEM itself. It hides each seed, each call of the source, and each pair key and run key that
a party makes while the host of its peer stands. A hidden secret has a number. It gets bytes when it is disclosed or when a holder falls,
and G and the PRF are then programmed to agree with the values that were used. -/
open Moulin
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β Q : Type} {R : Q → Type} (k : Kit G)

/-! ## The solver against ML-KEM -/
/-- Among the points l, some call met the secret of encapsulation n from the side: it read another point under the same secret on an input that holds
the ciphertext of n, or it read the table of n on an input that holds another ciphertext with the same secret. -/
def Ring.Met (s : Ring G) (l : List PairPoint) (n : ℕ) : Prop := ∃ c ∈ s.made[n]?, ∃ x ∈ l, c.ct ∈ tails x.2 ∧
  if x.1 = .inr n then ∃ n' ≠ n, ∃ c' ∈ s.made[n']?, c'.ct ∈ tails x.2 ∧ c'.key = c.key
  else x.1.elim id (s.made[·]?.elim [] (·.key)) = c.key
/-- The code of the solver, which calls the challenger and its own tables. -/
abbrev Sk := Prog (ManyKeys.Ask Unit ⊕ PairPoint) (Two ManyKeys.Ask.Reply fun _ => Stream)
/-- Passes calls on, and logs the points that are read. -/
def logPoints : (y : ManyKeys.Ask Unit ⊕ PairPoint) → List PairPoint → Sk (Two ManyKeys.Ask.Reply (fun _ => Stream) y × List PairPoint)
  | .inl y, l => .ask (.inl y) fun r => .ret (r, l) | .inr y, l => .ask (.inr y) fun r => .ret (r, y :: l)
/-- An answer that says nothing. -/
def RingCall.idle : (x : RingCall G) → x.Reply | enc .. => none | fall _ => (0, fun _ => []) | ask .. | mine .. | theirs .. => 0
/-- The solver for the pair p, in IND-CCA2 with one key and at most r challenges. Its state holds the challenge key, the log of points, and whether it
has stopped. -/
def toKem (p : Party G × Party G) : Layer (Party G → Bytes) (RingCall.Reply (G := G)) Bool (Unit → Bytes) (ManyKeys.Ask.Reply (ι := Unit)) Bool where
  σ := Ring G × Bytes × List PairPoint × Bool
  Z := PairPoint
  V _ := Stream
  ν _ := unif _
  first y := (fun x => (update x.1 p.2 (y ()), x.2, y (), [], false)) <$> Ring.first k
  host x := fun (s, y, l, stop) => if stop ∨ x = .fall p.1 ∨ x = .fall p.2 then pure (x.idle, s, y, l, true) else
    (fun r => (r.1.1, r.1.2, y, r.2, false)) <$> (s.step k true (fun z => (.ask (.inr z) .ret : Sk Stream))
      (fun g h c => if (g, h) = p then .ask (.inl (.enc ())) fun r => .ret (r.elim ([], [], []) fun r => (r.1, List.ofFn r.2, []))
        else Ring.encaps k (if h = p.2 then y else (k.K.gen (s.seeds h)).1) c)
      (fun h ct => if h = p.2 then .ask (.inl (.dec () ct)) fun r => .ret (List.ofFn (r.getD 0)) else pure (s.decaps k h ct)) x).serve logPoints l
  last _ s := pure (decide ((s.1.made.map (·.ct)).Nodup ∧ ∃ n, (∃ c ∈ s.1.made[n]?, (c.sender, c.host) = p) ∧ s.1.Met s.2.2.1 n))

/-! ## The safe of the reduction to ideal channels -/
/-- A point under a hidden secret: its kind (0 a KEM secret, 1 a pair key, 2 a name, 3 a call of the source), its number, the label and the input. -/
abbrev Place := Fin 4 × ℕ × Bytes × Bytes
/-- The oracles of the reduction: the public table, private cells, and streams conditioned on a given dither or on given wide masks. -/
inductive Cell | pub (f : Fun) | own (x : Place) | dither (y : ℕ × Bytes) (r : Row) (d : Pair) | wide (c : ℕ) (v : Vals)
/-- An answer of a public function, a stream, the eight streams of a dither or the four of the wide masks. -/
abbrev Cell.Ans : Cell → Type | pub f => f.Ans | own _ => Stream | dither .. => Fin 8 → Stream | wide .. => Fin 4 → Stream
/-- Uniform answers, and for a dither or wide masks uniform streams among those that give them. -/
def Cell.law : (c : Cell) → PMF c.Ans
  | pub f => f.law | own _ => unif _
  | dither _ r d => given (unif (Fin 8 → Stream)) fun s => ditherOf r (nth s) = d
  | wide _ v => given (unif (Fin 4 → Stream)) fun s => MoulinHelped.wideOf s = v
/-- What is fixed of a point: its draws below m, the dither or the wide masks of its seed, or its first bytes. -/
inductive Stated | draws (m : ℕ) (v : Drawn) | dither (y : ℕ × Bytes) (r : Row) (d : Pair) | wide (c : ℕ) (v : Vals) | head (b : Bytes)
/-- The points under name number c that read stated streams, each with what is stated and its place among the streams of a sampler. -/
def Disclosure.points (c : ℕ) : Disclosure → List (Place × Stated × ℕ)
  | .draws x v => x.input.toList.map fun y => ((2, c, label y.1, encode y.2), .draws (modulus x.2.1) v, 0)
  | .dither y r d => (List.range 8).map fun j => ((2, c, label "dither", encode (y ++ [le 2 j])), .dither (c, encode y) r d, j)
  | .wide v => (List.range 4).map fun j => ((2, c, label "draw", encode [text "wide", le 2 j]), .wide c v, j)
/-- The exclusive or of two strings. -/
def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b
/-- The safe of the reduction. cts lists the encapsulations between standing hosts with their receivers, and caps their senders and secrets. A hidden
pair key has the number of the encapsulation that its first holder sent. edges holds the two inputs of such a key, and halves the value at the second.
shownKems and shownPairs list the encapsulations with a fallen end and their pair keys. -/
structure HiddenStore (G : Setup) where
  (seeds : Party G → Dig) (cts caps : List (Party G × Bytes) := []) (kems pairs names : List (ℕ ⊕ Bytes) := [])
  (edges : List ((ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) := []) (halves : List (ℕ × Bytes) := []) (made : List ((ℕ × Bytes) × ℕ) := [])
  (tagged : List (ℕ × Bytes) := []) (disclosed : List (ℕ × Bytes) := []) (fixed : List (Place × Stated × ℕ) := [])
  (pairsOf namesOf : List (Option (Party G)) := []) (down : List (Party G) := []) (shownKems : List ℕ := []) (shownPairs : List (ℕ × Bytes) := [])
  (hedge : Bytes × ℕ := ([], 0)) (owner : Option (Party G) := none) (pos : ℕ := 2 ^ 25) (sources : List (Source G) := [])
  (opened : List (Bytes × ℕ) := [])
/-- The code of the reduction's safe. -/
abbrev Sh := Prog Cell Cell.Ans
namespace HiddenStore
variable (s : HiddenStore G)
/-- The stream at a private point, made to agree with what is stated of it. -/
def own (x : Place) : Sh Stream := match s.fixed.lookup x with
  | some (.draws m v, _) => (·.fill m v) <$> call (Cell.own x) | some (.dither y r d, j) => (nth · j) <$> call (Cell.dither y r d)
  | some (.wide c v, j) => (nth · j) <$> call (Cell.wide c v) | some (.head b, _) => (headed · b) <$> call (Cell.own x)
  | none => call (Cell.own x)
/-- The secret of encapsulation c. -/
def secret (c : ℕ) : Bytes := s.caps[c]?.elim [] (·.2)
/-- The shown encapsulation whose table a call of the PRF under this key reads. -/
def kemOf (key y : Bytes) : Option ℕ := s.shownKems.find? fun c => ∃ x ∈ s.cts[c]?, s.secret c = key ∧ x.2 ∈ tails y
/-- A public call. Under a secret that is shown it reads that secret's cells. G under the label audit reads no name. -/
def ask : (f : Fun) → Sh f.Ans
  | .g w y => match s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
    | some x => s.own (3, x.2, w, y.drop (encode [x.1]).length)
    | none => match s.disclosed.find? fun p => w ≠ label "audit" ∧ encode [p.2] <+: y with
      | some x => s.own (2, x.1, w, y.drop (encode [x.2]).length) | none => call (Cell.pub (.g w y))
  | .prf key w y => match (if w = label "pair" then (s.kemOf key y).map (0, ·) else (s.shownPairs.find? (·.2 = key)).map (1, ·.1)) with
    | some x => s.own (x.1, x.2, w, y) | none => call (Cell.pub (.prf key w y))
  | f => call (Cell.pub f)
/-- The PRF under a pair key (kind 1), or the raw stream under a name (kind 2): a private cell for a number, and a public call for bytes. -/
def prfAt (kind : Fin 4) (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Sh Stream :=
  e.elim (fun c => call (Cell.own (kind, c, label w, encode y))) fun b => s.ask (.prf b (label w) (encode y))
/-- The PRF under a KEM secret: a private cell while both ends stand, and else a public call. -/
def kemAt (e : ℕ ⊕ Bytes) (y : List Bytes) : Sh Stream := e.elim (fun c => if c ∈ s.shownKems then s.ask (.prf (s.secret c) (label "pair") (encode y))
  else call (Cell.own (0, c, label "pair", encode y))) fun b => s.ask (.prf b (label "pair") (encode y))
/-- G under a name: a private cell for a number, and a public call for bytes. -/
def gAt (e : ℕ ⊕ Bytes) (w : String) (y : List Bytes) : Sh Stream :=
  e.elim (fun c => s.own (2, c, label w, encode y)) fun b => s.ask (.g (label w) (encode (b :: y)))
/-- Decaps at host h: the number of an encapsulation if Encaps made the ciphertext, and else the bytes of the secret. -/
def dec (h : Party G) (ct : Bytes) : ℕ ⊕ Bytes :=
  (s.cts.idxOf? (h, ct)).elim (.inr (List.ofFn (k.K.dec (k.K.gen (s.seeds h)).2 ct))) .inl
/-- All draws of a stream in one modulus. -/
def drawn (h : Bool) (u : Sh Stream) : Sh (Drawn × HiddenStore G) := (fun u => (fun i => u.draw (modulus h) i, s)) <$> u
/-- The secret above the point x is shown. -/
def Shown (x : Place) : Prop := x.1 = 2 ∧ x.2.1 ∈ s.disclosed.map (·.1) ∨ x.1 = 1 ∧ x.2.1 ∈ s.shownPairs.map (·.1)
/-- The draws at x: those stated, or those of its stream if its secret is shown, or else uniform ones. -/
def draws (x : Place) (h : Bool) : Sh (Drawn × HiddenStore G) := match s.fixed.lookup x with
  | some (.draws _ v, _) => pure (v, s)
  | _ => if s.Shown x then s.drawn h (s.own x)
    else (fun v => (v, { s with fixed := s.fixed ++ [(x, .draws (modulus h) v, 0)] })) <$> sample (MoulinHelped.HiddenStore.flat h)
/-- A new call of the source. -/
def source : HiddenStore G := { s with hedge := (s.hedge.1, s.hedge.2 + 1), pos := 0, sources := s.sources ++ [⟨s.owner, s.hedge, none, []⟩] }
/-- Notes that the next n bytes of the source's stream stand for the item x. -/
def note (n : ℕ) (x : ℕ ⊕ Bytes) : HiddenStore G := let s := if 2 ^ 25 < s.pos + n then s.source else s
  { s with pos := s.pos + n, sources := s.sources.modify (s.sources.length - 1) fun y => { y with items := y.items ++ [x] } }
/-- Host g may encapsulate to the key of host h. -/
def May (g h : Party G) : Prop :=
  (g, h) ∈ k.pairs ∧ k.host h = h ∧ g ∉ s.down ∧ h ∉ s.down ∧ (s.caps.zip s.cts).countP (fun c => c.1.1 = g ∧ c.2.1 = h) < k.r
/-- The number of the KEM secret at place n, while both its ends stand. -/
def hiddenKem (n : ℕ) : Option ℕ := (s.kems.getD n (.inr [])).getLeft?.filter (· ∉ s.shownKems)
/-- Name number c gets bytes, unless it has them. -/
def name (s : HiddenStore G) (c : ℕ) : Prog Q R (HiddenStore G) := if c ∈ s.disclosed.map (·.1) then pure s
  else (fun x => { s with disclosed := s.disclosed ++ [(c, x)] }) <$> fresh 64
/-- The bytes of a name. -/
def nameBytes (e : ℕ ⊕ Bytes) : Bytes := e.elim (fun c => (s.disclosed.lookup c).getD []) id
/-- The pair key of the edge e is shown with the bytes b, and the stream at its first input starts with b less the second half. -/
def showPair (e : (ℕ × Bytes) × (ℕ ⊕ Bytes) × Bytes) (b : Bytes) : HiddenStore G := { s with
  shownPairs := s.shownPairs ++ [(e.1.1, b)]
  fixed := s.fixed ++ [((0, e.1.1, label "pair", e.1.2), .head (xorBytes b ((s.halves.lookup e.1.1).getD [])), 0)] }
/-- Call number n of the source gets the bytes c, and its stream starts with b. -/
def showSource (n : ℕ) (x : Source G) (c b : Bytes) : HiddenStore G := { s with
  sources := s.sources.set n { x with coin := some c }, opened := s.opened ++ [(c, n)]
  fixed := s.fixed ++ [((3, n, label "source", encode x.rest), .head b, 0)] }
/-- The encapsulations that the fall of h shows. -/
def falling (h : Party G) : List ℕ := (List.range s.cts.length).filter fun c => c ∉ s.shownKems ∧ ((∃ x ∈ s.caps[c]?, x.1 = h) ∨ ∃ x ∈ s.cts[c]?, x.1 = h)
/-- The calls of the source by h that have no bytes yet. -/
def unopened (h : Party G) : List (Source G × ℕ) := s.sources.zipIdx.filter fun x => x.1.owner = some h ∧ x.1.coin = none
/-- The names that the fall of h shows: the run keys under the pair keys that it shows, and the host's own run keys and seeds. -/
def naming (h : Party G) : List ℕ := (s.made.filter (·.1.1 ∈ s.falling h)).map (·.2) ++
  ((s.unopened h).flatMap (·.1.items) ++ ownedBy s.names s.namesOf h).filterMap (·.getLeft?)
/-- What the caller states at a fall, at the points under hidden names and pair keys. -/
def stated (set : List (ℕ × Disclosure)) (pads : List Pad) : List (Place × Stated × ℕ) :=
  set.flatMap (fun x => (s.names.getD x.1 (.inr [])).getLeft?.elim [] x.2.points) ++ (pads.filter (!·.2.2.2.2)).flatMap fun (n, y, h, v, _) =>
    (s.pairs.getD n (.inr [])).getLeft?.toList.map fun c =>
      ((((1 : Fin 4), c, label "pad", encode (y ++ [le 8 (modulus h)])), Stated.draws (modulus h) v, 0) : Place × Stated × ℕ)
/-- The pads whose draws the caller moves at a fall. -/
def shifted (pads : List Pad) : List (Place × Stated × ℕ) := (pads.filter (·.2.2.2.2)).filterMap fun (n, y, h, v, _) =>
  (s.pairs.getD n (.inr [])).getLeft?.bind fun c => let x : Place := (1, c, label "pad", encode (y ++ [le 8 (modulus h)]))
    match s.fixed.lookup x with
    | some (.draws m u, _) => some (x, .draws m fun i => (u i + v i) % m, 0) | _ => none
/-- The secrets of host h, with the bytes of its names. -/
def leak (h : Party G) (names : List Bytes) : Leak :=
  ⟨s.seeds h, coinsOf s.sources h, (ownedBy s.pairs s.pairsOf h).map (·.elim (fun c => (s.shownPairs.lookup c).getD []) id), names⟩
/-- The fall of host h. The pair keys of the encapsulations that it shows, the run keys under them, the host's seeds and the calls of its source get
uniform bytes, and the streams above them are made to start with these bytes. -/
def fall (h : Party G) (set : List (ℕ × Disclosure)) (pads : List Pad) : Prog Q R (Leak × HiddenStore G) := do
  let new := s.falling h; let runs := s.made.filter (·.1.1 ∈ new); let calls := s.unopened h; let names := s.naming h
  let s := { s with down := s.down ++ [h], shownKems := s.shownKems ++ new, fixed := s.shifted pads ++ s.fixed ++ s.stated set pads, pos := 2 ^ 25 }
  let s ← (s.edges.filter (·.1.1 ∈ new)).foldlM (fun s e => if e.1.1 ∈ s.shownPairs.map (·.1) then pure s else s.showPair e <$> fresh 64) s
  let s ← names.foldlM name s
  let s := { s with fixed := s.fixed ++ runs.map fun x => ((1, x.1.1, label "run", x.1.2), .head (s.nameBytes (.inl x.2)), 0) }
  let s ← calls.foldlM (fun s x => (s.showSource x.2 x.1 · (x.1.items.flatMap s.nameBytes)) <$> fresh 64) s
  pure (s.leak h ((ownedBy s.names s.namesOf h).map s.nameBytes), s)
/-- The answer of the reduction's safe to each call. -/
def answer : (x : SecretCall G) → Sh (x.Reply × HiddenStore G)
  | .ask f => (·, s) <$> s.ask f
  | .hash y => (List.ofFn ·, s) <$> call (Cell.pub (.hash y))
  | .hedge y n => pure ((), { s with hedge := (y, n) })
  | .source h => pure ((), source { s with owner := some h })
  | .nonce => (fun x => (x, s.note 64 (.inr x))) <$> fresh 64
  | .seed => pure (s.names.length, note { s with names := s.names ++ [.inl s.names.length], namesOf := s.namesOf ++ [s.owner] } 64 (.inl s.names.length))
  | .enc (.inr key) => (fun m => let y := k.K.enc key m
      (some (y.1, s.kems.length), note { s with kems := s.kems ++ [.inr (List.ofFn y.2)] } 32 (.inr (List.ofFn m)))) <$> sample (unif Coins)
  | .enc (.inl h) => s.owner.elim (pure (none, s)) fun g => (fun m : Coins => let y := k.K.enc (k.K.gen (s.seeds h)).1 m
      let r := if s.May k g h then (some (y.1, s.kems.length), { s with
        kems := s.kems ++ [.inl s.cts.length], cts := s.cts ++ [(h, y.1)], caps := s.caps ++ [(g, List.ofFn y.2)] }) else (none, s)
      (r.1, r.2.note 32 (.inr (List.ofFn m)))) <$> sample (unif Coins)
  | .pair h ct n x y => let b := s.dec k h ct; let s := { s with pairsOf := s.pairsOf ++ [some h] }
    (s.pairs.length, ·) <$> match s.hiddenKem n with
    | none => do let u ← s.kemAt (s.kems.getD n (.inr [])) x; let v ← s.kemAt b y; pure { s with pairs := s.pairs ++ [.inr (xor64 u v)] }
    | some a => if ∃ c, b = .inl c ∧ c ∉ s.shownKems ∧ ((c, encode y), .inl a, encode x) ∈ s.edges then pure { s with pairs := s.pairs ++ [b] }
      else (fun v => { s with pairs := s.pairs ++ [.inl a], edges := s.edges ++ [((a, encode x), b, encode y)], halves := s.halves ++ [(a, v.read 0 64)] }) <$>
        s.kemAt b y
  | .outside h ct y => (·.read 0 64, s) <$> s.kemAt (s.dec k h ct) y
  | .run n y => let s := { s with namesOf := s.namesOf ++ [s.pairsOf.getD n none] }
    (s.names.length, ·) <$> match s.pairs.getD n (.inr []) with
    | .inr b => (fun u => { s with names := s.names ++ [.inr (u.read 0 64)] }) <$> s.prfAt 1 (.inr b) "run" y
    | .inl c => if c ∈ s.shownPairs.map (·.1) then (fun u => { s with names := s.names ++ [.inr (u.read 0 64)] }) <$> s.own (1, c, label "run", encode y)
      else let e := (s.made.lookup (c, encode y)).getD s.names.length
        pure { s with names := s.names ++ [.inl e], made := s.made ++ [((c, encode y), e)] }
  | .tag n y => let e := s.pairs.getD n (.inr [])
    (·.read 0 32, { s with tagged := s.tagged ++ e.getLeft?.toList.map (·, encode y) }) <$> s.prfAt 1 e "echo" y
  | .check n y τ => let e := s.pairs.getD n (.inr [])
    if ∃ c, e = .inl c ∧ c ∉ s.shownPairs.map (·.1) ∧ (c, encode y) ∉ s.tagged then pure (false, s)
    else (fun u => (decide (τ = u.read 0 32), s)) <$> s.prfAt 1 e "echo" y
  | .commitHash n key y => (·.read 0 192, s) <$> s.gAt (s.names.getD n (.inr [])) (if key then "key" else "seed") y
  | .onlinePad n y h => let e := s.pairs.getD n (.inr []); let y := y ++ [le 8 (modulus h)]
    e.elim (fun c => s.draws (1, c, label "pad", encode y) h) fun _ => s.drawn h (s.prfAt 1 e "pad" y)
  | .draws n x => let e := s.names.getD n (.inr [])
    x.input.elim (pure (0, s)) fun y => e.elim (fun c => s.draws (2, c, label y.1, encode y.2) x.2.1) fun _ => s.drawn x.2.1 (s.gAt e y.1 y.2)
  | .dither n y r => let e := s.names.getD n (.inr [])
    if ∃ c, e = .inl c ∧ c ∉ s.disclosed.map (·.1) ∧ s.fixed.lookup (2, c, label "dither", encode (y ++ [le 2 0])) = none then
      (fun d => (d, { s with fixed := s.fixed ++ (Disclosure.dither y r d).points (e.getLeft?.getD 0) })) <$>
        sample ((unif (Fin 8 → Stream)).map fun v => ditherOf r (nth v))
    else (fun v => (ditherOf r (nth v), s)) <$> each 8 fun j => s.gAt e "dither" (y ++ [le 2 j])
  | .wide n => let e := s.names.getD n (.inr [])
    if ∃ c, e = .inl c ∧ c ∉ s.disclosed.map (·.1) ∧ s.fixed.lookup (2, c, label "draw", encode [text "wide", le 2 0]) = none then
      (fun v => (v, { s with fixed := s.fixed ++ (Disclosure.wide v).points (e.getLeft?.getD 0) })) <$>
        sample ((unif (Fin 4 → Stream)).map MoulinHelped.wideOf)
    else (MoulinHelped.wideOf ·, s) <$> each 4 fun j => s.gAt e "draw" [text "wide", le 2 j]
  | .disclose n l => match s.names.getD n (.inr []) with
    | .inr b => pure (b, s)
    | .inl c => (fun x => (x, { s with disclosed := s.disclosed ++ [(c, x)], fixed := s.fixed ++ l.flatMap (·.points c) })) <$>
      (s.disclosed.lookup c).elim (fresh 64) pure
  | .refused n (.inl x) => let e := s.names.getD n (.inr [])
    x.input.elim (pure ([], s)) fun y => (·.refused (modulus x.2.1), s) <$> e.elim (fun _ => s.prfAt 2 e y.1 y.2) fun _ => s.gAt e y.1 y.2
  | .refused n (.inr (y, h)) => (·.refused (modulus h), s) <$> s.prfAt 1 (s.pairs.getD n (.inr [])) "pad" (y ++ [le 8 (modulus h)])
  | .fall h set pads => s.fall h set pads
/-- Draws the host keys and publishes their public parts. -/
def first : Prog Q R ((Party G → Bytes) × HiddenStore G) := (fun x => (fun h => (k.K.gen (x h)).1, { seeds := x })) <$> sample (unif _)
end HiddenStore

/-! ## The relay -/
/-- The parties of the runs before and after the commit point, by the numbers of the runs. -/
abbrev Owners (G : Setup) := List (Party G) × List (Party G)
/-- What a fall over ideal channels shows, by the numbers of the runs. -/
def heldOf (o : Owners G) (j : Party G) (y : Shown G) : Held G :=
  let at' {β : Type} (l : List (Party G)) (v : List β) (e : ℕ) := if l[e]? = some j then v[(l.take e).count j]? else none
  { rows := y.rows, online := y.online, stored := y.stored, pads := y.pads, dither := fun e => (at' o.1 y.prep e).elim 0 (·.2)
    wide := fun e => (at' o.2 y.online e).elim 0 (·.2 .wideMask) }
/-- The code of the relay toward the game over ideal channels. -/
abbrev Up (G : Setup) := Prog (Act G) Act.Reply
/-- Passes a move on, and gives each new run to the party j that moved. -/
def passOn (x : Move G) (j : Option (Party G)) (o : Owners G) : Up G (x.Reply × Owners G) := .ask (.move x) fun y => j.elim (.ret (y, o)) fun j =>
  .ask (.move .look) fun a => .ask (.move (.online .look)) fun b =>
    .ret (y, o.1 ++ .replicate (a.2 - o.1.length) j, o.2 ++ .replicate (b.2.1.length - o.2.length) j)
/-- The moves of the steps as moves over ideal channels. -/
def StepCall.pass : (x : StepCall G) → Owners G → Up G (x.Reply × Owners G)
  | .move x, o => passOn x (match x with | .start j _ => some j | .reply c .. => o.1[c]? | .online (.sign c ..) | .online (.fastSign c ..) => o.2[c]? | _ => none) o
  | .reply c r p .., o => passOn (.reply c r p) o.1[c]? o
  | .next c r p, o => passOn (.online (.next c r p)) none o
  | .fastSign c ts msg x, o => passOn (.online (.fastSign c ts msg x)) o.2[c]? o
  | .fastNext c r x, o => passOn (.online (.fastNext c r x)) none o
  | .sends .., o => pure (false, o)
  | .fall j, o => .ask (.fall j) fun y => .ret (y.elim {} (heldOf o j), o)
/-- Below the ideal vault, moves and falls go to the game over ideal channels and all other calls to the safe of the reduction. -/
def relay (α : Type) : Layer (Party G → Bytes) (Beneath G) α Unit (Act.Reply (G := G)) α where
  σ := HiddenStore G × Owners G
  Z := Cell
  V := Cell.Ans
  ν := Cell.law
  first _ := (fun y => (y.1, y.2, [], [])) <$> HiddenStore.first k
  host
    | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> (x.pass s.2).via fun y => .ask (.inl y) .ret
    | .inr x, s => (fun r => (r.1, r.2, s.2)) <$> (s.1.answer k x).via fun y => .ask (.inr y) .ret
  last a _ := pure a
variable {k}
/-- The adversary of the game with falls over ideal channels that a byte adversary gives. -/
def reduced (A : ByteAdversary G α) : Attacker G α := ((wire k α).comp ((vault true _ α).comp (relay k α))).run A
end MoulinHelped.Adaptive.OnBytes
