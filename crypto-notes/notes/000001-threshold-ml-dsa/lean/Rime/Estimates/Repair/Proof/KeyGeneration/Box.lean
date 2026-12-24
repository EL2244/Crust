import Common.OracleGames.Proof.RelayComp
import Rime.Estimates.Proof.Dealt
import Rime.Estimates.Repair.Proof.Cover
import Rime.Model.Dealer
/-! # Suites 7 and 11: the box of secrets of one key generation

The box holds each secret that the proof hides in one key generation, and the signers of its key. A caller (upper of
KeyGeneration.Up) plays the protocol and names the runs of the parties by number. It marks one run of the honest party
h as the counted run. C' is the set that misses the hidden piece, and ld its dealer. The box hides the seeds of the
sets of cover C'. It gives their identifiers, and the keys of their pieces but for that of C'.

Level 0 computes all values from H and from a private table for each seed. Each later level is one step of the proof.
From level 1 run values and the boxes of certifications are fresh, from 2 the values drawn from run values, from 3
those of dealers, from 4 the keys of ciphertexts between honest parties (IND-CCA), from 5 the hashes of these keys and
the coin of h, and from 6 the private messages between honest parties. Level 7 is level 6. H at inputs with hidden
seeds is fresh from level 8, the hidden images of ld from 9, and F under the hidden keys from 10 (PRF). From level 11
ρ, sid and A are planted, from 12 the pads of images follow from their digests, and at 13 early guesses and repeated
nonces win no more. -/
open Common
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
/-- The calls of H that hold a party's seed, with the seed left out: the seed of the identity key (host), a run value, and
the mac and the pad of the party's box in a certification. -/
inductive SeedUse | host | run (V : Dig) (r : Key) | mac (gid : Dig) (i : ℕ) (secret : Bytes) | box (mac : Dig)
def SeedUse.pt (G : Setting) (seed : Key) : SeedUse → Point G
  | host => .identity seed | run V r => .run seed V r | mac gid i x => .mac seed gid i x | box m => .box seed m
/-- The type of the answer to each such call. -/
abbrev SeedUse.Ans (G : Setting) : SeedUse → Type | host => Key | run .. | mac .. => Dig | box _ => B (32 * G.width)
/-- Three kinds of input of H that hold seeds of pieces, with these seeds left out: the digest of what i deals to j, the
key of a piece with the identifier of its seed, and the key of a party or a pair. -/
inductive Stem (G : Setting)
  | dealt (pid : Dig) (i j : Party G) | piece (sid : Dig) (C : PieceSet G) | key (sid : Dig) (pair : Finset (Party G))
/-- The sets whose seeds the input holds, in order. -/
def Stem.places : Stem G → List (PieceSet G)
  | dealt _ i j => sent i j | piece _ C => [C] | key _ a => (pieceSets G).filter fun C => ∀ i ∈ a, i ∉ C.1
/-- The type of the answer at each such input. -/
abbrev Stem.Ans : Stem G → Type | dealt .. => Dig | piece .. => Key × Dig | key .. => Key
/-- Each such answer is uniform. -/
def Stem.law : (x : Stem G) → PMF x.Ans | dealt .. | piece .. | key .. => unif _
/-- The private tables of the box. hid stands for an input of H with numbers of runs in place of hidden seeds, and own and
both stand for F under the key of an honest party or pair. -/
inductive Cell (G : Setting)
  | seed (i : Party G) (x : SeedUse) | draw (m : ℕ) (V : Dig) (x : DrawName G) | deal (m : ℕ) (x : Deal G) | kem (m : ℕ)
  | enc (a j : Party G) | si | coin
  | pair (a j : Party G) (V : Dig) (i : ℕ) (ct : G.W.kem.CT) | coinDig (pid : Dig) | rho (V : Dig) (coins : Party G → Key)
  | hid (st : Stem G) (x : List (Key ⊕ ℕ)) | own (a : Party G) (u : Use) | both (a j : Party G) (u : Use)
  | toss (coins : Party G → Key) (ds : Party G → Coin) | pad (V : Dig) (j : Party G) (di : Dig)
  | image (V : Dig) (j : Party G) | sigma (m : ℕ) | key (a j : Party G)
/-- The type of the value in each cell. -/
abbrev Cell.Ans : Cell G → Type
  | seed _ x => x.Ans G | draw _ _ x => x.Ans | deal _ x => x.Ans | own _ u => u.Ans | both _ _ u => u.Ans | hid st _ => st.Ans
  | kem _ | pair .. | sigma _ => Dig | coinDig _ => Coin
  | enc .. | coin | key .. => Key
  | si => Seed | rho .. | toss .. => Key × Dig | pad _ j _ => Fin (dealtBy j).length → Wide
  | image _ j => Dig × (Fin (dealtBy j).length → Wide)
/-- The answer to each use of a party's seed is uniform. -/
def SeedUse.law (G : Setting) : (x : SeedUse) → PMF (x.Ans G) | host | run .. | mac .. | box _ => unif _
/-- The law of each cell. A cell for a use of F has the law of that use under a random function, and every other cell is
uniform. -/
def Cell.law : (c : Cell G) → PMF c.Ans
  | seed _ x => x.law G | draw _ _ x => x.law | deal _ x => x.law | own _ u => u.law | both _ _ u => u.law | hid st _ => st.law
  | kem _ | pair .. | coinDig _ | enc .. | coin | si
  | rho .. | toss .. | pad .. | image .. | sigma _ | key .. => unif _
/-- The digest and the hidden images that each party lists in round 3, if it deals a piece. -/
abbrev Listing (G : Setting) := Party G → Option (Dig × List Wide)
/-- The calls of the box. pub is a call of a public oracle, and own is a use of a party's seed. Runs are named by number,
and star names the runs of the attacked key generation once. The calls from send on mean these runs when they name an
honest party. ident gives the identifier of a hidden seed, with the key of its piece unless the set is C'. -/
inductive Op (T : Signer G)
  | pub (z : Ora T) | own (i : Party G) (x : SeedUse) | make (m : ℕ) (i : Party G) (pid : Dig) (mine : Bool) | watch (k : Key)
  | draw (m : ℕ) (V : Dig) (x : DrawName G) | deal (m : ℕ) (x : Deal G) | dealt (m : ℕ) (j : Party G) (rest : List Key)
  | ek (m : ℕ) (V : Dig) | dec (m : ℕ) (ct : G.W.kem.CT) | coinDig | star (ms : Party G → ℕ)
  | toss (V : Dig) (coins : Party G → Key) (ds : Party G → Coin) | seen (coins : Party G → Key)
  | send (a j : Party G) (V : Dig) (rest : List Key) | take (j i : Party G) (V : Dig) (ct : G.W.kem.CT)
  | ident (C : PieceSet G) | tries
  | image (V : Dig) (ims : List (Vec 6 Fq)) | guessSi (x : Seed) | showSi (l : Listing G) | opened (si : Party G → Seed)
  | load (i : Party G) (E : PieceSet G → Pair) (k : Party G → Key) (seed : PieceSet G → Key)
  | close (i : Party G) (gid : Dig) (seed : PieceSet G → Key)
  | name (gid : Dig) (vs : Party G → Option G.W.identity.VK) | request (i : Party G) (link : ℕ × ℕ) (free : Bool) (x : T.Req)
  | quit
/-- The value that each call returns when the box accepts it. -/
abbrev Op.Value : Op T → Type
  | pub z => z.Ans | own _ x => x.Ans G | make .. => Key | draw _ _ x => x.Ans | deal _ x => x.Ans
  | dealt .. | take .. => Dig | ident _ => Key × Dig | coinDig => Coin | ek .. => G.W.kem.EK | dec .. | toss .. => Key
  | seen _ => Key × Dig × Mat | send .. => Parcel G × Dig | tries => Option (Fin 64)
  | image .. => Dig × List Wide | showSi _ => Seed | opened _ => PieceSet G → Vec 6 Fq | load .. => Bool | close .. => Box
  | request _ _ _ x => Option (T.Rep x) × List (Note G) | watch _ | star _ | guessSi _ | name .. | quit => Unit
/-- A call of an oracle is always answered. Any other call may be refused, and then returns none. -/
abbrev Op.Reply : Op T → Type | .pub z => z.Ans | x => Option x.Value
def Op.isOra : Op T → Bool | pub _ => true | _ => false
/-- The state of the box: the planted values, the runs made, the attacked key generation with what it sent, took, showed
and loaded, the group once it is named, the signers' links and log, and the flags lost and won. -/
structure Box' (T : Signer G) where
  (rho₀ : Key) (sid₀ : Dig) (A₀ : Mat) (pid : Option Dig) (roots : List Dig) (made : ℕ → Option (Party G × Key))
  (watched : List Key) (mine : Option ℕ) (past : List ℕ) (star : Option (Party G → ℕ)) (kem : ℕ → Option Dig)
  (toss : Option (Key × Dig × (Party G → Key) × (Party G → Coin))) (seen : Option ((Party G → Key) × Key × Dig × Mat))
  (sent : Party G → Party G → Option (G.W.kem.CT × Key × Dig)) (taken : List (Party G)) (seeds : List (PieceSet G × Key))
  (shown : List (ℕ × PieceSet G × Key))
  (piece : Option (Option (Fin 64 × Pair))) (image : Option (Dig × List (Vec 6 Fq) × Dig × List Wide))
  (si : Option Seed) (listed : Option (Listing G)) (img : Option (PieceSet G → Vec 6 Fq))
  (shares : Party G → Option ((PieceSet G → Pair) × (Party G → Key))) (macs pads : List (Party G × Dig)) (closed : List (Party G × Dig × Dig))
  (group : Option (Group G)) (links : Party G × ℕ × ℕ → T.Link) (log : List (Party G × Note G)) (lost won : Bool)
/-- The answers of the public oracles and of the cells. -/
abbrev Below (T : Signer G) : Ora T ⊕ Cell G → Type := Two Ora.Ans Cell.Ans
/-- Code on the public oracles and the cells. -/
abbrev Low (T : Signer G) := Prog (Ora T ⊕ Cell G) (Below T)
/-- A call of a public oracle. -/
def base (z : Ora T) : Low T z.Ans := call (Sum.inl z)
/-- A call of a private cell. -/
def cell (c : Cell G) : Low T c.Ans := call (Sum.inr c)
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)

/-- H at the input with the seeds x. -/
def Stem.plain : (st : Stem G) → List Key → Low T st.Ans
  | dealt pid i j, x => base (.h (.dealDigest pid i j x))
  | piece sid C, x => base (.h (.pieceKey (x.getD 0 0) sid C))
  | key sid a, x => base (.h (.partyKey sid a x))
/-- The seeds x at their places, where a seed that some run showed for the set of its place gives way to the number of the
first such run. -/
def marks (st : Stem G) (x : List Key) : List (Key ⊕ ℕ) := x.mapIdx fun k y =>
  match s.shown.find? fun z => z.2.2 = y ∧ st.places[k]? = some z.2.1 with | some z => .inr z.1 | none => .inl y
/-- H at the input st with the seeds x. From level 8 an input that holds a shown seed of the cover at the place of its set
is read from a cell. -/
def readHid (st : Stem G) (x : List Key) : Low T st.Ans :=
  if 8 ≤ lv ∧ ∃ y ∈ marks s st x, y.isRight then cell (.hid st (marks s st x)) else st.plain x
/-- The images ims of the dealer ld as vectors of 23-bit values (Wide), with t at the place of C'. -/
def images (ims : List (Vec 6 Fq)) (t : Vec 6 Fq) : List Wide := (ims.set ((dealtBy ld).idxOf C') t).map Wide.of
/-- H at the opening x of party j. From level 12 the pads come from a cell that the digest names. -/
def readImage (V : Dig) (j : Party G) (x : Seed) : Low T (Point.image V j x).Ans :=
  if 12 ≤ lv then do let d := (← base (.h (.image V j x))).1; pure (d, ← cell (.pad V j d)) else base (.h (.image V j x))
/-- How the box reads H. It differs from H from level 5 at the inputs coin and rho that hold the shown coin of h, from
level 8 at inputs with shown seeds of the cover, from level 9 at the shown opening of ld, and from level 12 in the
pads of images. From level 11 the input rho of the attacked key generation gives the planted ρ and sid. -/
def read : (x : Point G) → Low T x.Ans
  | .coin pid i c => if 5 ≤ lv ∧ i = G.W.h ∧ s.toss.map (·.1) = some c then cell (.coinDig pid) else base (.h (.coin pid i c))
  | .rho V c => match s.toss with
    | some (k, V', cs, ds) => if 5 ≤ lv ∧ c G.W.h = k then
        if 11 ≤ lv ∧ V = V' then do
          let pid := s.pid.getD 0
          let d ← each G.n fun j => if Honest j then pure 0 else base (.h (.coin pid j (c j)))
          if ∀ j, if Honest j then j ≠ G.W.h → c j = cs j else d j = ds j then pure (s.rho₀, s.sid₀)
          else cell (.toss (fun j => if Honest j ∧ j ≠ G.W.h then c j else 0) d)
        else cell (.rho V (update c G.W.h 0))
      else base (.h (.rho V c))
    | none => base (.h (.rho V c))
  | .dealDigest pid i j x => readHid lv s (.dealt pid i j) x
  | .pieceKey k sid C => readHid lv s (.piece sid C) [k]
  | .partyKey sid a x => readHid lv s (.key sid a) x
  | .image V j x => match s.image with
    | some (V', ims, di, y) => if 9 ≤ lv ∧ j = ld ∧ s.si = some x then
        if V = V' then pure (di, fun n => Wide.xor (y.getD n 0) ((ims.map Wide.of).getD n 0)) else cell (.image V j)
      else readImage lv V j x
    | none => readImage lv V j x
  | x => base (.h x)
/-- How the box answers a call of a public oracle. From level 11 ExpandA at the planted ρ gives the planted matrix. -/
def ask : (z : Ora T) → Low T z.Ans
  | .h x => read ld lv s x
  | .a rho => if 11 ≤ lv ∧ rho = s.rho₀ then pure s.A₀ else base (.a rho)
  | z => base z

/-- Code of the box that may fail. -/
abbrev Act (T : Signer G) := OptionT (Low T)
/-- Code that does not fail, as code of the box. -/
def up (p : Low T α) : Act T α := OptionT.lift p
/-- It fails unless p holds. -/
def must (p : Prop) : Act T Unit := if p then pure () else failure
/-- It fails on none, and gives the value otherwise. -/
def got (o : Option α) : Act T α := OptionT.mk (pure o)
/-- H as the box reads it at its level. -/
def hash (x : Point G) : Act T x.Ans := up (read ld lv s x)
/-- The value x that run m draws from its run value under the view V. At level 0 the run value comes from the table of the
party's seed. From level 1 it is a cell of the run, and from level 2 the drawn value is one. -/
def drawOf (m : ℕ) (V : Dig) (x : DrawName G) : Act T x.Ans := do
  let i ← got (s.made m); if 2 ≤ lv then up (cell (.draw m V x)) else do
    let sigma ← if 1 ≤ lv then up (cell (.sigma m)) else do up (cell (.seed i.1 (.run (← got s.pid) i.2)))
    up (base (.h (.draw sigma V x)))
/-- The value x that run m draws as a dealer: its coin, its root value, the seed of a piece or its opening. From level 3
it is a cell. -/
def dealOf (m : ℕ) (x : Deal G) : Act T x.Ans := do
  if 3 ≤ lv then (do discard (got (s.made m)); up (cell (.deal m x))) else up (base (.h (.dealDraw (← drawOf lv s m (← got s.pid) .role) x)))
/-- The run of the honest party a in the attacked key generation. It fails before that key generation is named. -/
def starOf (a : Party G) : Act T ℕ := do must (Honest a); let m := (← got s.star) a; discard (got (s.made m)); pure m
/-- The ML-KEM key pair of run m. Its seed comes from drawOf, and from level 3 it is a cell that the number of the run
names alone. -/
def kemOf (m : ℕ) : Act T (G.W.kem.EK × G.W.kem.DK) := do
  let V ← got (s.kem m); G.W.kem.gen <$> if 3 ≤ lv then up (cell (.kem m)) else drawOf lv s m V .kem
/-- The coin of the counted run of h. From level 3 it is a cell. -/
def coinOf : Act T Key := do let m ← got s.mine; if 3 ≤ lv then up (cell .coin) else dealOf lv s m .coin
/-- The run of the dealer of C in the attacked key generation. -/
def leadOf (C : PieceSet G) : Act T ℕ := do starOf s (← got (dealer C))
/-- The value of the list x at the place of C in l. -/
def fill (l : List (PieceSet G)) (x : List Key) (C : PieceSet G) : Key := x.getD (l.idxOf C) 0
/-- The seeds of the sets l: the seed that run m C deals for a set of the cover, and rest C otherwise. -/
def seedsOf (l : List (PieceSet G)) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) : Act T (List Key) :=
  l.mapM fun C => if C ∈ cover C' then dealOf lv s (m C) (.seed C) else pure (rest C)
/-- H at the input st on the seeds that seedsOf gives. From level 8 it is a cell if the input holds a seed of the cover. -/
def hidAt (st : Stem G) (m : PieceSet G → ℕ) (rest : PieceSet G → Key) : Act T st.Ans :=
  if 8 ≤ lv ∧ ∃ C ∈ st.places, C ∈ cover C' then do
    must (∀ C ∈ st.places, C ∈ cover C' → (s.made (m C)).isSome)
    up (cell (.hid st (st.places.map fun C => if C ∈ cover C' then .inr (m C) else .inl (rest C))))
  else do up (st.plain (← seedsOf C' lv s st.places m rest))
/-- The seed that the caller handed to load for a set outside the cover, or 0 if it handed none. -/
def seedAt (C : PieceSet G) : Key := ((s.seeds.find? (·.1 = C)).map (·.2)).getD 0
/-- The key of F of the honest parties a and j, which is the own key of a at a = j. -/
def keyOf (a j : Party G) : Act T Key := do
  let ms ← got s.star; hidAt C' lv s (.key (← got s.seen).2.2.1 {a, j}) (fun C => ((dealer C).map ms).getD 0) (seedAt s)
/-- It fails unless the attacked key generation is named, its runs are made and ρ is fixed. -/
def settled : Act T Unit := must (s.seen.isSome ∧ ∃ ms ∈ s.star, ∀ a, Honest a → (s.made (ms a)).isSome)
/-- The opening of the dealer ld in the attacked key generation. From level 3 it is a cell. -/
def siOf (V : Dig) : Act T Seed := do let m ← starOf s ld; if 3 ≤ lv then up (cell .si) else dealOf lv s m (.opening V)
/-- The hash of the key of the ciphertext that a sent to j, with the view V and the number i of a sender. From level 4 the
key is an independent cell, and from level 5 the hash is a cell. -/
def pairOf (a j : Party G) (V : Dig) (i : ℕ) : Act T Dig := do
  let (ct, key, _) ← got (s.sent a j)
  if 5 ≤ lv then up (cell (.pair a j V i ct)) else do
    let key ← if 4 ≤ lv then up (cell (.key a j)) else pure key
    up (base (.h (.pair key V i (number j) ct)))
/-- F under the own key of the honest party a. From level 10 it is a cell. -/
def ownF (a : Party G) (u : Use) : Act T u.Ans :=
  if 10 ≤ lv then (do discard (starOf s a); up (cell (.own a u))) else (fun k => G.W.prf.use k u) <$> keyOf C' lv s a a
/-- F under the pair key of the honest parties a and j. From level 10 it is a cell. -/
def bothF (a j : Party G) (u : Use) : Act T u.Ans := do
  must (G.pairs ∧ a ≠ j)
  if 10 ≤ lv then (do discard (starOf s a); up (cell (.both a j u))) else (fun k => G.W.prf.use k u) <$> keyOf C' lv s a j
/-- The first try of the piece of C' that is kept under a key, from the numbers of the first list. The second list holds
the labels used so far. It fails if a label repeats, and gives none if a draw fails or no try is kept. -/
def triesOf (key : Key) (sid : Dig) : List (Fin 64) → List Dig → Act T (Option (Fin 64 × Pair))
  | [], _ => pure none
  | r :: l, used => do
    let lab ← up (base (.h (.piece sid C' r))); must (lab ∉ used)
    match G.dist.draw (G.W.prf.use key (.piece lab)) with
    | none => pure none
    | some E => if G.t < G.n ∨ G.redraw (scaled E) then pure (some (r, E)) else triesOf key sid l (lab :: used)
/-- The images of all pieces that the listed values and the pads give, if each one can be read. -/
def unmask (l : Listing G) (pad : (j : Party G) → List Wide) : Option (PieceSet G → Vec 6 Fq) :=
  let im (C : PieceSet G) : Option (Vec 6 Fq) := do
    let j ← dealer C; let k := (dealtBy j).idxOf C; Wide.read (Wide.xor (← (← l j).2[k]?) (← (pad j)[k]?))
  if ∀ C, (im C).isSome then some fun C => (im C).getD 0 else none
/-- The values of a dealer that mark a run as used once the caller reads them: the seeds of the cover, the opening and the
root value. A run so marked cannot join the attacked key generation. -/
def Late : Deal G → Prop | .coin => False | .seed C => C ∈ cover C' | .root | .opening _ => True
/-- How the box answers the calls of the signer of party i. F under the party's own key and under a pair key with an
honest party goes through ownF and bothF, and k gives the pair keys with corrupt parties. -/
def serves (i : Party G) (k : Party G → Key) : (x : Ask G T.P) → Low T (x.Reply T.A)
  | .h x => base (.s x) | .f y => base (.f y)
  | .own u => (fun r => r.getD (G.W.prf.use 0 u)) <$> (ownF C' lv s i u).run
  | .pair j u => if Honest j then (fun r => r.getD (G.W.prf.use 0 u)) <$> (bothF C' lv s (min i j) (max i j) u).run
    else pure (G.W.prf.use (k j) u)

/-- What each call does at the level lv. A call fails if it would show a hidden value of the attacked key generation, if
it does not fit the records of the box, or if a test that it runs fails. The call name also runs the test ready for
each honest party. Below level 13 a repeated nonce and a right guess of the opening of ld win. -/
def act : (x : Op T) → Act T (x.Value × Box' T)
  | .pub z => (·, s) <$> up (ask ld lv s z)
  | .own i x => do
    let s ← match x with
      | .host => pure s
      | .run V _ => do must (s.pid ≠ some V); pure { s with roots := V :: s.roots }
      | .mac gid .. => do must (∀ c ∈ s.closed, (c.1, c.2.1) ≠ (i, gid)); pure { s with macs := (i, gid) :: s.macs }
      | .box m => do must (∀ c ∈ s.closed, (c.1, c.2.2) ≠ (i, m)); pure { s with pads := (i, m) :: s.pads }
    (·, s) <$> up (cell (.seed i x))
  | .make m i pid mine => do
    must (s.made m = none ∧ m < G.W.qRun ∧ pid ∉ s.roots ∧ (∀ p ∈ s.pid, p = pid) ∧ (mine → s.mine = none ∧ i = G.W.h))
    let r ← up (sample (unif Key))
    let s := { s with pid := pid, made := update s.made m (some (i, r)), mine := if mine then m else s.mine }
    let k ← drawOf lv s m pid .nonce
    pure (k, { s with watched := k :: s.watched, won := s.won || (lv < 13 ∧ k ∈ s.watched) })
  | .watch k => pure ((), { s with watched := k :: s.watched })
  | .draw m V x => do
    let s ← match x with
      | .sig => pure s
      | .m j _ => do must (∀ ms ∈ s.star, ∀ a b : Party G, Honest a → Honest b → ms a = m → number b ≠ j); pure { s with past := m :: s.past }
      | _ => failure
    (·, s) <$> drawOf lv s m V x
  | .deal m x => do
    must ((x = .coin → s.mine ≠ some m) ∧ ∀ ms ∈ s.star, ∀ a, Honest a → ms a = m → Late C' x → a ≠ ld ∧ x matches .opening _)
    let s := if Late C' x then { s with past := m :: s.past } else s
    let s ← match x with
      | .seed C => if C ∈ cover C' ∧ ∀ z ∈ s.shown, (z.1, z.2.1) ≠ (m, C) then
          (fun k => { s with shown := s.shown ++ [(m, C, k)] }) <$> dealOf lv s m (.seed C) else pure s
      | _ => pure s
    (·, s) <$> dealOf lv s m x
  | .dealt m j rest => do
    let pid ← got s.pid; let i := (← got (s.made m)).1; must (rest.length = (sent i j).length)
    (·, s) <$> hidAt C' lv s (.dealt pid i j) (fun _ => m) (fill (sent i j) rest)
  | .ek m V => do
    must (s.kem m = none ∧ (s.made m).isSome); let s := { s with kem := update s.kem m (some V) }; pure ((← kemOf lv s m).1, s)
  | .dec m ct => do
    must (∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ m); pure (G.W.kem.dec (← kemOf lv s m).2 ct, { s with past := m :: s.past })
  | .coinDig => do
    let pid ← got s.pid; discard (got s.mine)
    (·, s) <$> if 5 ≤ lv then up (cell (.coinDig pid)) else do up (base (.h (.coin pid G.W.h (← coinOf lv s))))
  | .star ms => do
    must (s.star = none ∧ s.mine = some (ms G.W.h) ∧ ∀ a, Honest a → ms a ∉ s.past ∧ (s.made (ms a)).map (·.1) = some a)
    pure ((), { s with star := ms })
  | .toss V cs ds => do
    must (s.toss = none); let c ← if 5 ≤ lv then (do discard (got s.mine); up (sample (unif Key))) else coinOf lv s
    pure (c, { s with toss := some (c, V, cs, ds) })
  | .seen c => do
    let (k, V, cs, ds) ← got s.toss; let pid ← got s.pid; discard (got s.star)
    let d ← up (each G.n fun j => if Honest j then pure 0 else base (.h (.coin pid j (c j))))
    must (c G.W.h = k ∧ (∀ j, if Honest j then j ≠ G.W.h → c j = cs j else d j = ds j) ∧ ∀ x ∈ s.seen, x.1 = c)
    let (rho, sid) ← hash ld lv s (.rho V c); let A ← up (ask ld lv s (.a rho))
    pure ((rho, sid, A), { s with seen := some (c, rho, sid, A) })
  | .send a j V rest => do
    let m ← starOf s a; let k ← kemOf lv s (← starOf s j)
    must (a < j ∧ s.sent a j = none ∧ j ∉ s.taken ∧ rest.length = (sent a j).length)
    let (ct, key) := G.W.kem.enc k.1 (← if 3 ≤ lv then up (cell (.enc a j)) else drawOf lv s m V (.m (number j) k.1))
    let key := if 4 ≤ lv then 0 else key
    let s := { s with sent := update s.sent a (update (s.sent a) j (some (ct, key, V))) }
    if 6 ≤ lv then do
      let x ← up (sample (unif (Fin G.width → Key))); pure (((ct, (List.ofFn x).take rest.length), ← up (sample (unif Dig))), s)
    else do
      let p ← pairOf lv s a j V (number a)
      let y ← seedsOf C' lv s (sent a j) (fun _ => m) (fill (sent a j) rest)
      let x := hide y (← up (base (.h (.pad p)))); pure (((ct, x), ← up (base (.h (.tag p x)))), s)
  | .take j i V ct => do
    let k ← kemOf lv s (← starOf s j); must (¬ Honest i); let s := { s with taken := j :: s.taken }
    (·, s) <$> match (parties G).find? fun a => Honest a ∧ (s.sent a j).map (·.1) = some ct with
      | some a => pairOf lv s a j V (number i)
      | none => up (base (.h (.pair (G.W.kem.dec k.2 ct) V (number i) (number j) ct)))
  | .ident C => do
    must (C ∈ cover C'); let m ← leadOf s C; let r ← hidAt C' lv s (.piece (← got s.seen).2.2.1 C) (fun _ => m) 0
    pure ((if C = C' then 0 else r.1, r.2), s)
  | .tries => do
    must (s.piece = none); let m ← starOf s ld; let sid := (← got s.seen).2.2.1
    let r ← if 10 ≤ lv then up (sample (pieceLaw G (List.finRange 64))) else do
      let key := (← hidAt C' lv s (.piece sid C') (fun _ => m) 0).1
      triesOf C' key sid (List.finRange 64) []
    pure (r.map (·.1), { s with piece := some r })
  | .image V ims => do
    must (s.image = none ∧ ims.length = (dealtBy ld).length); let E ← got (← got s.piece); let A := (← got s.seen).2.2.2
    let r : Dig × List Wide ← if 9 ≤ lv then (fun r => (r.1, List.ofFn r.2)) <$> up (sample (unif (Dig × (Fin (dealtBy ld).length → Wide)))) else do
      let (di, pad) ← up (base (.h (.image V ld (← siOf ld lv s V))))
      pure (di, List.zipWith Wide.xor (images C' ld ims (Common.image A E.2)) (List.ofFn pad))
    pure (r, { s with image := some (V, ims.set ((dealtBy ld).idxOf C') (Common.image A E.2), r) })
  | .guessSi x => do
    let V := (← got s.image).1; must (s.si = none ∧ lv < 13); must ((← siOf ld lv s V) = x); pure ((), { s with won := true })
  | .showSi l => do
    let (V, _, r) ← got s.image; must (s.si = none ∧ l ld = some r); let x ← siOf ld lv s V
    pure (x, { s with si := x, listed := l })
  | .opened x => do
    let V := (← got s.image).1; let l ← got s.listed; must (s.si = some (x ld))
    let o ← up (each G.n fun j => (fun r => (r.1, List.ofFn r.2)) <$> if dealtBy j = [] then pure 0 else read ld lv s (.image V j (x j)))
    must (∀ j, dealtBy j ≠ [] → (l j).map (·.1) = some (o j).1)
    let img ← got (unmask l fun j => (o j).2); must (∀ y ∈ s.img, y = img); pure (img, { s with img := img })
  | .load i E k seed => do
    let x ← got (← got s.piece); let img ← got s.img; let A := (← got s.seen).2.2.2; must (Honest i ∧ s.shares i = none)
    let E := if i ∈ C'.1 then E else update E C' x.2
    must ((∀ C ∈ held i, Common.image A (E C) = img C) ∧ ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
    let l := ((held i).filter (· ∉ cover C')).map fun C => (C, seed C)
    must (∀ y ∈ l, ∀ z ∈ s.seeds, z.1 = y.1 → z.2 = y.2)
    pure (true, { s with shares := update s.shares i (some (E, k)), seeds := s.seeds ++ l })
  | .close i gid seed => do
    let ms ← got s.star; settled s; must (Honest i ∧ (i, gid) ∉ s.macs ∧ ∀ c ∈ s.closed, c.1 ≠ i)
    let b : Box ← if 1 ≤ lv then do
        let mac ← up (sample (unif Dig)); let y ← up (sample (unif (B (32 * G.width)))); pure (y.bytes.take (32 * secretLength i), mac)
      else do
        let secret := flat (← seedsOf C' lv s (held i) (fun C => ((dealer C).map ms).getD 0) seed)
        let mac ← up (cell (.seed i (.mac gid (number i) secret)))
        must ((i, mac) ∉ s.pads); pure (xorBytes secret (← up (cell (.seed i (.box mac)))).bytes, mac)
    pure (b, { s with closed := (i, gid, b.2) :: s.closed })
  | .name gid vs => do
    let img ← got s.img; let (_, rho, sid, A) ← got s.seen; must (s.group = none ∧ ∀ i, Honest i → (s.shares i).isSome)
    settled s
    let ok ← (parties G).mapM fun i => if Honest i then do
        let a ← got (s.shares i); discard (starOf s i)
        let b ← up ((noise (T.tag sid) (T.label sid) i).via (serves C' lv s i a.2)); pure (T.ready i a.1 b)
      else pure true
    must (ok.all id)
    pure ((), { s with group := some ⟨⟨gid, rho, A, img, vs⟩, sid⟩ })
  | .request i l free x => do
    let g ← got s.group; let (E, k) ← got (s.shares i); must (Honest i); settled s
    let r := room (s.log.map (g.gid, ·)) g.gid
    let o ← up ((T.step g ⟨i, 0, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).via (serves C' lv s i k))
    pure ((o.1, o.2.2), { s with links := update s.links (i, l) o.2.1, log := o.2.2.map (i, ·) ++ s.log })
  | .quit => failure
/-- It runs act on a call other than pub, and a call that fails loses the game. Once the game is lost or won, the box
changes no more and refuses each such call. -/
def refuse (x : Op T) : Low T (Option x.Value × Box' T) := if s.lost ∨ s.won then pure (none, s) else
  (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> (act C' ld lv s x).run
/-- The box's answer: ask for a call of a public oracle, and refuse for any other call. -/
def answer : (x : Op T) → Box' T → Low T (x.Reply × Box' T)
  | .pub z, s => (·, s) <$> ask ld lv s z
  | x@(.own ..), s | x@(.make ..), s | x@(.watch _), s | x@(.draw ..), s | x@(.deal ..), s | x@(.dealt ..), s | x@(.ek ..), s
  | x@(.dec ..), s | x@.coinDig, s | x@(.star _), s | x@(.toss ..), s | x@(.seen _), s | x@(.send ..), s | x@(.take ..), s
  | x@(.ident _), s | x@.tries, s | x@(.image ..), s | x@(.guessSi _), s
  | x@(.showSi _), s | x@(.opened _), s | x@(.load ..), s | x@(.close ..), s | x@(.name ..), s | x@(.request ..), s
  | x@.quit, s =>
    by subst_vars; exact refuse C' ld lv s _
def boxed (T : Signer G) (c : Win) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws Ora.law Cell.law) (V := Below T)
    (do let x ← sample (unif (Key × Dig × Mat))
        pure ((), (⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
          none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩ : Box' T)))
    (answer C' ld lv) fun o s => if s.won then pure true else if s.lost then pure false else
      match o, s.group with
      | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
      | _, _ => pure false
end Rime.Estimates.Repair.Still.Keygen
