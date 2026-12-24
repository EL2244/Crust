import Common.OracleGames.Proof.RelayComp
import Rime.Mldsa87.Proof.Dealt
/-! # Key generation at ML-DSA-87: the box of secrets

The proof guesses one run of the honest party h as the run that certifies the attacked key. The *target runs* are this
run and the runs of the other honest parties that take part in the same key generation. C' is a set of T - 1 parties
that contains the corrupt set, its piece is the *hidden piece*, and ld is the dealer of that piece. The hash of a
dealer's opening string gives 64 bytes, the dealer's *digest*, and then the pads of its images. The box of secrets is
a game that holds each secret that the proof hides, and the honest signers of the attacked key. It is not the box of a
certification. A caller plays the protocol around it and names runs by number. A refused call loses the game.

The game has levels 0 to 13, and each level is one step of the proof (Rime.Mldsa87.Proof.KeyGeneration.Plan). Level 0
computes all values from H and from private tables for the parties' seeds. Each level keeps the changes of those below
it.
- Level 1: each run has a run value of its own, and the box and mac of a target run's certification are uniform.
- Level 2: the draws of a run come from a private table.
- Level 3: the dealt values of a run, the seed of its ML-KEM key and the coins of encapsulations between honest
parties come from private tables.
- Level 4: the shared keys of ML-KEM between honest parties of the target runs are uniform.
- Level 5: the pair values under these keys, the root keys and the digest of the coin of h come from private tables,
and the coin is drawn when it is opened.
- Level 6: padded deals between honest parties and their tags are uniform.
- Level 7: the pair keys of honest pairs are uniform.
- Level 8: the digests of deals that hold the seed of the hidden piece, and the key of that piece, come from private
tables.
- Level 9: the digest and the padded images of ld are uniform, and H is set to fit them when ld opens.
- Level 10: F under the root keys of honest parties and the pair keys of honest pairs is a random function, and the
hidden piece is a draw on uniform strings.
- Level 11: ρ, sid and A of the target runs are drawn at the start.
- Level 12: the pads of a dealer's images are a function of its digest, so the proof can read them before the dealer
opens.
- Level 13: early guesses and repeated nonces no longer win. -/
noncomputable section
namespace Rime.Mldsa87.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
/-- The inputs of H that hold a party's seed, less the seed: the identity key, a run value, the mac of a certification and
the pad of its box. -/
inductive SeedUse | host | run (V : Dig) (r : Key) | mac (gid : Dig) (i : ℕ) (secret : Bytes) | box (mac : Dig)
/-- The input of H for this use under a given seed. -/
def SeedUse.pt (G : Setting) (seed : Key) : SeedUse → Point G
  | host => .identity seed | run V r => .run seed V r | mac gid i x => .mac seed gid i x | box m => .box seed m
abbrev SeedUse.Ans (G : Setting) : SeedUse → Type | host => Key | run .. | mac .. => Dig | box _ => B (32 * G.width)
/-- The cells of the private tables, each with a uniform value. The number m names a run, and a and j name honest parties
of the target runs, except in dealt and pad.
- seed: H under the seed of party i. sigma: the run value of run m. draw and deal: the draws and the dealt values of
run m.
- kem: the seed of the ML-KEM key of run m. enc: the coins of the encapsulation from a to j. key: the uniform key in
place of its shared key.
- coin, root, si: the coin of h, the root value of a, and the opening string of ld. rootKey: the two halves of the
hash of the root value.
- coinDig: the digest of the coin of h. rho and toss: H at an input for ρ that holds this coin, by the view and the
other coins (rho), or by the other honest coins and the digests of the corrupt parties' coins (toss).
- pair, give, pairKey: the pair value of a and j, the value that is hashed to their pair key, and that key.
- dealt and pieceKey: the digest of a deal that holds the seed of the hidden piece, and the key of that piece.
- own and both: the random functions in place of F under the root key of a and under the pair key of a and j.
- pad: the pads of the images of dealer j, honest or corrupt, by its digest. image: H at the opening string of ld
under another view. -/
inductive Cell (G : Setting)
  | seed (i : Party G) (x : SeedUse) | draw (m : ℕ) (V : Dig) (x : DrawName G) | deal (m : ℕ) (x : Deal G) | kem (m : ℕ)
  | enc (a j : Party G) | root (a : Party G) | si | coin | rootKey (a : Party G)
  | pair (a j : Party G) (V : Dig) (i : ℕ) (ct : G.W.kem.CT) | coinDig (pid : Dig) | rho (V : Dig) (coins : Party G → Key)
  | give (a j : Party G) | pairKey (a j : Party G) | dealt (m : ℕ) (pid : Dig) (j : Party G) (rest : List Key)
  | pieceKey (m : ℕ) (sid : Dig) | own (a : Party G) (u : Use) | both (a j : Party G) (u : Use)
  | toss (coins : Party G → Key) (ds : Party G → Dig) | pad (V : Dig) (j : Party G) (di : Dig)
  | image (V : Dig) (j : Party G) | sigma (m : ℕ) | key (a j : Party G)
abbrev Cell.Ans : Cell G → Type
  | seed _ x => x.Ans G | draw _ _ x => x.Ans | deal _ x => x.Ans | own _ u => u.Ans | both _ _ u => u.Ans
  | kem _ | pair .. | coinDig _ | give .. | dealt .. | sigma _ => Dig
  | enc .. | root _ | coin | pairKey .. | pieceKey .. | key .. => Key
  | si => Seed | rootKey _ => Key × Key | rho .. | toss .. => Key × Dig | pad _ j _ => Fin (dealtBy j).length → Wide
  | image _ j => Dig × (Fin (dealtBy j).length → Wide)
def SeedUse.law (G : Setting) : (x : SeedUse) → PMF (x.Ans G) | host | run .. | mac .. | box _ => unif _
def Cell.law : (c : Cell G) → PMF c.Ans
  | seed _ x => x.law G | draw _ _ x => x.law | deal _ x => x.law | own _ u => u.law | both _ _ u => u.law
  | kem _ | pair .. | coinDig _ | give .. | dealt .. | enc .. | root _ | coin | pairKey .. | pieceKey .. | si | rootKey _
  | rho .. | toss .. | pad .. | image .. | sigma _ | key .. => unif _
/-- What the entries of round 3 list for each dealer: its digest and its padded images. -/
abbrev Listing (G : Setting) := Party G → Option (Dig × List Wide)
/-- The calls of the caller. The call star names the target runs once, and a call that names an honest party means its
target run, apart from own, make and dealt.
- pub calls an oracle. own reads H under the seed of party i, apart from run values on the named description and from
the macs and pads of the target runs' certifications.
- make starts run m of party i and returns its nonce, and mine marks the guessed run of h. watch lists a nonce, as
make lists its own, and a later run that draws a listed nonce wins below level 13.
- draw, deal and dec show rnd or the coins of an encapsulation, a dealt value, or a decapsulation of run m, unless the
proof hides that value. ek gives the run's encapsulation key.
- dealt gives the digest of the deal from ld to j in run m, with the seed for C' put in. coinDig gives the digest of
the coin of h, and toss opens that coin. seen gives ρ, sid and A for coins that fit the toss.
- send gives the private message and the tag from the honest party a to the honest party j. take gives the pair value
of j for a ciphertext from the corrupt party i.
- kid and ids give key identifiers, and vs the session key, which a party lists in a setting with no pair keys.
guessKid is a guess of an identifier that was not yet shown.
- tries draws the hidden piece and shows the number of its try. image gives the digest and padded images of ld, with
the image of the hidden piece put in. showSi shows the opening string of ld, and guessSi is a guess of it before that.
opened checks the openings and gives all images.
- load runs the last two checks of Load with the hidden piece put in. close gives the box of the certification of
party i. name fixes the group. request sends a session request to an honest signer of that group, where free says
whether the cap on offers, which counts the offers under all keys, leaves room. quit loses the game. -/
inductive Op (T : Signer G)
  | pub (z : Ora T) | own (i : Party G) (x : SeedUse) | make (m : ℕ) (i : Party G) (pid : Dig) (mine : Bool) | watch (k : Key)
  | draw (m : ℕ) (V : Dig) (x : DrawName G) | deal (m : ℕ) (x : Deal G) | dealt (m : ℕ) (j : Party G) (rest : List Key)
  | ek (m : ℕ) (V : Dig) | dec (m : ℕ) (ct : G.W.kem.CT) | coinDig | star (ms : Party G → ℕ)
  | toss (V : Dig) (coins : Party G → Key) (ds : Party G → Dig) | seen (coins : Party G → Key)
  | send (a j : Party G) (V : Dig) (rest : List Key) | take (j i : Party G) (V : Dig) (ct : G.W.kem.CT)
  | kid (a : Party G) | ids (a j : Party G) | vs (a : Party G) | guessKid (a : Party G) (d : Dig) | tries
  | image (V : Dig) (ims : List (Vec 8 Fq)) | guessSi (x : Seed) | showSi (l : Listing G) | opened (si : Party G → Seed)
  | load (i : Party G) (E : PieceSet G → Pair) (k : Party G → Key) | close (i : Party G) (gid : Dig) (k : Party G → Key) (seed : PieceSet G → Key)
  | name (gid : Dig) (vs : Party G → Option G.W.identity.VK) | request (i : Party G) (link : ℕ × ℕ) (free : Bool) (x : T.Req)
  | quit
/-- What each call returns if it is not refused. -/
abbrev Op.Value : Op T → Type
  | pub z => z.Ans | own _ x => x.Ans G | make .. => Key | draw _ _ x => x.Ans | deal _ x => x.Ans
  | dealt .. | coinDig | take .. | kid _ | ids .. => Dig | ek .. => G.W.kem.EK | dec .. | toss .. => Key
  | seen _ => Key × Dig × Mat | send .. => Parcel G × Dig | vs _ => G.W.identity.VK | tries => Option (Fin 64)
  | image .. => Dig × List Wide | showSi _ => Seed | opened _ => PieceSet G → Vec 8 Fq | load .. => Bool | close .. => Box
  | request _ _ _ x => Option (T.Rep x) × List (Note G) | watch _ | star _ | guessKid .. | guessSi _ | name .. | quit => Unit
/-- An oracle call is always answered. Another call gets none if it is refused or the game has ended. -/
abbrev Op.Reply : Op T → Type | .pub z => z.Ans | x => Option x.Value
def Op.isOra : Op T → Bool | pub _ => true | _ => false
/-- The state of the box of secrets.
- rho₀, sid₀, A₀: the values that become ρ, sid and A of the target runs from level 11 on. pid: the hash of the
description. roots: the values in the place of pid at which own gave a run value.
- made: the party and the 32 fresh bytes of each run. watched: the listed nonces. mine: the guessed run of h. star:
the target runs. past: the runs that showed the coins of an encapsulation, a late dealt value (Late) or a
decapsulation, which star then refuses to name. kem: the view under which a run drew its ML-KEM key.
- toss: the coin of h with the view, the other honest coins and the digests of all coins. seen: the coins with ρ, sid
and A.
- sent: the ciphertext, shared key (0 from level 4 on) and view of each message between honest parties. taken: the
parties that took a corrupt party's ciphertext. kidded: the parties whose own key identifier was shown. shown: the
seeds for C' that were shown, by run.
- piece: the hidden piece with the number of its try. image: the view, the images of ld, and the digest and padded
images that it sent. si, listed, img: the opening string of ld once shown, the list of round 3 at that time, and the
opened images.
- shares: the pieces of each honest party that loaded, and its pair keys with corrupt parties. macs, pads, closed:
records that keep the macs and pads of the target runs apart from other uses of a seed.
- group, links, log: the named group, the session states and the notes of its honest signers. lost and won: the game
has ended so. -/
structure Box' (T : Signer G) where
  (rho₀ : Key) (sid₀ : Dig) (A₀ : Mat) (pid : Option Dig) (roots : List Dig) (made : ℕ → Option (Party G × Key))
  (watched : List Key) (mine : Option ℕ) (past : List ℕ) (star : Option (Party G → ℕ)) (kem : ℕ → Option Dig)
  (toss : Option (Key × Dig × (Party G → Key) × (Party G → Dig))) (seen : Option ((Party G → Key) × Key × Dig × Mat))
  (sent : Party G → Party G → Option (G.W.kem.CT × Key × Dig)) (taken kidded : List (Party G)) (shown : List (ℕ × Key))
  (piece : Option (Option (Fin 64 × Pair))) (image : Option (Dig × List (Vec 8 Fq) × Dig × List Wide))
  (si : Option Seed) (listed : Option (Listing G)) (img : Option (PieceSet G → Vec 8 Fq))
  (shares : Party G → Option ((PieceSet G → Pair) × (Party G → Key))) (macs pads : List (Party G × Dig)) (closed : List (Party G × Dig × Dig))
  (group : Option (Group G)) (links : Party G × ℕ × ℕ → T.Link) (log : List (Party G × Note G)) (lost won : Bool)
/-- The answers of the oracles and of the private tables. -/
abbrev Below (T : Signer G) : Ora T ⊕ Cell G → Type := Two Ora.Ans Cell.Ans
/-- A program on the oracles and the private tables. -/
abbrev Low (T : Signer G) := Prog (Ora T ⊕ Cell G) (Below T)
/-- A call of an oracle. -/
def base (z : Ora T) : Low T z.Ans := call (Sum.inl z)
/-- A read of a private table. -/
def cell (c : Cell G) : Low T c.Ans := call (Sum.inr c)
variable (C' : PieceSet G) (ld : Party G) (lv : ℕ) (s : Box' T)

/-- The place of the seed for C' in the deal from ld to j. -/
def slot (j : Party G) : ℕ := (sent ld j).idxOf C'
/-- The run whose shown seed for C' has the value k, if there is one. -/
def named (k : Key) : Option ℕ := (s.shown.find? (·.2 = k)).map (·.1)
/-- The images of the pieces that ld deals, with t in the place of the hidden piece, as 23-bit values. -/
def images (ims : List (Vec 8 Fq)) (t : Vec 8 Fq) : List Wide := (ims.set ((dealtBy ld).idxOf C') t).map Wide.of
/-- The digest and pads of dealer j at the opening string x. From level 12 on the pads are read by the digest. -/
def readImage (V : Dig) (j : Party G) (x : Seed) : Low T (Point.image V j x).Ans :=
  if 12 ≤ lv then do let d := (← base (.h (.image V j x))).1; pure (d, ← cell (.pad V j d)) else base (.h (.image V j x))
/-- H as the caller sees it. From levels 5, 8 and 9 on, an input that holds the opened coin of h, a shown seed for C' or
the shown opening string of ld is answered from a private cell or a recorded value, so the answers agree with what the
box gave before the secret was shown. From level 11 on, the input for ρ with the view and coins that fit the toss
gives rho₀ and sid₀. -/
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
  | .dealDigest pid i j x => match (x[slot C' ld j]?).bind (named s) with
    | some m => if 8 ≤ lv ∧ i = ld ∧ C' ∈ sent ld j ∧ x.length = (sent ld j).length then
        cell (.dealt m pid j (x.set (slot C' ld j) 0)) else base (.h (.dealDigest pid i j x))
    | none => base (.h (.dealDigest pid i j x))
  | .pieceKey k sid C => match named s k with
    | some m => if 8 ≤ lv ∧ C = C' then cell (.pieceKey m sid) else base (.h (.pieceKey k sid C))
    | none => base (.h (.pieceKey k sid C))
  | .image V j x => match s.image with
    | some (V', ims, di, y) => if 9 ≤ lv ∧ j = ld ∧ s.si = some x then
        if V = V' then pure (di, fun n => Wide.xor (y.getD n 0) ((ims.map Wide.of).getD n 0)) else cell (.image V j)
      else readImage lv V j x
    | none => readImage lv V j x
  | x => base (.h x)
/-- The answer to an oracle call. From level 11 on, ExpandA gives A₀ at rho₀. -/
def ask : (z : Ora T) → Low T z.Ans
  | .h x => read C' ld lv s x
  | .a rho => if 11 ≤ lv ∧ rho = s.rho₀ then pure s.A₀ else base (.a rho)
  | z => base z

/-- A step of the box, which gives none if it refuses. -/
abbrev Act (T : Signer G) := OptionT (Low T)
def up (p : Low T α) : Act T α := OptionT.lift p
def must (p : Prop) : Act T Unit := if p then pure () else failure
def got (o : Option α) : Act T α := OptionT.mk (pure o)
def hash (x : Point G) : Act T x.Ans := up (read C' ld lv s x)
/-- The draw x of run m under the view V. -/
def drawOf (m : ℕ) (V : Dig) (x : DrawName G) : Act T x.Ans := do
  let i ← got (s.made m); if 2 ≤ lv then up (cell (.draw m V x)) else do
    let sigma ← if 1 ≤ lv then up (cell (.sigma m)) else do up (cell (.seed i.1 (.run (← got s.pid) i.2)))
    up (base (.h (.draw sigma V x)))
/-- The value x that run m deals. -/
def dealOf (m : ℕ) (x : Deal G) : Act T x.Ans := do
  if 3 ≤ lv then (do discard (got (s.made m)); up (cell (.deal m x))) else up (base (.h (.dealDraw (← drawOf lv s m (← got s.pid) .role) x)))
/-- The number of the target run of the honest party a. -/
def starOf (a : Party G) : Act T ℕ := do must (Honest a); let m := (← got s.star) a; discard (got (s.made m)); pure m
/-- The ML-KEM key pair of run m. -/
def kemOf (m : ℕ) : Act T (G.W.kem.EK × G.W.kem.DK) := do
  let V ← got (s.kem m); G.W.kem.gen <$> if 3 ≤ lv then up (cell (.kem m)) else drawOf lv s m V .kem
/-- The coin of the guessed run of h. -/
def coinOf : Act T Key := do let m ← got s.mine; if 3 ≤ lv then up (cell .coin) else dealOf lv s m .coin
/-- The root value of the target run of a. -/
def rootOf (a : Party G) : Act T Key := do let m ← starOf s a; if 3 ≤ lv then up (cell (.root a)) else dealOf lv s m .root
/-- The two halves of the hash of the root value of a. The first is the root key of a, its own key of F. -/
def keyOf (a : Party G) : Act T (Key × Key) := do
  if 5 ≤ lv then (do discard (starOf s a); up (cell (.rootKey a))) else up (base (.h (.rootKey (← rootOf lv s a))))
/-- The opening string of the target run of ld. -/
def siOf (V : Dig) : Act T Seed := do let m ← starOf s ld; if 3 ≤ lv then up (cell .si) else dealOf lv s m (.opening V)
/-- The pair value under the shared key that a encapsulated for j, with i as the number of the sender. -/
def pairOf (a j : Party G) (V : Dig) (i : ℕ) : Act T Dig := do
  let (ct, key, _) ← got (s.sent a j)
  if 5 ≤ lv then up (cell (.pair a j V i ct)) else do
    let key ← if 4 ≤ lv then up (cell (.key a j)) else pure key
    up (base (.h (.pair key V i (number j) ct)))
/-- The pair key of the honest parties a and j. -/
def pairKeyOf (a j : Party G) : Act T Key := do
  let x ← got (s.sent a j)
  if 7 ≤ lv then up (cell (.pairKey a j)) else do
    up (base (.h (.pairKey (← if 6 ≤ lv then up (cell (.give a j)) else do up (base (.h (.give (← pairOf lv s a j x.2.2 (number a)))))))))
/-- F under the root key of a. -/
def ownF (a : Party G) (u : Use) : Act T u.Ans :=
  if 10 ≤ lv then (do discard (starOf s a); up (cell (.own a u))) else (fun k => G.W.prf.use k.1 u) <$> keyOf lv s a
/-- F under the pair key of the honest parties a and j, with a below j. -/
def bothF (a j : Party G) (u : Use) : Act T u.Ans := do
  must G.pairs
  if 10 ≤ lv then (do discard (got (s.sent a j)); up (cell (.both a j u))) else (fun k => G.W.prf.use k u) <$> pairKeyOf lv s a j
/-- The key identifier of the root key of a. -/
def kidOf (a : Party G) : Act T Dig := do
  ownF lv s a (.id (256 * pairNumber a a) (← up (base (.h (.id (← got s.seen).2.2.1)))))
/-- The draw of the hidden piece under its key, over the listed tries. It refuses if two tries have one label, gives none
if a draw fails or all tries are spent, and tries again only at T = N if the piece fails the check redraw. -/
def triesOf (key : Key) (sid : Dig) : List (Fin 64) → List Dig → Act T (Option (Fin 64 × Pair))
  | [], _ => pure none
  | r :: l, used => do
    let lab ← up (base (.h (.piece sid C' r))); must (lab ∉ used)
    match G.dist.draw (G.W.prf.use key (.piece lab)) with
    | none => pure none
    | some E => if G.t < G.n ∨ G.redraw (scaled E) then pure (some (r, E)) else triesOf key sid l (lab :: used)
/-- The images that the listed padded images and the pads give, if each has entries below q. -/
def unmask (l : Listing G) (pad : (j : Party G) → List Wide) : Option (PieceSet G → Vec 8 Fq) :=
  let im (C : PieceSet G) : Option (Vec 8 Fq) := do
    let j ← dealer C; let k := (dealtBy j).idxOf C; Wide.read (Wide.xor (← (← l j).2[k]?) (← (pad j)[k]?))
  if ∀ C, (im C).isSome then some fun C => (im C).getD 0 else none
/-- The dealt values whose showing keeps a run from becoming a target run: the seed for C', the root value and the opening
string. -/
def Late : Deal G → Prop | .coin => False | .seed C => C = C' | .root | .opening _ => True
/-- How the box answers the calls of the signer of party i: the session hash and FIPS 204's hash go to the oracles, and F
is read under the keys that the box holds, or under k j for a corrupt party j. -/
def serves (i : Party G) (k : Party G → Key) : (x : Ask G T.P) → Low T (x.Reply T.A)
  | .h x => base (.s x) | .f y => base (.f y)
  | .own u => (fun r => r.getD (G.W.prf.use 0 u)) <$> (ownF lv s i u).run
  | .pair j u => if Honest j then (fun r => r.getD (G.W.prf.use 0 u)) <$> (bothF lv s (min i j) (max i j) u).run
    else pure (G.W.prf.use (k j) u)

/-- Each call at the level lv, with the tests under which the box refuses it. -/
def act : (x : Op T) → Act T (x.Value × Box' T)
  | .pub z => (·, s) <$> up (ask C' ld lv s z)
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
    must ((x = .coin → s.mine ≠ some m) ∧ ∀ ms ∈ s.star, ∀ a, Honest a → ms a = m → Late C' x → a ≠ ld ∧ x ≠ .root)
    let s := if Late C' x then { s with past := m :: s.past } else s
    let s ← if x = .seed C' ∧ m ∉ s.shown.map (·.1) then
        (fun k => { s with shown := s.shown ++ [(m, k)] }) <$> dealOf lv s m (.seed C') else pure s
    (·, s) <$> dealOf lv s m x
  | .dealt m j rest => do
    let pid ← got s.pid; must (C' ∈ sent ld j ∧ rest.length = (sent ld j).length)
    (·, s) <$> if 8 ≤ lv then (do discard (got (s.made m)); up (cell (.dealt m pid j (rest.set (slot C' ld j) 0)))) else do
      up (base (.h (.dealDigest pid ld j (rest.set (slot C' ld j) (← dealOf lv s m (.seed C'))))))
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
    let (rho, sid) ← hash C' ld lv s (.rho V c); let A ← up (ask C' ld lv s (.a rho))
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
      let y ← if a = ld ∧ C' ∈ sent ld j then rest.set (slot C' ld j) <$> dealOf lv s m (.seed C') else pure rest
      let x := hide y (← up (base (.h (.pad p)))); pure (((ct, x), ← up (base (.h (.tag p x)))), s)
  | .take j i V ct => do
    let k ← kemOf lv s (← starOf s j); must (¬ Honest i); let s := { s with taken := j :: s.taken }
    (·, s) <$> match (parties G).find? fun a => Honest a ∧ (s.sent a j).map (·.1) = some ct with
      | some a => pairOf lv s a j V (number i)
      | none => up (base (.h (.pair (G.W.kem.dec k.2 ct) V (number i) (number j) ct)))
  | .kid a => do pure (← kidOf lv s a, { s with kidded := a :: s.kidded })
  | .ids a j => do
    must (Honest a ∧ Honest j ∧ a < j); (·, s) <$> bothF lv s a j (.id (256 * pairNumber a j) (← up (base (.h (.id (← got s.seen).2.2.1)))))
  | .vs a => do pure ((G.W.identity.gen (← keyOf lv s a).2).1, s)
  | .guessKid a d => do
    must (a ∉ s.kidded ∧ lv < 13); must ((← kidOf lv s a) = d); pure ((), { s with won := true })
  | .tries => do
    must (s.piece = none); let m ← starOf s ld; let sid := (← got s.seen).2.2.1
    let r ← if 10 ≤ lv then up (sample (pieceLaw G (List.finRange 64))) else do
      let key ← if 8 ≤ lv then up (cell (.pieceKey m sid)) else do up (base (.h (.pieceKey (← dealOf lv s m (.seed C')) sid C')))
      triesOf C' key sid (List.finRange 64) []
    pure (r.map (·.1), { s with piece := some r })
  | .image V ims => do
    must (s.image = none ∧ ims.length = (dealtBy ld).length); let E ← got (← got s.piece); let A := (← got s.seen).2.2.2
    let r : Dig × List Wide ← if 9 ≤ lv then (fun r => (r.1, List.ofFn r.2)) <$> up (sample (unif (Dig × (Fin (dealtBy ld).length → Wide)))) else do
      let (di, pad) ← up (base (.h (.image V ld (← siOf ld lv s V))))
      pure (di, List.zipWith Wide.xor (images C' ld ims (image A E.2)) (List.ofFn pad))
    pure (r, { s with image := some (V, ims.set ((dealtBy ld).idxOf C') (image A E.2), r) })
  | .guessSi x => do
    let V := (← got s.image).1; must (s.si = none ∧ lv < 13); must ((← siOf ld lv s V) = x); pure ((), { s with won := true })
  | .showSi l => do
    let (V, _, r) ← got s.image; must (s.si = none ∧ l ld = some r); let x ← siOf ld lv s V
    pure (x, { s with si := x, listed := l })
  | .opened x => do
    let V := (← got s.image).1; let l ← got s.listed; must (s.si = some (x ld))
    let o ← up (each G.n fun j => (fun r => (r.1, List.ofFn r.2)) <$> if dealtBy j = [] then pure 0 else read C' ld lv s (.image V j (x j)))
    must (∀ j, dealtBy j ≠ [] → (l j).map (·.1) = some (o j).1)
    let img ← got (unmask l fun j => (o j).2); must (∀ y ∈ s.img, y = img); pure (img, { s with img := img })
  | .load i E k => do
    let x ← got (← got s.piece); let img ← got s.img; let A := (← got s.seen).2.2.2; must (Honest i ∧ s.shares i = none)
    let E := if i ∈ C'.1 then E else update E C' x.2
    must ((∀ C ∈ held i, image A (E C) = img C) ∧ ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
    pure (true, { s with shares := update s.shares i (some (E, k)) })
  | .close i gid k seed => do
    let m ← starOf s ld; must (Honest i ∧ (i, gid) ∉ s.macs ∧ ∀ c ∈ s.closed, c.1 ≠ i)
    let b : Box ← if 1 ≤ lv then do
        let mac ← up (sample (unif Dig)); let y ← up (sample (unif (B (32 * G.width)))); pure (y.bytes.take (32 * secretLength i), mac)
      else do
        let ks ← if G.pairs then (others i).mapM fun j => if Honest j then pairKeyOf lv s (min i j) (max i j) else pure (k j) else pure []
        let xs ← (held i).mapM fun C => if C = C' then dealOf lv s m (.seed C') else pure (seed C)
        let secret := flat ((← rootOf lv s i) :: ks ++ xs); let mac ← up (cell (.seed i (.mac gid (number i) secret)))
        must ((i, mac) ∉ s.pads); pure (xorBytes secret (← up (cell (.seed i (.box mac)))).bytes, mac)
    pure (b, { s with closed := (i, gid, b.2) :: s.closed })
  | .name gid vs => do
    let img ← got s.img; let (_, rho, _, A) ← got s.seen; must (s.group = none ∧ (∀ i, Honest i → (s.shares i).isSome) ∧
      ∀ a j, Honest a → Honest j → a < j → (s.sent a j).isSome)
    let v ← (parties G).mapM fun j => if Honest j ∧ ¬ G.pairs then (fun k => some (G.W.identity.gen k.2).1) <$> keyOf lv s j else pure (vs j)
    pure ((), { s with group := some ⟨gid, rho, A, img, fun j => v.getD j none⟩ })
  | .request i l free x => do
    let g ← got s.group; let (E, k) ← got (s.shares i); let ks := (← keyOf lv s i).2
    let r := room (s.log.map (g.gid, ·)) g.gid
    let o ← up ((T.step g ⟨i, ks, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).via (serves lv s i k))
    pure ((o.1, o.2.2), { s with links := update s.links (i, l) o.2.1, log := o.2.2.map (i, ·) ++ s.log })
  | .quit => failure
/-- A refused call loses the game. Once the game is lost or won, each call other than an oracle call gets none and the
state stays. -/
def refuse (x : Op T) : Low T (Option x.Value × Box' T) := if s.lost ∨ s.won then pure (none, s) else
  (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> (act C' ld lv s x).run
/-- The answer to each call: an oracle call by ask, and any other by refuse. -/
def answer : (x : Op T) → Box' T → Low T (x.Reply × Box' T)
  | .pub z, s => (·, s) <$> ask C' ld lv s z
  | x@(.own ..), s | x@(.make ..), s | x@(.watch _), s | x@(.draw ..), s | x@(.deal ..), s | x@(.dealt ..), s | x@(.ek ..), s
  | x@(.dec ..), s | x@.coinDig, s | x@(.star _), s | x@(.toss ..), s | x@(.seen _), s | x@(.send ..), s | x@(.take ..), s
  | x@(.kid _), s | x@(.ids ..), s | x@(.vs _), s | x@(.guessKid ..), s | x@.tries, s | x@(.image ..), s | x@(.guessSi _), s
  | x@(.showSi _), s | x@(.opened _), s | x@(.load ..), s | x@(.close ..), s | x@(.name ..), s | x@(.request ..), s
  | x@.quit, s =>
    by subst_vars; exact refuse C' ld lv s _
/-- The box of secrets at the level lv, for the win c. The caller wins by an early guess or a repeated nonce (below level
13), or by a forgery under the named group in a game that is not lost. -/
def boxed (T : Signer G) (c : Win) : Game Unit (Op.Reply (T := T)) (Option Dealt.Output) :=
  Game.on (laws Ora.law Cell.law) (V := Below T)
    (do let x ← sample (unif (Key × Dig × Mat))
        pure ((), (⟨x.1, x.2.1, x.2.2, none, [], fun _ => none, [], none, [], none, fun _ => none, none, none, fun _ _ => none, [], [], [],
          none, none, none, none, none, fun _ => none, [], [], [], none, fun _ => T.empty, [], false, false⟩ : Box' T)))
    (answer C' ld lv) fun o s => if s.won then pure true else if s.lost then pure false else
      match o, s.group with
      | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
      | _, _ => pure false
end Rime.Mldsa87.Keygen
