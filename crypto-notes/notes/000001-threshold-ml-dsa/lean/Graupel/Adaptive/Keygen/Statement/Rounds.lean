import Graupel.Adaptive.Keygen.Statement.Cell
import Graupel.Adaptive.Keygen.Statement.Wired
import MoulinUnaided.Statement.EngineWire
/-! # Graupel with no dealer under adaptive corruption: all rounds on real messages

Rounds 0 to 22 run the engine's code as in Network, with the tosses of MoulinUnaided.Statement.Tosses. Round 0 lists the nonces, round 1
adds hash commitments to the pieces of three tosses, an echo carries the opening and one tag for each peer, and a toss is G at the
total of the pieces. Each party tests the last echo itself, takes the rows of its own run, and begins round 23 of Wire on the name,
the replies and the names of keys of this run. A fall shows the coins of all runs and the openings of the pieces, and it opens the
streams of all pairs with the fallen party.

*Tags.* The tags of rounds 0 to 22 are public, so the bound does not rest on these echoes and has no term for them. A party can pass
its last echo alone, and agreement among honest parties comes from the echoes of rounds 28, 30 and 31.
*No keys.* This game has no ML-KEM message, seed or key, no pair key, no hk and no key of coins. The secret streams of the later
rounds are read from a random function of their inputs before the hash, which a fall opens. The coordinator gives a name for the key
with each peer in the first reply, and the keys with fallen peers in the order to begin round 23. The layers write this function at
falls, and G at the openings of h, so a step from keys needs the PRF as a random oracle that the proof programs. Keyed does not
reach this game. The terms of Theorem B in proofs/adaptive-graupel.md for collisions of the hash, for the KEM and for a search for keys are not here, and the terms
for guesses are paid T times, where that theorem pays once.
*Ideal:* nonces are numbers of runs, the common string and the coins of the engine are uniform, and G reads the nonces with no hash. *Difference:* the replies on which round 23 begins do not list the empty reply to round 22.
*More than the protocol gives:* a reply that fails a test may come again, a listed nonce need not have started, the tag of a fallen
peer is not tested, one call of G gives all streams of a toss, openings have no pads, and the adversary names the pad on the field Ko.
*Less than the protocol gives:* a party goes on to round 23 once, where the specification lets it send round 23 in each run. So n
counts restarts in rounds 0 to 22 alone, a retry after a key bit 0 is not played, and the factor of Theorem B for many sessions is not here.
*Work.* Starts, tapes and looks at tags and secret streams meet no count. As written, a new call of G at a total draws and keeps 2 ^ 30.8 bytes, and each run of
all other parties draws 2 ^ 39.4 unused bytes at N = 128 (computed). The layer searches the table of G 3 n N times. So the terms have
content only for solvers that draw tosses by parts and keep an index. No claim counts the work of the engine's solvers. The limits
of MoulinUnaided.Statement.EngineWire, Network, Cell, Wire and Wired on the model and on work hold here too. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo Coins Body Piece scene)
open Graupel.Keygen.Links (Tools Part Lines CoinInput guesses)
open Graupel.Keygen.Whole (Held checks price)
open Graupel.Keygen.Program (layout rules single reduce rest draw Attacker)
open MoulinUnaided.EngineWire
open Net (Seat Base Heard Cells World Opens rivals heard named)
set_option exponentiation.threshold 512
variable (T N : ℕ)

/-! ## Names and oracles -/
abbrev Nonces := Seat N → ℕ ⊕ ℕ
/-- The functions of the later rounds on the engine's names and replies, and the encoding of a piece in the group of pads. The fields
pair and own are not run. -/
structure Joint : Type 1 where
  (KeyName W : Type) [neK : Inhabited KeyName] [addW : AddCommGroup W] [finW : Fintype W] (enc : Piece ≃ W)
  (hash : Nonces N ⊕ Digest × (Heard N ⊕ Part) → Digest) (group : Digest × Published → Digest) (record : RQ × (Party → Key) → Digest)
  (pair : Key → Keygen.Links.Input Digest Digest → Lines) (own : Digest → CoinInput → Keygen.Links.Coins)
attribute [instance] Joint.neK Joint.addW Joint.finW
variable {N} (J : Joint N)
@[reducible] def Joint.late : Tools := 
  { J with Name := Nonces N, Past := Heard N, neN := ⟨fun _ => .inr 0⟩ }
/-- The three tosses of a session, whose views are the replies so far. The first reply lists the commitments. In the ideal form of
MoulinUnaided.Statement.Tosses the parties of L commit late. -/
@[reducible] def Joint.plan (L : Finset (Seat N)) : Tosses.Plan where
  S := Nonces N × Echo
  Id := Seat N
  κ := Net.Digest N
  M := Piece
  W := J.W
  Rnd := Piece
  Fp := Piece
  V := Coins (Base N)
  U := Unit
  enc := J.enc
  μ := unif _
  ν := .pure ()
  who _ := univ
  late _ := L
  seeded _ := False
  list s d j := let l := d.getLast?.elim [] (·.aux j); let k := 2 * Echo.number s.2; (l.getD k 0, J.enc (l.getD (k + 1) 0))
  N := N
  few _ := (card_fin N).le
  among _ := subset_univ _
/-- A call of G, a commitment, an opening, or the tests on all openings with the toss. -/
abbrev Toss := Tosses.Call (J.plan ∅)
/-- A tag: the key, the echo, the sender, the receiver, the replies and the listed value. -/
abbrev Tag := (J.KeyName × Seat N × Seat N) × Echo × Seat N × Seat N × Net.Digest N × List ℕ

/-! ## The channel code of a run -/
/-- What a run keeps for its channels: its first message, the nonces, the names of keys, and the value that it listed last. -/
structure Line where
  (first : Body (Base N)) (nonces : Option (Nonces N)) (names : Party → J.KeyName) (listed : List ℕ)
/-- The engine's fields, the listed commitments or opening, and the tags. -/
structure Message (N : ℕ) where (body : Body (Base N)) (listed : List ℕ) (tags : Seat N → Key)
section
variable {J} {Q : Type} {R : Q → Type} (tag : Tag J → Prog Q R Key) (C : Finset Party) (l : Line J) (i : Seat N)
def tags (e : Echo) (d : Net.Digest N) (x : List ℕ) : Prog Q R (Seat N → Key) :=
  each N fun j => if j ≠ i then tag ((l.names (Seat.party j), min i j, max i j), e, i, j, d, x) else pure 0
def tested (e : Echo) (d : Net.Digest N) (x : Seat N → List ℕ) (t : Seat N → Key) : Prog Q R Prop := (∀ j, · j) <$> each N fun j : Seat N =>
  if j ≠ i ∧ j.party ∉ C then (· = t j) <$> tag ((l.names j.party, min i j, max i j), e, j, i, d, x j) else pure True
end

/-! ## The game -/
variable (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)
/-- A call of the later rounds, a start, the list of nonces, a reply (the first one names the keys), the last echo, a call of G, a look at a tag, and
the coins and the openings of a fallen party. -/
inductive Move
  | late (x : Wire.Call J.late T N F) | start (j : Seat N) | begin (j : Seat N) (i : ℕ) (ns : Nonces N)
  | reply (j : Seat N) (i : ℕ) (r : Heard N) (held : Cells) (tags : Seat N → Key) (names : Party → J.KeyName)
  | pass (j : Seat N) (i : ℕ) (tags : Seat N → Key)
  | hash (x : Tosses.Hash (J.plan ∅)) | look (z : Tag J) | tape (j : Seat N) | opening (s : Nonces N × Echo) (j : Seat N)
abbrev Move.Ans : Move T J F → Type
  | late x => x.Ans J.late T N F | start _ | pass .. => Bool | begin .. | reply .. => Option (Message N) | hash x => x.Ans
  | look _ => Option Key | tape _ => List ℕ | opening .. => Option Piece
/-- The runs, their lines, and the run on which each party went on. -/
structure Front where (world : World N) (lines : Seat N → ℕ → Line J) (went : Party → Option (Line J × Net.Digest N))
def Front.start : Front J := ⟨⟨fun _ => [], [], fun _ => [], false⟩, fun _ _ => ⟨{}, none, default, []⟩, fun _ => none⟩
variable {J} in
def Front.put (u : Front J) (w : World N) (j : Seat N) (i : ℕ) (l : Line J) : Front J :=
  { u with world := w, lines := update u.lines j (update (u.lines j) i l) }
/-- The rows that party j keeps from a run. -/
def rows (s : Crs (Base N)) (j : Seat N) (k : Net.Ends N) : Held := k.out.elim 0 fun out =>
  Keygen.Program.held (Keygen.Program.unlisted (out.held.map ((scene (rules N N ∅ 0 0) s (Net.task _)).share j k.σ)))
/-- The later rounds, the tosses, the tags, a party's own steps in the engine, and the entry of its rows into round 23. -/
structure Parts {Q : Type} (R : Q → Type) where
  (later : (x : Wire.Call J.late T N F) → Prog Q R (x.Ans J.late T N F)) (toss : (x : Toss J) → Prog Q R x.Ans) (tag : Tag J → Prog Q R Key)
  (begin : Seat N → ℕ → World N → Prog Q R (Option (Body (Base N)) × World N))
  (goes : Seat N → ℕ → Heard N → Moulin.Engine.Got (Base N) → Net.Run N → World N → Prog Q R (Option (Body (Base N)) × World N))
  (enter : Seat N → ℕ → Net.Ends N → Prog Q R Unit)
section
variable {T J F} {Q : Type} {R : Q → Type} (P : Parts T J F R) (C : Finset Party)
/-- After a step of run i of party j to the message m and the world w: the opening and the tags of its echo. -/
def emit (u : Front J) (j : Seat N) (i : ℕ) (l : Line J) (ns : Nonces N) (d : Net.Digest N) (y : Option (Body (Base N)) × World N) :
    Prog Q R (Option (Message N) × Front J) := do
  let e := (y.2.runs j)[i]?.bind fun b => if b.kept.isSome then some .final else b.wait.bind (·.1)
  let x ← (e.filter Opens).elim (pure []) fun e => ([ZMod.val ·]) <$> P.toss (.reveal (ns, e) j d)
  let t ← e.elim (pure 0) fun e => tags P.tag l j e d x
  pure (y.1.map (⟨·, x, t⟩), u.put y.2 j i { l with listed := x })
/-- The moves, while the parties of C have fallen. -/
def moves : (x : Move T J F) → Front J → Prog Q R (x.Ans T J F × Front J)
  | .late (.order i (.begin _ _ _ keys)), u => (u.went i).elim (pure (none, u)) fun y =>
      (·, u) <$> P.later (.order i (.begin (y.1.nonces.getD default) y.2 y.1.names keys))
  | .late (.seat ..), u => pure ((), u)
  | .late x, u => (·, u) <$> P.later x
  | .start j, u => let i := (u.world.runs j).length
      if j.party ∈ C ∨ n ≤ i then pure (false, u) else
      (fun r => (r.1.isSome, u.put r.2 j i { u.lines j i with first := r.1.getD {} })) <$> P.begin j i (u.world.fresh j)
  | .begin j i ns, u => let l := u.lines j i
      if j.party ∈ C ∨ l.nonces.isSome ∨ ns j ≠ .inl i ∨ (u.world.runs j).length ≤ i then pure (none, u) else do
      let a ← P.toss (.commit (ns, .one) j); let b ← P.toss (.commit (ns, .two) j); let c ← P.toss (.commit (ns, .three) j)
      let x := [a, b, c].flatMap fun y => [y.1.val, (J.enc.symm y.2).val]
      pure (some ⟨l.first, x, 0⟩, u.put u.world j i { l with nonces := ns, listed := x })
  | .reply j i r held t names, u => let l := u.lines j i
    ((u.world.runs j)[i]?.bind fun a => a.wait.bind fun y => l.nonces.map (a, y.1, ·)).elim (pure (none, u)) fun (a, e, ns) =>
      let r := { r with nonces := if a.dg = [] then ns else r.nonces }
      if j.party ∈ C ∨ r.aux j ≠ l.listed then pure (none, u) else do
      if ¬ (← e.elim (pure True) fun e => tested P.tag C l j e a.dg r.aux t) then pure (none, u) else
      (← (e.filter Opens).elim (pure (some ((0, 0, 1, 0), ()))) fun e =>
        P.toss (.read (ns, e) a.dg fun k => ((r.aux k).headD 0 : ℕ))).elim (pure (none, u)) fun x =>
        P.goes j i r ⟨r.body, held, 0, x.1, 0, none⟩ a u.world >>=
          emit P u j i { l with names := if a.dg = [] then names else l.names } ns (r :: a.dg)
  | .pass j i t, u => ((u.world.runs j)[i]?.bind fun a => a.kept.map (a, ·)).elim (pure (false, u)) fun (a, k) =>
      if j.party ∈ C ∨ (u.went j.party).isSome then pure (false, u) else do
      if ¬ (← tested P.tag C (u.lines j i) j .final a.dg (fun _ => []) t) then pure (false, u) else
      (fun _ => (true, { u with went := update u.went j.party (u.lines j i, a.dg) })) <$> P.enter j i k
  | .hash x, u => (·, u) <$> P.toss (.G x)
  | .look z, u => if z.2.2.1 ≠ z.2.2.2.1 then (fun y => (some y, u)) <$> P.tag z else pure (none, u)
  | .tape j, u => pure (if j.party ∈ C then u.world.tape j else [], u)
  | .opening s j, u => if j.party ∈ C then (fun y => (some y, u)) <$> P.toss (.reveal s j []) else pure (none, u)
/-- The same, with the fallen parties read from the replies. -/
def tracked (x : Move T J F) (u : Front J × Finset Party) : Prog Q R (x.Ans T J F × Front J × Finset Party) :=
  (fun r => (r.1, r.2, match x, r.1 with | .late (.fall i), some _ => insert i u.2 | _, _ => u.2)) <$> moves n P u.2 x u.1
end
/-- The oracles of the later rounds and the tags, with the tosses left open. -/
abbrev Below := (Wire.Cell J.late ⊕ Tag J) ⊕ Toss J
abbrev Below.Ans : Below J → Type := Two (Two (Wire.Cell.Ans J.late) fun _ => Key) (Tosses.Call.Ans _)
/-- The parties' own code, over the later rounds. -/
def own (s : Crs (Base N)) : Parts T J F (Two (Wire.Call.Ans J.late T N F) (Below.Ans J)) :=
  ⟨fun x => call (Sum.inl x), fun x => call (Sum.inr (Sum.inr x)), fun z => call (Sum.inr (Sum.inl (Sum.inr z))),
    fun j i w => sample (Net.begin N s j i w), fun j i r x a w => sample (Net.goes N j i r x a w),
    fun j _ k => call (R := Two (Wire.Call.Ans J.late T N F) (Below.Ans J)) (.inl (.seat j.party (rows s j k)))⟩
def cells {α : Type} (p : Wire.Code J.late α) : Prog (Below J) (Below.Ans J) α := p.via fun z => call (Sum.inl (Sum.inl z))
/-- The later rounds of Wire, in which seat hands rows to a party. -/
def below : (x : Wire.Call J.late T N F ⊕ Below J) → Wire.Stage J.late T N F →
    Prog (Below J) (Below.Ans J) (Two (Wire.Call.Ans J.late T N F) (Below.Ans J) x × Wire.Stage J.late T N F)
  | .inl (.seat j x), (b, s, v) => pure ((), b, update s j { s j with held := x, round := 22 }, v)
  | .inl x, v => cells J (Wire.answer J.late T N loads F (.inl x) v)
  | .inr z, v => (·, v) <$> call z
abbrev Adversary := Crs (Base N) → Prog (Move T J F) (Move.Ans T J F) (Forgery types)
/-- The game with the tosses left open. -/
def opened (A : Adversary T J F) : Prog (Below J) (Below.Ans J) Prop := do
  let s ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← ((A s).serve (tracked n (own T J F s)) (.start J, ∅)).serve (below T J loads F) (false, Keygen.Links.Seat.blank,
    (⟨default, 0, fun _ => none⟩, fun _ => ∅), ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])
  let (_, s, _, g, l) := r.2
  cells J (((∃ i, (s i).round = 32) ∧ ·) <$> Wire.onAsk J.late (onQuery ((model F T N).forged 4 (c.new T N F l) r.1.1 g)))
/-- **The chance that A forges** under the key of the last store, with real commitments and tosses. -/
def forge (A : Adversary T J F) : ℝ := (Env.random (laws (Wire.Cell.law J.late) fun _ => unif Key)).Pr (Prod.fst <$>
  (opened T J loads F c n A).serve (fun | .inl z, t => (·, t) <$> call z | .inr x, t => sample (Tosses.host true x t)) (.init _))

/-! ## The layer for one party -/
variable (h : Seat N)
/-- The later protocol of the static game: the real code, where the engine hands rows to h alone. -/
abbrev after := single (Wire.cellHost J.late T N h.party loads F c)
abbrev Static := Moulin.Engine.Move (rest (after T J loads F c h) N N (rivals N h) 0).face
/-- The tosses in which h may commit late, real or ideal. -/
def tossed (real : Bool) : (x : Toss J) → Tosses.State (J.plan {h}) → PMF (x.Ans × Tosses.State (J.plan {h})) :=
  let H := Tosses.host (P := J.plan {h}) real
  fun | .G (.commit s j r) => H (.G (.commit s j r)) | .G (.toss s m) => H (.G (.toss s m)) | .G (.crs m) => H (.G (.crs m))
      | .commit s j => H (.commit s j) | .reveal s j d => H (.reveal s j d) | .read s d r => H (.read s d r)
abbrev Upper := Static T J loads F c h ⊕ Tag J
abbrev Upper.Ans : Upper T J loads F c h → Type := Two Moulin.Engine.Move.Reply fun _ => Key
/-- These tosses in the layer. When h opens its piece, the value is the toss that h drew in the static game. -/
def tossing : (x : Upper T J loads F c h ⊕ Toss J) → Tosses.State (J.plan {h}) →
    Prog (Upper T J loads F c h) (Upper.Ans T J loads F c h) (Two (Upper.Ans T J loads F c h) (Tosses.Call.Ans _) x × Tosses.State (J.plan {h}))
  | .inl x, z => (·, z) <$> call x
  | .inr (.reveal s j d), z => match z.vowed (s, j) with
    | some (y, none) => do
      let v ← call (R := Upper.Ans T J loads F c h) (.inl (.coin s.2 (named N h d)))
      sample (Tosses.opening (P := J.plan {h}) s j d y (v.elim (0, 0, 1, 0) (Net.coins ·.1)) () z)
    | _ => sample (tossed J h false (.reveal s j d) z)
  | .inr x, z => sample (tossed J h false x z)
abbrev Under := Prog (Upper T J loads F c h ⊕ Toss J) (Two (Upper.Ans T J loads F c h) (Tosses.Call.Ans _))
def static (x : Static T J loads F c h) : Under T J loads F c h x.Reply := call (Sum.inl (Sum.inl x))
/-- A reply that is never read, since the static game answers each call of the later rounds. -/
def unread : (x : Wire.Call J.late T N F) → x.Ans J.late T N F
  | .move x => refusal T N F x | .stream (.projection _) | .stream (.claims _) | .stream (.forms _) | .hash _ => 0
  | .order .. | .fall _ | .look _ => none | .seat .. => ()
def onward (x : Wire.Call J.late T N F) : Under T J loads F c h (x.Ans J.late T N F) :=
  (fun r : Option (x.Ans J.late T N F) => r.getD (unread T J F x)) <$> static T J loads F c h (.base (.inl x))
/-- After a step of h on the digest d, the layer reads which echo h sends, as Net.watch does. -/
def watch (i : ℕ) (d : Net.Digest N) (w : World N) (m : Moulin.Engine.Seen (Net.setup N (rivals N h))) :
    Under T J loads F c h (Option (Body (Base N)) × World N) := do
  let e := (← static T J loads F c h .look)[i]?.bind (·.2.2); let ended ← static T J loads F c h (.coin .final (named N h d))
  pure (m.elim (none, w.put h i ⟨d, none, none⟩ none) fun m => (some (Net.body m.1),
    if ended.isSome then w.put h i ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩ (some .final)
    else w.put h i ⟨d, some (e, fun _ => failure), none⟩ e))
/-- The steps of h go to the static game. The layer runs all other parties itself. -/
def far (s : Crs (Base N)) : Parts T J F (Two (Upper.Ans T J loads F c h) (Tosses.Call.Ans (J.plan ∅))) :=
  ⟨onward T J loads F c h, fun x => call (Sum.inr x), fun z => call (Sum.inl (Sum.inr z)),
    fun j i w => if j ≠ h then sample (Net.begin N s j i w) else static T J loads F c h (.start h (Net.task _)) >>= watch T J loads F c h i [] w,
    fun j i r x a w => if j ≠ h then sample (Net.goes N j i r x a w) else
      static T J loads F c h (.reply i (heard h r) x.held 0) >>= watch T J loads F c h i (r :: a.dg) w,
    fun j i k => if j ≠ h then onward T J loads F c h (.seat j.party (rows s j k)) else (fun _ => ()) <$> static T J loads F c h (.pass i ())⟩
/-- The adversary in the static game. -/
def cell (A : Adversary T J F) : Attacker (after T J loads F c h) N N (rivals N h) 0 := fun y => let s := Net.string y.2
  aside (fun _ => unif Key) ((·.1.1) <$>
    ((A s).serve (tracked n (far T J loads F c h s)) (.start J, ∅)).serve (tossing T J loads F c h) (.init _))
/-- The forger after the ideal key generation: the engine's simulator around the cell, and the layer of Wired around both. -/
def forger (A : Adversary T J F) : After.Adversary After.ideal F T N := Solo.forger T N F c h.party
  (Wire.wired J.late T N h.party loads F c false (reduce (after T J loads F c h) N N (rivals N h) 0 n (cell T J loads F c n h A)))

/-! ## The claims -/
/-- A makes qH calls of oracles and streams, q calls of G in all rounds, M other calls of the later rounds with the last echoes, and
m orders to runs of the engine and looks at openings at most. -/
structure Counted (A : Adversary T J F) (qH q M m : ℕ) : Prop where
  oracles : ∀ s, Law.Calls (fun | .late x => Wire.isOracle J.late T N F (.inl x) | _ => false) (A s) qH
  hashes : ∀ s, Law.Calls (fun | .late (.hash _) | .hash _ => true | _ => false) (A s) q
  later : ∀ s, Law.Calls (fun | .late x => Wire.isMessage J.late T N F (.inl x) | .pass .. => true | _ => false) (A s) M
  early : ∀ s, Law.Calls (fun | .begin .. | .reply .. | .opening .. => true | _ => false) (A s) m
/-- Guessed openings, late or colliding commitments, and totals that were read before. -/
def tosses (q m : ℕ) : ℝ := 6 * (q + 390 * m) ^ 2 / 2 ^ 512
/-- A claim on all committees, adversaries and counts. -/
def Always (p : ∀ T N (J : Joint N) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Count) (_ : ℕ),
    Adversary T J F → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N J loads E F c n A qH q M m, 2 ≤ T → T ≤ N → N ≤ 128 → Counted T J F A qH q M m → p T N J loads E F c n A qH q M m
/-- **The split.** -/
def Splits : Prop := Always fun T N J loads _ F c n A _ q _ m => forge T J loads F c n A ≤ ∑ h : Seat N with h.val < T,
  ((((rest (after T J loads F c h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 n)).chance (cell T J loads F c n h A) + tosses q m)
/-- The calls and other moves of each forger after the ideal key generation. -/
def Costs : Prop := Always fun T N J loads _ F c n A qH _ M _ => ∀ h, After.Bounded F T N (forger T J loads F c n h A) (qH + 6 * M) (M + 1)
/-- **All rounds on real messages**, for a bound b after the ideal key generation. -/
def Holds (b : Net.Bound) : Prop := Always fun T N J loads E F c n A qH q M m => ∀ ε, 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε →
  forge T J loads F c n A ≤ ∑ h : Seat N with h.val < T,
    let ρ := rules N N (rivals N h) 0 n; let P := (draw (after T J loads F c h) N N (rivals N h) 0).after layout; let B := cell T J loads F c n h A
    tosses q m + P.trapdoorTerms ρ B + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (P.hidingTerms ρ B + guesses q M +
      checks (qH + 6 * M) + price (b T N F c ε (forger T J loads F c n h A) (qH + 6 * M) (M + 1)))
/-- The same with the generator's term and the key-only term replaced by standard problems. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, Holds (Net.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Net.replaced x (advStock passes pre S))
end Graupel.Adaptive.Keygen.Rounds
