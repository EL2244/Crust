import Flurry.Model.Party
import Flurry.Statement.Strong
import Common.Tools.Coupled
import ShortLived.Draw
/-! # The model's steps play the game of shared keys

Flurry.Model.Party holds the steps of a party as functions (the model), and no claim ties them to code. Here an attacker plays against those steps, in the plain
form: it holds the values that steps give back
by their numbers, and sends each request with the party that acts. A short wrapper, lift, turns the attacker into a
player of Flurry.Statement.Game. The claims on steps (Passes to Answers) say that step by step both sides give one reply and related states, and Starts says
that the empty states are related and that the tables agree. They are premises, and no theorem proves them. From them follow CarriesAt, Carries and Secure,
which carry the bound of the game over. Rare, Counts, Hashes, Met and Laws are proved without them. Other files read the definitions.

- *Pair keys and vouches* are ideal in the last claims, as in the game. The claims on steps speak of every rule that gives pair keys and of every signer of vouches.
- *Oracles.* The steps call the points of Flurry.Model.Point. read answers each point that a plain step calls from one
  point of the game, and gameOracle goes the other way. The claims on steps speak of each pair of tables that agree.
- *Lives.* The game ties a nonce to the number of its key, and the model to the key's life: the digest of its offer, or
  the invitation of an entered process. The two differ only if two states of one party have one life (Clash).
- *The gated form* and adaptive corruption are outside. The gated steps are no moves here, so a key with gated terms
  never signs.
- *The cap.* At most U offers are opened, as in the game.
- *The set-up.* No claim here reads Pair, Join or the check of a certificate, and no claim carries the bound of the full game (Setup.Unforgeable) to them.
  Flurry.Model.BridgeSetup has a wrapper for the full game and counts its calls. The attacker plays the coordinator.
- *Bytes.* The claims here speak of the game's typed oracles. No claim carries them to an attacker that calls G and H on bytes, or to values read off the one stream of G.
- *Draws.* The specification (specs/flurry.md) reads its draws off G, from a seed and the own pair key. Laws gives their laws on a uniform stream. No claim
  prices the step from fresh hidden seeds to fresh draws. Derived, the step for seeds that the attacker names, rests on the
  own pair key alone. It is open, and no form of it is stated on bytes or for the full set-up. It asks that no two draws, of one party or of two, share all fields
  beside the own key (the label, the seed and the rest). Then one call of G tests one own key, and the term is q/2^256.
  Fields shared by several parties would let one call test all their keys. The specification's inputs hold the party's number, or
  for a nonce the key's life. A repeated seed alone repeats no draw, since the epoch and the counts enter too. A draw
  repeats with a repeat of seed, epoch, count and salt, or with a copied state, which the application has to avoid.
- *The matrix.* Every game here draws ρ and A uniform and independent of each other and of G and H. The specification sets ρ = G(flurry/rho; domain) and A =
  ExpandA(ρ); no claim states that step. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Finset Function
open Nilas (Committee Terms formatted)

/-! ## The model's setting -/
/-- A list, the cap on opened offers, and the corrupt places, counted from 0. Its hash is lh below. -/
structure Scene where (L : Committee Bytes) (U : ℕ) (C : Finset (Fin L.n))
def Scene.Ok (W : Scene) : Prop := W.L.Ok ∧ #W.C < W.L.t
/-- The weights before the first zero, which the sampler uses. -/
def used (ws : List ℕ) : List ℕ := ws.takeWhile (· ≠ 0)
/-- The sampler's distribution for two lists of weights. -/
def drawLaw (ws ws' : List ℕ) : PMF Pair := ShortLived.Draw.pair (used ws) (used ws')
/-- The game's setting on the model's rows, peak and sampler. -/
abbrev Scene.G (W : Scene) : Setting :=
  ⟨W.L.n, W.L.t, W.U, 640, W.C, ShortLived.Draw.spread pieceWeights.1, ShortLived.Draw.spread pieceWeights.2,
    drawLaw pieceWeights.1 pieceWeights.2, fun d => let r := rowOf d
      ⟨r.bits, r.budget, r.R, ShortLived.Draw.spread r.y1, ShortLived.Draw.spread r.y2, drawLaw r.y1 r.y2⟩⟩
variable {W : Scene} {α : Type} {w : ℕ} (lh : Dig)
abbrev Seat (W : Scene) := Party W.G

/-! ## Values of the model as values of the game -/
/-- The model counts parties from 1. -/
def num (j : Seat W) : ℕ := j.val + 1
def In (W : Scene) (r : ℕ) : Prop := 1 ≤ r ∧ r ≤ W.L.n
def seat (W : Scene) (r : ℕ) : Option (Seat W) :=
  if e : In W r then some ⟨r - 1, by have := e.1; have := e.2; show r - 1 < W.L.n; omega⟩ else none
/-- The entry of party r in a row. -/
def pick [Zero α] (v : Seat W → α) (r : ℕ) : α := (seat W r).elim 0 v
def seats (W : Scene) (D : List ℕ) : Finset (Seat W) := {j | num j ∈ D}
def listed (D : Finset (Seat W)) : List ℕ := (List.range' 1 W.L.n).filter fun r => ∃ j ∈ D, num j = r
/-- Values in the order of a list of parties, as a row with 0 at all other parties. -/
def byParty (W : Scene) [Zero α] (D : List ℕ) (v : List α) : Seat W → α :=
  fun j => if num j ∈ D then v.getD (D.idxOf (num j)) 0 else 0
def cutTo (n : ℕ) (x : Bytes) : Fin n → Fin 256 := fun i => x.getD i 0
def termsOf (x : Bytes) : Terms :=
  ⟨Nat.ofDigits 256 ((x.take 8).map Fin.val), Nat.ofDigits 256 (((x.drop 8).take 8).map Fin.val), x.drop 17⟩
def toVouch (W : Scene) (x : Head) : Vouch W.G := ⟨seats W x.D, x.kid, x.pk, x.terms.bytes⟩
/-- The string that a maker signs for a vouch of the game. -/
def spoken (r : Vouch W.G) : Bytes := List.ofFn lh ++ setBytes (listed r.D) ++ List.ofFn r.kid ++ r.pk ++ r.terms
/-- The makers and the vouch that such a string names. -/
def heard (W : Scene) (v : Bytes) : List ℕ × Vouch W.G :=
  let d := (v.getD 64 0).val; let D := ((v.drop 65).take d).map Fin.val
  (D, ⟨seats W D, cutTo 64 (v.drop (65 + d)), (v.drop (129 + d)).take 1952, v.drop (2081 + d)⟩)
/-- A head and its digests as a decoder gives them. -/
def Shaped (W : Scene) (x : Head) (ds : List Dig) : Prop :=
  Quorum W.L x.D ∧ Fit W.L x.terms ∧ x.pk.length = 1952 ∧ ds.length = x.D.length
/-- What Reveal binds: key, μ, signers, their digests, salt and the sum as numbers. -/
structure Content where (kid : Dig) (mu : Bytes) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 6 ℕ)
def numbers {b : ℕ} (x : Pad b) : Vec 6 ℕ := fun i => (x i).val
def content {b : ℕ} (x : Bound b) : Content := ⟨x.kid, x.mu, x.req.S, x.req.ds, x.req.salt, numbers x.req.sum⟩
def Content.request (W : Scene) (c : Content) : Flurry.Request W.G :=
  ⟨c.kid, c.mu, List.ofFn c.salt, seats W c.S, byParty W c.S c.ds, fun i => (0, c.sum i)⟩

/-! ## Oracles -/
abbrev Below (W : Scene) := Prog (Bytes ⊕ GIn W.G) (Flurry.Low W.G)
def ask (x : GIn W.G) : Below W x.Ans := call (Sum.inr x)
def atOne [Zero α] (i : ℕ) (k : Seat W → Below W α) : Below W α := (seat W i).elim (pure 0) k
def atTwo [Zero α] (i j : ℕ) (k : Seat W → Seat W → Below W α) : Below W α := atOne i fun i => atOne j (k i)
/-- The game gives one rotation for each of the N parties, and the model's steps read no more. -/
def wide (w : Seat W → ZMod 512) : Words := fun k => pick w (k.val + 1)
/-- The answer at a point of the model, from one point of the game. Points of the gated form, and points that name a party
outside the list in a field of its own, get 0. In a set such a number is dropped. -/
def read (W : Scene) : (x : Point) → Below W x.Ans
  | .h y => call (Sum.inl y)
  | .share h i op => atOne i fun i => (fun o => (o.1, plain o.2)) <$> ask (.commit (.piece (.ofFn h) i) op)
  | .deal K h i j d => atTwo i j fun i j => ask (.pair K (.deal (.ofFn h) i j d))
  | .key h D ds salt τ => ask (.key ⟨.ofFn h, seats W D, byParty W D ds, .ofFn salt, τ.bytes⟩)
  | .turn kid => wide <$> ask (.turn kid)
  | .agree K kid i j sum => atTwo i j fun i j => ask (.pair K (.tag kid i j (.agree (ofPlain sum))))
  | .keep K i v ds F => atOne i fun i => ask (.pair K (.keep i (.ofFn lh) (heard W v).2 (byParty W (heard W v).1 ds) F))
  | .gift K kid i j nu γ => atTwo i j fun i j => ask (.pair K (.tag kid i j (.gift nu γ)))
  | .nonce b kid i label op => if label = [] then
      atOne i fun i => (fun o => (o.1, lowPart b o.2)) <$> ask (.commit (.token kid i) op) else pure 0
  | .spin kid mu S ds salt => wide <$> ask (.spin kid mu (.ofFn salt) (seats W S) (byParty W S ds))
  | .bind b kid mu label S ds salt sum ct => if label = [] then
      ask (.bind b ⟨kid, mu, .ofFn salt, seats W S, byParty W S ds, full sum⟩ ct) else pure 0
  | .mask K kid β i j => atTwo i j fun i j => ask (.pair K (.mask kid β i j))
  | .pairKey s h i j => atTwo i j fun i j => ask (.pair s (.key (.ofFn h) i j))
  | .label .. => pure 0 | .cover .. => pure 0 | .content .. => pure 0 | .gate .. => pure 0 | .confirm .. => pure 0
/-- The points that the plain steps of this list call, with those of Pair and Join. -/
def Plain (W : Scene) : Point → Prop
  | .h _ | .turn _ => True
  | .share h i _ => h = lh ∧ In W i
  | .deal _ h i j _ | .pairKey _ h i j => h = lh ∧ In W i ∧ In W j
  | .key h D ds _ τ => h = lh ∧ Quorum W.L D ∧ ds.length = D.length ∧ Fit W.L τ
  | .agree _ _ i j _ | .gift _ _ i j _ _ | .mask _ _ _ i j => In W i ∧ In W j
  | .keep _ i v ds _ => In W i ∧ ∃ x, Shaped W x ds ∧ v = x.statement lh
  | .nonce b _ i label _ => b ≤ 23 ∧ In W i ∧ label = []
  | .spin _ _ S ds _ => Quorum W.L S ∧ ds.length = S.length
  | .bind b _ _ label S ds .. => b ≤ 23 ∧ label = [] ∧ Quorum W.L S ∧ ds.length = S.length
  | .label .. | .cover .. | .content .. | .gate .. | .confirm .. => False
/-- The part of an answer that steps read: the first N rotations, and every other answer whole. -/
def readPart (W : Scene) : (x : Point) → x.Ans → x.Ans
  | .turn _, w => fun k => if k.val < W.L.n then w k else 0
  | .spin .., w => fun k => if k.val < W.L.n then w k else 0
  | _, v => v
abbrev Tables := (x : Point) → x.Ans
abbrev GameTables (W : Scene) := (x : Bytes ⊕ GIn W.G) → Flurry.Low W.G x
/-- The model's tables f and the game's tables o give one answer at each point that a plain step calls. -/
def Agree (f : Tables) (o : GameTables W) : Prop := 
  ∀ x, Plain lh W x → fixed o (read lh W x) = .pure (readPart W x (f x))
/-- The tables f with one pad for each nonce: the pad at the bits of its key id, whose low bits serve every other width. The
game names a nonce's point without its width, and so does the specification's input to G; but its pads at two widths are
b-bit fields of one stream and do not nest, so the bridge reads each key id at one width (see Starts). -/
def nested (bits : Dig → ℕ) (f : Tables) : Tables
  | .nonce b kid i label op => let v := f (.nonce (bits kid) kid i label op); (v.1, lowPart b (full v.2))
  | x => f x
/-- The game's tables that the model's tables give, if each key id has one width. -/
def gameOracle (W : Scene) (bits : Dig → ℕ) (f : Tables) : GameTables W
  | .inl y => f (.h y)
  | .inr (.commit (.piece _ i) op) => let v := f (.share lh (num i) op); (v.1, ofPlain v.2)
  | .inr (.commit (.token kid i) op) => let v := f (.nonce (bits kid) kid (num i) [] op); (v.1, full v.2)
  | .inr (.key k) => f (.key lh (listed k.D) ((listed k.D).map (pick k.ds)) (cutTo 32 k.salt) (termsOf k.terms))
  | .inr (.turn kid) => fun j => f (.turn kid) (Fin.ofNat 128 j)
  | .inr (.spin kid mu salt S L) => fun j =>
      f (.spin kid mu (listed S) ((listed S).map (pick L)) (cutTo 32 salt)) (Fin.ofNat 128 j)
  | .inr (.bind b q ct) =>
      f (.bind b q.kid q.mu [] (listed q.S) ((listed q.S).map (pick q.L)) (cutTo 32 q.salt) (lowPart b q.sum) ct)
  | .inr (.pair K (.deal _ i j d)) => f (.deal K lh (num i) (num j) d)
  | .inr (.pair K (.keep i _ r ds F)) => f (.keep K (num i) (spoken lh r) ((listed r.D).map (pick ds)) F)
  | .inr (.pair K (.mask kid β i j)) => f (.mask K kid β (num i) (num j))
  | .inr (.pair K (.tag kid i j (.agree sum))) => f (.agree K kid (num i) (num j) (plain sum))
  | .inr (.pair K (.tag kid i j (.gift nu γ))) => f (.gift K kid (num i) (num j) nu γ)
  | .inr (.pair s (.key _ i j)) => f (.pairKey s lh (num i) (num j))

/-! ## The game played on the model's steps -/
/-- A value that a step gave back. A key stands with its head, and a nonce with the number of the value that made it. -/
inductive Held
  | offer (o : Offer) | opened (o : Opened) | key (k : Key) (x : Head) | nonce (κ : ℕ) (n : Nonce)
  | bound (κ d : ℕ) (b : Bound (rowOf d).bits)
/-- The values by number, the count of opened offers, the named pair keys, and the history: the party and the life of each
offer and each entered key, the heads for which parties gave a vouch, and each Reveal that passed, with party, the string
of the key's head and the formatted message. -/
structure Table (W : Scene) where
  (next opens : ℕ) (held : ℕ → Option Held) (named : Seat W → Seat W → Tag) (life : ℕ → Option (ℕ × Dig))
  (vouched : List (ℕ × Head)) (revealed : List (ℕ × Bytes × Bytes × Content))
def Table.empty : Table W := ⟨0, 0, fun _ => none, 0, fun _ => none, [], []⟩
def Table.put (T : Table W) (n : ℕ) (v : Option Held) : Table W := { T with held := update T.held n v }
def Table.add (T : Table W) (v : Held) : Table W := { T.put T.next v with next := T.next + 1 }
def Table.born (T : Table W) (v : Held) (l : ℕ × Dig) : Table W := { T.add v with life := update T.life T.next l }
/-- Two states of one party have one life. -/
def Table.Clash (T : Table W) : Prop := ∃ m n, m ≠ n ∧ (T.life m).isSome ∧ T.life m = T.life n
/-- The attacker calls the hashes, names pair keys, and sends a decoded request (none if it is malformed) to party i,
with the numbers of the values that the step takes. Commit on an opened offer is commitEarly. -/
inductive Move (W : Scene)
  | g (x : GIn W.G) | h (y : Bytes) | name (i : Seat W) (p : Seat W → Tag) | offer (i : Seat W)
  | «open» (i : Seat W) (κ : ℕ) (req : Option (List ℕ × List Dig × Salt × Vec 6 Fq × Bytes)) (makers : List ℕ) (τ : Terms)
  | finish (i : Seat W) (κ : ℕ) (req : Option (List Seed × List Tag × Vec 5 Fq))
  | enter (i : Seat W) (x : Head) (ds : List Dig) (e : Option (Vec 5 Fq)) (tag : Tag) (τ : Terms)
  | give (i : Seat W) (κ : ℕ) (req : Option (ℕ × Dig × ℕ)) (taker amount : ℕ)
  | take (i : Seat W) (κ : ℕ) (req : Option (List (ℕ × ℕ × Tag)))
  | commit (i : Seat W) (κ : ℕ)
  | reveal (i : Seat W) (κ n : ℕ) (req : Option (List ℕ × List Dig × Salt × Vec 6 ℕ)) (ctx M : Bytes)
  | answer (i : Seat W) (κ n : ℕ) (ops : Option (List Seed))
abbrev Move.Value : Move W → Type
  | g x => x.Ans | h _ => Out | name .. => Unit | offer _ => Dig × Vec 6 Fq × List (Vec 5 Fq)
  | «open» .. => Except Abort (Seed × List Tag) | finish .. => Except Abort (Bytes × Tag) | enter .. => Except Abort Dig
  | give .. => Except Abort Tag | take .. => Except Abort Unit | commit .. => Except Abort (Dig × Vec 6 ℕ)
  | reveal .. => Except Abort Seed | answer .. => Except Abort (Vec 5 Fq)
/-- The reply is none if the call cannot be made: the party is corrupt, a number holds no such value, the cap is reached,
or Enter's head is none that the decoder gives. The decoder's refusals read the bytes alone and change no value. -/
abbrev Move.Reply (x : Move W) : Type := Option x.Value
def Move.isHash : Move W → Bool | g _ | h _ => true | _ => false
def Move.isDraw : Move W → Bool | offer _ | commit .. | enter .. => true | _ => false
def Move.isReveal : Move W → Bool | reveal .. => true | _ => false
/-- What a step draws: a piece or a nonce with its opening, or an invitation. -/
abbrev Draw := Pair × Seed × Dig
abbrev High (W : Scene) := Two Point.Ans (GIn.Ans (G := W.G))
def code (p : Code α) : Act (Table W) (High W) α := up (p.via fun x => call (Sum.inl x))
/-- A rule that gives party i its key for party j, from the named keys. -/
abbrev Pairing (W : Scene) := (Seat W → Seat W → Tag) → Seat W → Seat W → Tag
section Play
variable (a : Rho × Mat) (pair : Pairing W) (sign : Seat W → Bytes → P (Option Bytes))
/-- Each request runs the model's step on the draw d. A value that the step consumes leaves the table in every case. A
bound nonce of a key with another number of makers is refused, as its life is another. -/
def run (d : Draw) : (x : Move W) → Act (Table W) (High W) x.Value
  | .g x => up (call (Sum.inr x))
  | .h y => code (hashH y)
  | .name i p => modify fun T => { T with named := update T.named i p }
  | .offer i => do
    let T ← get; test (i ∉ W.C)
    let r ← code (offer ⟨W.L, lh, a⟩ (pick (pair T.named i)) (num i) d.1 d.2.1)
    set (T.born (.offer r.1) (num i, r.1.cm)); pure r.2
  | .open i κ req makers τ => do
    let T ← get; test (i ∉ W.C)
    let some (.offer o) := T.held κ | need none
    let req := req.filter fun q => q.2.1.length = q.1.length
    match ← code («open» ⟨W.L, lh, a⟩ (pick (pair T.named i)) (num i) o req makers τ) with
    | .error e => set (T.put κ none); pure (.error e)
    | .ok (y, r) => test (T.opens < W.U); set { T.put κ (some (.opened y)) with opens := T.opens + 1 }; pure (.ok r)
  | .finish i κ req => do
    let T ← get; test (i ∉ W.C)
    let some (.opened o) := T.held κ | need none
    let req := req.filter fun q => q.1.length = o.D.length ∧ q.2.1.length = o.D.length - 1
    match ← code (finish ⟨W.L, lh, a⟩ (pick (pair T.named i)) (num i) (fun m => (sign i m).via hashH) o req) with
    | .error e => set (T.put κ none); pure (.error e)
    | .ok (k, r) =>
      let pk ← code do pkOf ⟨W.L, lh, a⟩ o.D o.ds ((req.map (·.1)).getD []) (← G (.turn o.kid)) o.sum
      let x : Head := ⟨o.D, o.kid, pk.getD [], o.terms⟩
      set { T.put κ (some (.key k x)) with vouched := (num i, x) :: T.vouched }; pure (.ok r)
  | .enter i x ds e tag τ => do
    let T ← get; test (i ∉ W.C ∧ Shaped W x ds)
    match ← code (enter ⟨W.L, lh, a⟩ (pick (pair T.named i)) (num i) x ds e tag τ d.2.2) with
    | .error e => pure (.error e)
    | .ok (k, nu) => set (T.born (.key k x) (num i, nu)); pure (.ok nu)
  | .give i κ req taker amount => do
    let T ← get; test (i ∉ W.C)
    let some (.key k x) := T.held κ | need none
    let r ← code (give ⟨W.L, lh, a⟩ (pick (pair T.named i)) (num i) k req taker amount)
    set (T.put κ (some (.key r.2 x))); pure r.1
  | .take i κ req => do
    let T ← get; test (i ∉ W.C)
    let some (.key k x) := T.held κ | need none
    let r ← code (takeGifts ⟨W.L, lh, a⟩ (pick (pair T.named i)) (num i) k req)
    set (T.put κ (some (.key r.2 x))); pure r.1
  | .commit i κ => do
    let T ← get; test (i ∉ W.C)
    let (v, r) : Held × Except Abort (Nonce × Dig × Vec 6 ℕ) ← (match T.held κ with
      | some (.key k x) => (fun r => (.key r.2 x, r.1.map fun y => (y.1, y.2.1, numbers y.2.2))) <$>
          code (commit ⟨W.L, lh, a⟩ (num i) k d.1 d.2.1)
      | some (.opened o) => (fun r => (.opened r.2, r.1.map fun y => (y.1, y.2.1, numbers y.2.2))) <$>
          code (commitEarly ⟨W.L, lh, a⟩ (num i) o d.1 d.2.1)
      | _ => need none)
    match r with
    | .error e => set (T.put κ v); pure (.error e)
    | .ok y => set ((T.put κ v).add (.nonce κ y.1)); pure (.ok y.2)
  | .reveal i κ n req ctx M => do
    let T ← get; test (i ∉ W.C)
    let some (.key k x) := T.held κ | need none
    let some (.nonce _ y) := T.held n | need none
    let q := (req.filter fun q => q.2.1.length = q.1.length).map fun q => ⟨q.1, q.2.1, q.2.2.1, fun j => q.2.2.2 j⟩
    match ← code (reveal ⟨W.L, lh, a⟩ (num i) k y q ctx M) with
    | (.error e, k') => set ((T.put n none).put κ (some (.key k' x))); pure (.error e)
    | (.ok (b, op), k') =>
      set { (T.put n (some (.bound κ _ b))).put κ (some (.key k' x)) with
        revealed := (num i, x.statement lh, formatted ctx M, content b) :: T.revealed }
      pure (.ok op)
  | .answer i κ n ops => do
    let T ← get; test (i ∉ W.C)
    let some (.key k x) := T.held κ | need none
    let some (.bound _ m b) := T.held n | need none
    if e : m = k.D.length then
      let r ← code (answer ⟨W.L, lh, a⟩ (pick (pair T.named i)) (num i) k (e ▸ b)
        (ops.filter fun o => o.length = b.req.S.length))
      set ((T.put n none).put κ (some (.key r.2 x))); pure r.1
    else set (T.put n none); pure (.error .key)
/-- The weights of what a request draws: those of the key's row for a nonce, and else those of a piece. -/
def weights (T : Table W) : Move W → List ℕ × List ℕ
  | .commit _ κ => let d := match T.held κ with | some (.key k _) => k.D.length | some (.opened o) => o.D.length | _ => 0
    ((rowOf d).y1, (rowOf d).y2)
  | _ => pieceWeights
/-- A step on fresh draws. -/
def host (x : Move W) (T : Table W) : Prog (Point ⊕ GIn W.G) (High W) (x.Reply × Table W) := do
  let d ← if x.isDraw then sample (do pure (← drawLaw (weights T x).1 (weights T x).2, ← unif Seed, ← unif Dig)) else pure 0
  (run lh a pair sign d x).run T
end Play

/-! ## The wrapper -/
/-- The public part of a value: its party, and what the tests on a request read. -/
inductive Seen
  | offer (i : ℕ) (cm : Dig) | opened (i : ℕ) (D : List ℕ) (gated : Bool)
  | key (i : ℕ) (D : List ℕ) (gated invited : Bool) | nonce (κ : ℕ) (cm : Dig) | bound (κ : ℕ) (S : List ℕ)
def Held.seen : Held → Seen
  | .offer o => .offer o.owner.2.2 o.cm | .opened o => .opened o.owner.2.2 o.D o.counters.gated
  | .key k _ => .key k.owner.2.2 k.D k.counters.gated k.invitation.isSome
  | .nonce κ n => .nonce κ n.cm | .bound κ _ b => .bound κ b.req.S
structure Notes where (next : ℕ) (seen : ℕ → Option Seen)
def Notes.put (N : Notes) (n : ℕ) (v : Option Seen) : Notes := { N with seen := update N.seen n v }
def Notes.add (N : Notes) (v : Seen) : Notes := { N.put N.next v with next := N.next + 1 }
/-- The wrapper calls the game, and asks for the signature on the vouch of the key with a number. -/
abbrev Up (W : Scene) := Two (Call.Reply (G := W.G)) fun _ : ℕ => Option (Option Bytes)
def core (x : Call W.G) : Act Notes (Up W) (Option x.Value) := up (call (Sum.inl x))
/-- Drops the value with the number n and refuses. -/
def refuse (n : ℕ) (e : Abort) : Act Notes (Up W) (Except Abort α) := do modify (·.put n none); pure (.error e)
/-- The wrapper's answer to each request. It makes the tests that read public values alone, sends the game's calls, and
reads the kind of a refusal off the call that the game refused. It holds no secret and never looks at the game's state. -/
def sim : (x : Move W) → Act Notes (Up W) x.Value
  | .g x => do need (← core (.g x))
  | .h y => do need (← core (.h y))
  | .name i p => do need (← core (.name i p))
  | .offer i => do
    let r ← need (← core (.offer (.ofFn lh) i)); modify (·.add (.offer (num i) r.1.1))
    pure (r.1.1, plain r.1.2, (places W.L (num i) false).map (pick r.2))
  | .open i κ req makers τ => do
    test (i ∉ W.C)
    let some (.offer j cm) := (← get).seen κ | need none
    if j ≠ num i then refuse κ .key else
    let some (D, ds, salt, sum, tail) := req.filter fun q => q.2.1.length = q.1.length | refuse κ .malformed
    if ¬ (num i ∈ D ∧ Quorum W.L D ∧ D = makers) then refuse κ .set
    else if ds[D.idxOf (num i)]? ≠ some cm then refuse κ .ownCommitment
    else if ¬ (Fit W.L τ ∧ tail = List.ofFn lh ++ τ.bytes) then refuse κ .terms else
    let op ← need (← core (.open κ ⟨.ofFn lh, seats W D, byParty W D ds, .ofFn salt, τ.bytes⟩ (ofPlain sum)))
    let tags ← each W.L.n fun j => if num (W := W) j ∈ D ∧ j ≠ i then do need (← core (.agree κ j)) else pure 0
    modify (·.put κ (some (.opened j D (Gated τ)))); pure (.ok (op, (D.filter (· ≠ num i)).map (pick tags)))
  | .finish i κ req => do
    test (i ∉ W.C)
    let some (.opened j D gated) := (← get).seen κ | need none
    if j ≠ num i then refuse κ .key else
    let some (ops, tags, e) := req.filter fun q => q.1.length = D.length ∧ q.2.1.length = D.length - 1
      | refuse κ .malformed
    let some v ← core (.finish κ (byParty W D ops) e) | refuse κ .opening
    let some _ ← core (.check κ (byParty W (D.filter (· ≠ j)) tags)) | refuse κ .agreement
    let some σ ← need (← up (call (Sum.inr κ))) | refuse κ .identity
    modify (·.put κ (some (.key j D gated false))); pure (.ok (σ, v))
  | .enter i x ds e tag τ => do
    test (i ∉ W.C ∧ Shaped W x ds)
    if num i ∉ x.D then pure (.error .set) else if x.terms ≠ τ then pure (.error .terms) else
    let some e := e | pure (.error .malformed)
    let some nu ← core (.enter (.ofFn lh) i (toVouch W x) (byParty W x.D ds) e tag) | pure (.error .share)
    modify (·.add (.key (num i) x.D (Gated τ) true)); pure (.ok nu)
  | .give i κ req taker γ => do
    test (i ∉ W.C)
    let some (.key j D ..) := (← get).seen κ | need none
    if j ≠ num i then pure (.error .key) else
    let some (taker', nu, γ') := req | pure (.error .malformed)
    if giftLimit ≤ γ then pure (.error .malformed) else if taker' ≠ taker ∨ γ' ≠ γ then pure (.error .terms)
    else if taker ∉ D then pure (.error .set) else
    let some tag ← core (.give κ (← need (seat W taker)) nu γ) | pure (.error .budget)
    pure (.ok tag)
  | .take i κ req => do
    test (i ∉ W.C)
    let some (.key j D gated invited) := (← get).seen κ | need none
    if j ≠ num i then pure (.error .key) else
    let some es := req | pure (.error .malformed)
    if ¬ GiversFit D es then pure (.error .malformed) else if ¬ invited then pure (.error .invitation) else
    let J := es.map (·.1)
    let _ ← need (← core (.take κ (seats W J) (byParty W J (es.map (·.2.1))) (byParty W J (es.map (·.2.2)))))
    modify (·.put κ (some (.key j D gated false))); pure (.ok ())
  | .commit i κ => do
    test (i ∉ W.C)
    let (j, D, gated) ← (match (← get).seen κ with
      | some (.key j D gated _) | some (.opened j D gated) => pure (j, D, gated)
      | _ => need none)
    if j ≠ num i then pure (.error .key) else if gated then pure (.error .form) else
    let r ← need (← core (.commit κ)); modify (·.add (.nonce κ r.1))
    pure (.ok (r.1, numbers (lowPart (rowOf D.length).bits r.2)))
  | .reveal i κ n req ctx M => do
    test (i ∉ W.C)
    let some (.key j D ..) := (← get).seen κ | need none
    let some (.nonce κ' cm) := (← get).seen n | need none
    if κ' ≠ κ ∨ j ≠ num i then refuse n .key else if 255 < ctx.length then refuse n .malformed else
    let some (S, ds, salt, sum) := req.filter fun q => q.2.1.length = q.1.length | refuse n .malformed
    if ¬ (Quorum W.L S ∧ (∀ l ∈ S, l ∈ D) ∧ j ∈ S) then refuse n .set
    else if ds[S.idxOf j]? ≠ some cm then refuse n .ownCommitment else
    let some op ← core (.reveal κ n (.ofFn salt) (seats W S) (byParty W S ds)
      (full (b := (rowOf D.length).bits) fun l => sum l) (formatted ctx M)) | refuse n .budget
    modify (·.put n (some (.bound κ S))); pure (.ok op)
  | .answer i κ n ops => do
    test (i ∉ W.C)
    let some (.key j ..) := (← get).seen κ | need none
    let some (.bound κ' S) := (← get).seen n | need none
    if κ' ≠ κ ∨ j ≠ num i then refuse n .key else
    let some ops := ops.filter fun o => o.length = S.length | refuse n .malformed
    let some r ← core (.answer n (byParty W S ops)) | refuse n .opening
    let some z := r.1 | refuse n .budget
    modify (·.put n none); pure (.ok z)
/-- The game below the wrapper: the parties' code, and a vouch followed by the signature on its string. -/
def under (a : Rho × Mat) (sign : Seat W → Bytes → P (Option Bytes)) :
    (x : Call W.G ⊕ ℕ) → Mem W.G × Secrets W.G → Below W (Up W x × Mem W.G × Secrets W.G)
  | .inl x => (step (real a.2) a.1 a.2 x).run
  | .inr κ => OptionT.run (m := StateT _ (Below W)) do
    step (real a.2) a.1 a.2 (.vouch κ); let y ← need (← mem).vouched.head?
    up ((sign y.1 (formatted vouchContext (spoken lh y.2))).via fun z => call (Sum.inl z))

/-! ## Related states -/
/-- The game's key k has this owner, these makers, key id and terms. -/
def Names (a : Rho × Mat) (k : Flurry.Key W.G) (w : Owner) (D : List ℕ) (kid : Dig) (τ : Terms) : Prop :=
  w = me ⟨W.L, lh, a⟩ (num k.i) ∧ k.i ∉ W.C ∧ k.grp = List.ofFn lh ∧ k.D = seats W D ∧ Quorum W.L D ∧ num k.i ∈ D ∧ k.kid = kid ∧
  k.terms = τ.bytes ∧ Fit W.L τ
/-- The reserves of the bound nonces of the key κ, which Answer may pay back. -/
def Table.reserved (T : Table W) (κ : ℕ) : ℕ := ∑ n ∈ range T.next, match T.held n with
  | some (.bound κ' _ b) => if κ' = κ then reserve W.L.t b.req.S.length else 0 | _ => 0
/-- The value with the number n is the game's state with that number. H is the table of the hash H. -/
def Matches (a : Rho × Mat) (H : Bytes → Out) (T : Table W) (m : Mem W.G) (s : Secrets W.G) (n : ℕ) : Held → Prop
  | .offer x => ∃ j body, j ∉ W.C ∧ x.owner = me ⟨W.L, lh, a⟩ (num j) ∧ m.offers n = some ⟨.ofFn lh, j, x.cm, body⟩ ∧
      s.seed n = x.op ∧ T.life n = some (num j, x.cm)
  | .opened x => ∃ k ∈ m.keys n, Names lh a k x.owner x.D x.kid x.terms ∧ k.ds = byParty W x.D x.ds ∧
      x.ds.length = x.D.length ∧ k.made ∧ k.sum = ofPlain x.sum ∧ k.done = none ∧ k.nu = none ∧
      k.budget = firstBudget W.L.t x.D.length (rowOf x.D.length).budget ∧ T.reserved n = 0 ∧
      T.life n = some (num k.i, x.counters.life)
  | .key x y => ∃ k ∈ m.keys n, Names lh a k x.owner x.D x.kid y.terms ∧ y.D = x.D ∧ y.kid = x.kid ∧ k.checked ∧
      (∃ tag, k.done = some (y.pk, tag)) ∧ x.tr = take 64 (H y.pk) ∧ s.F n = x.F ∧ k.nu = x.invitation ∧
      k.budget = x.budget ∧ T.life n = some (num k.i, x.counters.life) ∧
      ∀ j, x.budget j + T.reserved n ≤ if x.invitation.isSome then 0 else 2 ^ 63
  | .nonce κ x => ∃ k ∈ m.keys κ, ∃ sw, m.tokens n = some ⟨κ, x.cm, sw, none⟩ ∧ x.party = num k.i ∧ x.kid = k.kid ∧
      s.seed n = x.op ∧ s.y n = modq x.y ∧ T.life κ = some (num k.i, x.life)
  | .bound κ d x => ∃ k ∈ m.keys κ, ∃ cm sw, m.tokens n = some ⟨κ, cm, sw, some ((content x).request W)⟩ ∧ d = #k.D ∧
      x.kid = k.kid ∧ x.label = [] ∧ Quorum W.L x.req.S ∧ x.req.ds.length = x.req.S.length ∧ num k.i ∈ x.req.S ∧
      x.place = x.req.S.idxOf (num k.i) ∧ s.y n = modq x.y ∧ T.life κ = some (num k.i, x.life)
/-- The table of values, the wrapper's notes and the game's state belong together. The game may hold states that the
table has dropped. Each vouch of the table is one of the game, and each Reveal of the game is one of the table. -/
structure Rel (a : Rho × Mat) (pair : Pairing W) (H : Bytes → Out) (T : Table W) (N : Notes) (m : Mem W.G)
    (s : Secrets W.G) : Prop where
  counts : m.next = T.next ∧ N.next = T.next ∧ m.opened.length = T.opens
  keys : m.named = T.named ∧ s.pair = fun m => pair m.named
  notes : N.seen = fun n => (T.held n).map Held.seen
  held : ∀ n, ∀ v ∈ T.held n, Matches lh a H T m s n v
  fresh : ∀ n, T.next ≤ n → T.held n = none ∧ T.life n = none ∧ m.offers n = none ∧ m.keys n = none ∧ m.tokens n = none
  apart : (∀ n, (m.offers n).isSome → m.keys n = none) ∧ ¬ T.Clash
  vouched : ∀ y ∈ T.vouched, (∃ j, num j = y.1 ∧ (j, toVouch W y.2) ∈ m.vouched) ∧ Quorum W.L y.2.D ∧ y.2.pk.length = 1952
  revealed : ∀ y ∈ m.revealed, ∃ c : Content, (num y.1, spoken lh y.2.1, y.2.2.1, c) ∈ T.revealed ∧ y.2.2.2 = c.request W ∧
    Quorum W.L c.S ∧ c.ds.length = c.S.length ∧ ∀ i, c.sum i < 2 ^ 23

/-! ## The claims on steps, which are premises -/
/-- The tables of the played game: the steps read f, and the attacker's own calls of G read the game's tables. -/
def both (f : Tables) (o : GameTables W) : (x : Point ⊕ GIn W.G) → High W x
  | .inl x => f x | .inr x => o (.inr x)
/-- At tables that agree and from related states, the model's step and the wrapper over the game give one reply and
related states, unless the step makes two lives equal: each test of the first outcome is at most the test of the second.
So each such outcome that the model's step can have, the game can have too. -/
def Simulates (x : Move W) : Prop := ∀ (lh : Dig) (a : Rho × Mat) (pair : Pairing W) (sign : Seat W → Bytes → P (Option Bytes))
    (f : Tables) (o : GameTables W), Agree lh f o → ∀ T N m s, Rel lh a pair (fun y => o (.inl y)) T N m s →
  Coupled (fun r r' => r.2.Clash ∨ r.1 = r'.1.1 ∧ Rel lh a pair (fun y => o (.inl y)) r.2 r'.1.2 r'.2.1 r'.2.2) 1 0
    (fixed (both f o) (host lh a pair sign x T)) (fixed o (((sim lh x).run N).serve (under lh a sign) (m, s)))
def Passes (W : Scene) : Prop :=
  (∀ x, Simulates (W := W) (.g x)) ∧ (∀ y, Simulates (W := W) (.h y)) ∧ ∀ i p, Simulates (W := W) (.name i p)
def Offers (W : Scene) : Prop := ∀ i, Simulates (W := W) (.offer i)
def Opens (W : Scene) : Prop := ∀ i κ req makers τ, Simulates (W := W) (.open i κ req makers τ)
def Finishes (W : Scene) : Prop := ∀ i κ req, Simulates (W := W) (.finish i κ req)
def Enters (W : Scene) : Prop := ∀ i x ds e tag τ, Simulates (W := W) (.enter i x ds e tag τ)
def Gives (W : Scene) : Prop := ∀ i κ req taker amount, Simulates (W := W) (.give i κ req taker amount)
def Takes (W : Scene) : Prop := ∀ i κ req, Simulates (W := W) (.take i κ req)
def Commits (W : Scene) : Prop := ∀ i κ, Simulates (W := W) (.commit i κ)
def Reveals (W : Scene) : Prop := ∀ i κ n req ctx M, Simulates (W := W) (.reveal i κ n req ctx M)
def Answers (W : Scene) : Prop := ∀ i κ n ops, Simulates (W := W) (.answer i κ n ops)
/-- The empty states are related. Any tables of the model, read with one width for each key id, agree with the game's
tables that they give, and keep their answers at that width. The model's calls read one width for each key id: the key id
G(flurry/key; h, D, ds, salt, terms) fixes the makers D and so the row, and an entered head passes only on the party's own
keep tag over that head, so two widths at one key id need a collision of 64-byte digests or a forged keep tag
(`Flurry.OneRow`). For N ≤ 10 all rows have 11 bits and the case cannot arise. -/
def Starts (W : Scene) : Prop :=
  (∀ lh a (pair : Pairing W) H, Rel lh a pair H .empty ⟨0, fun _ => none⟩ .empty ⟨fun m => pair m.named, 0, 0, 0⟩) ∧
  ∀ lh bits f, Agree lh (nested bits f) (gameOracle lh W bits f) ∧ ∀ kid i label op, bits kid ≤ 23 →
    nested bits f (.nonce (bits kid) kid i label op) = f (.nonce (bits kid) kid i label op)

/-! ## The bound carries over, given the claims on steps -/
/-- A head, the key in it, a formatted message and m signatures, for an m up to w. -/
structure Claimed (w : ℕ) where (head : Head) (pk : PK) (msg : Bytes) (m : ℕ) (few : m ≤ w) (sig : Fin m → Sig)
abbrev Attacker (W : Scene) (w : ℕ) := Rho → Mat → Prog (Move W) Move.Reply (Claimed w)
/-- The requests on the message that all honest signers bound under the head with the string v, so under its makers, key
id, key and terms. Only requests with an honest signer count, as in the game. -/
def Table.complete (T : Table W) (v msg : Bytes) : Set Content :=
  {c | Quorum W.L c.S ∧ (∃ i : Seat W, num i ∈ c.S ∧ i ∉ W.C) ∧
    ∀ i : Seat W, num i ∈ c.S → i ∉ W.C → (num i, v, msg, c) ∈ T.revealed}
/-- The signatures differ and pass under the key in the head, whose makers are T or more rising parties and whose string
an honest party signed, and they outnumber the requests on the message under that string that all honest signers bound.
Under another ρ the attacker names the matrix. -/
def Won (a : Rho × Mat) (c : Claimed w) (ok : Prop) (T : Table W) : Prop :=
  ok ∧ Injective c.sig ∧ c.head.pk = c.pk.encode ∧ (c.pk.rho = a.1 → c.pk.A = a.2) ∧ Quorum W.L c.head.D ∧
  (∃ y ∈ T.vouched, y.2.statement lh = c.head.statement lh) ∧ (T.complete (c.head.statement lh) c.msg).encard < c.m
/-- Ideal pair keys: the named key for a corrupt party, and else the pair's own key from p. -/
def ideal (p : Seat W → Seat W → Tag) : Pairing W := fun named i j => if j ∈ W.C then named i j else p (min i j) (max i j)
/-- An ideal vouch is an entry in the history, so the signature is empty. -/
def noted : Seat W → Bytes → P (Option Bytes) := fun _ _ => pure (some [])
/-- The played game at a matrix and at pair keys. The event E reads whether the attacker won, and the last table. -/
def played (E : Prop → Table W → Prop) (a : Rho × Mat) (p : Seat W → Seat W → Tag) (ℬ : Attacker W w) :
    Prog (Point ⊕ GIn W.G) (High W) Prop := do
  let (c, T) ← (ℬ a.1 a.2).serve (host lh a (ideal p) noted) .empty
  let ok ← each c.m fun i => verify (fun y => call (Sum.inl (Point.h y))) c.pk c.msg (c.sig i)
  pure (E (Won lh a c (∀ i, ok i) T) T)
/-- The model's points are read off the game's oracles. -/
def lower : (x : Point ⊕ GIn W.G) → Below W (High W x) | .inl x => read lh W x | .inr x => ask x
/-- The probability of an event on random oracles, a uniform matrix with its seed, and uniform pair keys. -/
def overall (game : Rho × Mat → (Seat W → Seat W → Tag) → Prog (Point ⊕ GIn W.G) (High W) Prop) : ℝ :=
  Pr (aside GIn.law do
    let A ← sample (unif Mat); let p ← sample (unif _); let rho ← sample (unif Rho)
    (game (rho, A) p).via (lower lh))
/-- The probability that the attacker wins. -/
def chance (ℬ : Attacker W w) : ℝ := overall lh fun a p => played lh (fun won _ => won) a p ℬ
/-- **The reduction.** It runs the attacker once under the wrapper, and hands in its output. -/
def lift (ℬ : Attacker W w) : Player W.G (Strong.Many W.G w) := fun rho A => do
  let (c, _) ← ((ℬ rho A).serve (fun x => (sim lh x).run) ⟨0, fun _ => none⟩).via fun
    | .inl x => call x
    | .inr κ => (fun r : Option Unit => r.map fun _ => some []) <$> call (Call.vouch κ)
  pure ⟨toVouch W c.head, c.pk, c.msg, c.m, c.few, c.sig⟩
/-- The game of Flurry.Statement.Strong at a matrix and at pair keys. -/
def gameAt (a : Rho × Mat) (p : Seat W → Seat W → Tag) (𝒜 : Player W.G (Strong.Many W.G w)) : Below W Prop := do
  let (x, s) ← (𝒜 a.1 a.2).serve (fun x => (step (real a.2) a.1 a.2 x).run) (.empty, ⟨(pairKey · p), 0, 0, 0⟩)
  let (r, s') ← Strong.readingAll (real a.2) a.2 (fun x ok _ m _ => Strong.Beyond x ok m) a.1 x s.2; pure (r s.1 s')
/-- At all tables that agree (the model's own tables agree once read at one width for each key id, as Starts says), the
attacker wins with no two equal lives at most as often as its lift wins. -/
def CarriesAt (W : Scene) : Prop := ∀ lh (f : Tables) (o : GameTables W), Agree lh f o → ∀ a p w (ℬ : Attacker W w),
  fixed (both f o) (played lh (fun won T => won ∧ ¬ T.Clash) a p ℬ) True ≤ fixed o (gameAt a p (lift lh ℬ)) True
/-- At most qS requests, of which at most qD draw and at most v ask for a Reveal. -/
def Asks (ℬ : Attacker W w) (qS qD v : ℕ) : Prop :=
  ∀ rho A, (ℬ rho A).Calls (!·.isHash) qS ∧ (ℬ rho A).Calls Move.isDraw qD ∧ (ℬ rho A).Calls Move.isReveal v
abbrev Follows (r : Rules) (ℬ : Attacker W w) : Prop := r.Bounds Move.isHash fun i : Rho × Mat => ℬ i.1 i.2
/-- Two lives are equal only if two fresh openings are, or two answers of 64 bytes. -/
def Rare (W : Scene) : Prop := ∀ lh w (ℬ : Attacker W w) qS qD v, Asks ℬ qS qD v →
  overall lh (fun a p => played lh (fun _ T => T.Clash) a p ℬ) ≤ qD ^ 2 / 2 ^ 384
/-- On random oracles the attacker wins at most as often as its lift, but for equal lives. -/
def Carries (W : Scene) : Prop := ∀ lh w (ℬ : Attacker W w) qS qD v, Asks ℬ qS qD v →
  chance lh ℬ ≤ Strong.odds (lift lh ℬ) Strong.Beyond + qD ^ 2 / 2 ^ 384
/-- The wrapper sends at most N + 1 calls for a request, and the rules on hash calls pass through it. -/
def Counts (W : Scene) : Prop := ∀ lh w (ℬ : Attacker W w) qS qD v r,
  (Asks ℬ qS qD v → Sends (lift lh ℬ) ((W.L.n + 1) * qS) qD v) ∧ (Follows r ℬ → Obeys (r.under id 0) (lift lh ℬ))
/-- The wrapper passes each hash call on as it is, with no draw and no change of its notes, and makes none of its own: the
reduction calls the hashes at most as often as the attacker. -/
def Hashes (W : Scene) : Prop := ∀ lh,
  (∀ x N, (sim lh (.g x)).run N = (·, N) <$> call (R := Up W) (.inl (.g x))) ∧
  (∀ y N, (sim lh (.h y)).run N = (·, N) <$> call (R := Up W) (.inl (.h y))) ∧
  ∀ w (ℬ : Attacker W w) rho A q, (ℬ rho A).Calls Move.isHash q → (lift lh ℬ rho A).Calls Call.isHash q
/-- The model's rows and sampler meet the premises of the bound, with widths of 25 and 6 left to a piece, and its nonces
are wide, so that their deferral costs no term of MLWE. -/
def Met (W : Scene) : Prop := W.G.Fit (1 / 2 ^ 77) ∧ W.G.Keeps 25 6 ∧ W.G.Wide
/-- **The model's plain steps are unforgeable** in the one-more sense of Strong.lean (a win is more distinct signatures on a message than requests on it that
all honest signers bound; this is no SUF-CMA claim), with ideal pair keys and vouches, on fresh draws, for
each list hash lh that is fixed before ρ. The specification's list hash reads ρ, and SecureList (Flurry.Model.BridgeList) covers
it. It is proved from Starts and the claims on steps, which are premises. The bound is stated at any rules r, but it is read for classical attackers alone: that
the solvers in its lattice terms
are quantum programs around a quantum attacker is proved for the full set-up (Setup.Solvers), and not for lift. -/
def Secure (W : Scene) : Prop := ∀ lh w (ℬ : Attacker W w) qS qD v r, Asks ℬ qS qD v → Follows r ℬ →
  chance lh ℬ ≤ Strong.terms (1 / 2 ^ 77) 25 6 (lift lh ℬ) ((W.L.n + 1) * qS) qD v (r.under id 0) + qD ^ 2 / 2 ^ 384

/-! ## Open: draws that come from a seed -/
/-- The bytes of G that a draw may read: an opening, then 4,096 bytes for each weight of each of 11 polynomials. -/
abbrev Stream := Fin (48 + 4096 * 6 * 11) → Fin 256
def byteAt (x : Stream) (k : ℕ) : Fin 256 := if e : k < 48 + 4096 * 6 * 11 then x ⟨k, e⟩ else 0
/-- n polynomials from place a: each coefficient adds a base draw of 16 bytes for each weight. -/
def polysAt (n : ℕ) (ws : List ℕ) (x : Stream) (a : ℕ) : Vec n ℤ := fun i => ∑ m ∈ range (used ws).length,
  ws.getD m 0 * ShortLived.Draw.signed (ShortLived.Draw.num fun b =>
    byteAt x (a + 4096 * (used ws).length * (i.val / 256) + 4096 * m + 16 * (i.val % 256) + b))
/-- The draw that a stream gives: the pair after the opening, the opening, and the first 64 bytes as an invitation. -/
def drawn (w : List ℕ × List ℕ) (x : Stream) : Draw :=
  ((polysAt 5 w.1 x 48, polysAt 6 w.2 x (48 + 4096 * (used w.1).length * 5)), fun i => byteAt x i, fun i => byteAt x i)
/-- On a uniform stream the pair and the opening are independent with the game's distributions, and an invitation is uniform.
The invitation begins with the opening's bytes, and no step reads both. -/
def Laws : Prop := ∀ w : List ℕ × List ℕ, w.1.length ≤ 6 → w.2.length ≤ 6 →
  (fun x => ((drawn w x).1, (drawn w x).2.1)) <$> unif Stream = (do pure (← drawLaw w.1 w.2, ← unif Seed)) ∧
  (fun x => (drawn w x).2.2) <$> unif Stream = unif Dig
/-- An input of G for a draw: the party's own pair key, and all other fields with the label and the caller's seed. -/
abbrev Source := Tag × Bytes
def Move.actor : Move W → Option (Seat W) | .offer i | .commit i _ | .enter i .. => some i | _ => none
abbrev Seeded (W : Scene) := Two (fun x : Move W × Bytes => x.1.Reply) fun _ : Source => Stream
/-- The attacker names the other fields of each draw, its seed among them, and may call G at such inputs. -/
abbrev Seeder (W : Scene) (w : ℕ) := Rho → Mat → Prog ((Move W × Bytes) ⊕ Source) (Seeded W) (Claimed w)
/-- The played game on derived draws. The attacker wins only if no two draws take the same fields. -/
def seeded (a : Rho × Mat) (p : Seat W → Seat W → Tag) (ℬ : Seeder W w) :
    Prog ((Point ⊕ GIn W.G) ⊕ Source) (Two (High W) fun _ => Stream) Prop := do
  let (c, T, l) ← (ℬ a.1 a.2).serve (fun
    | .inl (x, y), (T, l) => do
      let d ← x.actor.elim (pure 0) fun i => drawn (weights T x) <$> call (Sum.inr (p i i, y))
      let r ← ((run lh a (ideal p) noted d x).run T).via fun z => call (Sum.inl z)
      pure (r.1, r.2, x.actor.elim l fun _ => y :: l)
    | .inr y, s => (·, s) <$> call (Sum.inr y)) (Table.empty, ([] : List Bytes))
  let ok ← each c.m fun i => verify (fun y => call (Sum.inl (Sum.inl (Point.h y)))) c.pk c.msg (c.sig i)
  pure (Won lh a c (∀ i, ok i) T ∧ l.Nodup)
/-- The same with G a random oracle at those inputs. -/
def derived (a : Rho × Mat) (p : Seat W → Seat W → Tag) (ℬ : Seeder W w) : Prog (Point ⊕ GIn W.G) (High W) Prop :=
  aside (fun _ : Source => unif Stream) (seeded lh a p ℬ)
/-- The same attacker on fresh draws, with a table of its own for those inputs. -/
def unseeded (ℬ : Seeder W w) : Attacker W w := fun rho A => aside (fun _ : Source => unif Stream) ((ℬ rho A).via fun
  | .inl x => call (Sum.inl x.1)
  | .inr y => call (Sum.inr y))
/-- **Open.** A classical attacker with q hash calls gains at most the chance that a call meets the own pair key of
the one party that it can concern. At q = 2^128 the term is 2^-128, which comes on top of the 2^-127 of FiguresList. -/
def Derived : Prop := ∀ W : Scene, W.Ok → ∀ (lh : Dig) (w : ℕ) (ℬ : Seeder W w) (q : ℕ),
  (∀ rho A, (ℬ rho A).Calls (Sum.elim (·.1.isHash) fun _ => true) q) →
  overall lh (fun a p => derived lh a p ℬ) ≤ chance lh (unseeded ℬ) + q / 2 ^ 256

end Flurry.Model.Bridge
