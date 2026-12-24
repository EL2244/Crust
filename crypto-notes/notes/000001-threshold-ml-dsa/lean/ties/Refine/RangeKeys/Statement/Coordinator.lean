import Refine.RangeKeys.Statement.Party
/-!
# Range keys on bytes: decoding and the coordinator

Replies come as one string for each party. A missing string reads as empty, and strings past the N-th are not read.
-/
noncomputable section
namespace Refine.RangeKeys.Spec
open Common Rust Classical
open Refine.Nilas (label first field byteList bodyBytes padBytes)
variable (O : Oracles) (g : Group)

/-! ## Decoding -/

/-- The values at zero of the polynomials through the first count rows. -/
def atZero (x : Vals) (rows : List Vals) (count : ℕ) : Vals := blend rows (lagrange (x.take count) 0) 0 rows[0]!.length
/-- The value at x of the polynomial with the coefficients p. -/
def evaluate (p : Vals) (x : Fq) : Fq := ∑ k ∈ Finset.range p.length, p[k]! * x ^ k
/-- The first row from place top on whose value in the column is not zero. -/
def pivotRow (rows : List Vals) (top col : ℕ) : Option ℕ :=
  (List.range rows.length).find? fun r => top ≤ r ∧ (rows[r]!)[col]! ≠ 0
/-- Row r moves to place top, scaled to one in the column, and the column is cleared in all other rows. -/
def eliminate (rows : List Vals) (top r col : ℕ) : List Vals :=
  let pivot := rows[r]!.map (· * ((rows[r]!)[col]!)⁻¹)
  ((rows.set r rows[top]!).map fun row => List.zipWith (fun a p => a - row[col]! * p) row pivot).set top pivot
/-- Gaussian elimination on the first m columns: the rows, and the columns of the pivots. -/
def reduced (rows : List Vals) : ℕ → List Vals × List ℕ
  | 0 => (rows, [])
  | m + 1 => let s := reduced rows m
    match pivotRow s.1 s.2.length m with
    | some r => (eliminate s.1 s.2.length r m, s.2 ++ [m])
    | none => s
/-- One solution of the system whose rows end in the right-hand side, with free unknowns set to zero. -/
def solve (rows : List Vals) (m : ℕ) : Vals :=
  let s := reduced rows m
  (List.range m).map fun c => if c ∈ s.2 then (s.1[s.2.idxOf c]!)[m]! else 0
/-- The equation Q(x) = y E(x) in the coefficients of Q, of degree e + f, and of E, monic of degree e. -/
def equation (x y : Fq) (f e : ℕ) : Vals :=
  (List.range (e + f + 1)).map (x ^ ·) ++ (List.range e).map (fun k => -(y * x ^ k)) ++ [y * x ^ e]
/-- The error locator of Berlekamp and Welch. -/
def locator (x y : Vals) (f e : ℕ) : Vals :=
  (solve (List.zipWith (equation · · f e) x y) (2 * e + f + 1)).drop (e + f + 1) ++ [1]
def pick {α : Type} [Inhabited α] (v : List α) (places : List ℕ) : List α := places.map (v[·]!)
/-- The places that lie on the polynomial of degree f through the first f + 1 of the listed places. -/
def onCurve (x y : Vals) (f : ℕ) (through : List ℕ) : List ℕ :=
  let t := through.take (f + 1)
  (List.range x.length).filter fun j => inner (lagrange (pick x t) x[j]!) (pick y t) = y[j]!
/-- The places of at least 2f + 1 points on one polynomial of degree f, if the decoder finds as many. -/
def agreeing (x y : Vals) (f : ℕ) : Option (List ℕ) :=
  let quick := onCurve x y f (List.range x.length)
  let E := locator x y f ((x.length - f - 1) / 2)
  let found := if quick.length < 2 * f + 1 then onCurve x y f ((List.range x.length).filter fun j => evaluate E x[j]! ≠ 0)
    else quick
  if x.length < 2 * f + 1 ∨ found.length < 2 * f + 1 then none else some found
/-- The listed rows whose weighted sums agree. -/
def sift (x : Vals) (rows : List Vals) (f : ℕ) (w : Vals) (listed : List ℕ) : Option (List ℕ) :=
  pick listed <$> agreeing (pick x listed) ((pick rows listed).map (inner · w)) f
/-- The decoded vector, which is the shared one if at most f rows are false and each of them fails a weighted sum, and the senders whose rows were left out. w
holds two weights for each coordinate. -/
def robust (x : List ℕ) (rows : List Vals) (f : ℕ) (w : Vals) : Option (Vals × List ℕ) := do
  let once ← sift (points x) rows f (w.take (w.length / 2)) (List.range x.length)
  let kept ← sift (points x) rows f (w.drop (w.length / 2)) once
  let t := kept.take (f + 1)
  pure (atZero (pick (points x) t) (pick rows t) (f + 1), pick x ((List.range x.length).filter (· ∉ kept)))
/-- 2f + 1 or more senders are not named, and their rows lie, place by place, on the polynomials through the first f + 1 of
them, which have the values v at zero. -/
def Placewise (x : List ℕ) (rows : List Vals) (f : ℕ) (named : List ℕ) (v : Vals) : Prop :=
  let kept := (List.range x.length).filter (x[·]! ∉ named); let t := kept.take (f + 1)
  let On (z : ℕ) (row : Vals) := blend (pick rows t) (lagrange (pick (points x) t) z) 0 row.length = row
  2 * f + 1 ≤ kept.length ∧ On 0 v ∧ ∀ j ∈ kept.drop (f + 1), On x[j]! rows[j]!

/-! ## Key generation -/

/-- spoiled: under f + 1 dealers are left, or the key does not expand. -/
inductive Fault | tooFew | badLot (i : ℕ) | request | spoiled
/-- Why a call of key generation stops, and the parties that it found false. The dealer of badLot is among them only for false shares. -/
abbrev Stop := Fault × List ℕ
/-- The senders of well-formed vectors of count values, and these vectors. -/
def vectors (replies : List Bytes) (count : ℕ) : List ℕ × List Vals :=
  (g.parties.filterMap fun l => if l ≤ replies.length then (unpack replies[l - 1]! count).toOption.map (l, ·) else none).unzip
/-- For each party, the tags that all senders made for it, with zeros for a malformed echo. -/
def relay (echoes : List Bytes) : List Bytes := (List.range g.n).map fun l => (List.range g.n).flatMap fun i =>
  if echoes[i]!.length = 32 * g.n then cut echoes[i]! (32 * l) 32 else zeros 32
/-- The key for dealer i in the join of l. -/
def keyIn (join : Bytes) (i l : ℕ) : Bytes := cut join (1568 * if i < l then i - 1 else i - 2) 1568
/-- The lives, with zeros for a party that sent none. -/
def lives (hellos : List Bytes) : Bytes :=
  (List.range g.n).flatMap fun l => if hellos[l]!.length = 64 then hellos[l]! else zeros 64
/-- The digests of the keys in a join if its keys and its signature pass, and else nothing. -/
def admitted (sid : Bytes) (l : ℕ) (join : Bytes) : Bytes :=
  let e := 1568 * (g.n - 1)
  let keys := g.parties.flatMap fun i => if i = l then zeros 64 else keyDig O (keyIn join i l)
  if join.length = e + g.sigLen ∧ (∀ i ∈ g.parties, i ≠ l → O.kemValid (keyIn join i l) = true) ∧
    g.Signed O l "range-keys/join" (joinDig O sid l keys) (join.drop e) then keys else []
structure Opened where (shape : Shape) (terms : Terms) (sid lives : Bytes) (keys : List Bytes) (group : Bytes)
/-- A call on a state of the session is refused on a group with another name. lives and relay hold no state and take any group. -/
def Opened.gate {α : Type} (x : Opened) (r : Except Fault α) : Except Fault α := if x.group = g.mark then r else .error .request
def Opened.gated {α : Type} (x : Opened) (r : Except Stop α) : Except Stop α := if x.group = g.mark then r else .error (.request, [])
def Opened.new (sh : Shape) (τ : Terms) (lives : Bytes) (joins : List Bytes) : Except Fault (Opened × List Bytes) :=
  let sid := sessionId O g sh τ lives
  let keys := g.parties.map fun l => admitted O g sid l joins[l - 1]!
  let P := g.parties.filter fun l => keys[l - 1]! ≠ []
  if ¬ sh.Fits g ∨ lives.length ≠ 64 * g.n then .error .request else if P.length < g.quorum then .error .tooFew else
  .ok (⟨sh, τ, sid, lives, keys, g.mark⟩, g.parties.map fun i => if i ∉ P then [] else
    (g.parties.map fun l => if l ∈ P then (1 : Fin 256) else 0) ++ (P.filter (· ≠ i)).flatMap fun l =>
      keys[l - 1]! ++ keyIn joins[l - 1]! i l ++ joins[l - 1]!.drop (1568 * (g.n - 1)))
/-- The places of the digests and of the body of lot a in a dealing. -/
def cmsAt : ℕ := g.headerLen + 7219
def bodyAt (sh : Shape) (a : ℕ) : ℕ := cmsAt g + 64 * sh.lots g + sh.bodyAt g a
/-- Where the parcels of dealer i begin, and where each of them ends. -/
def Opened.ends (x : Opened) (i : ℕ) : List ℕ := (List.range (g.n + 1)).map fun l => bodyAt g x.shape (x.shape.lots g) +
  ∑ j ∈ Finset.Icc 1 l, if j ≠ i ∧ x.keys[j - 1]! ≠ [] then parcelLen g x.shape i j else 0
/-- The bytes between two of these places. -/
def between (reply : Bytes) (p : List ℕ) (l : ℕ) : Bytes := cut reply p[l - 1]! (p[l]! - p[l - 1]!)
/-- The places of the parcels in a dealing if all of its parts match the sealed header, and else nothing. -/
def Opened.cutUp (x : Opened) (i : ℕ) (reply : Bytes) : List ℕ :=
  let p := x.ends g i; let c := bodyAt g x.shape 0
  if x.keys[i - 1]! ≠ [] ∧ reply.length = p[g.n]! ∧
    (∀ l ∈ g.parties, p[l - 1]! < p[l]! → 
      cut reply (128 + 64 * (l - 1)) 64 = leaf O (cut x.keys[l - 1]! (64 * (i - 1)) 64) (between reply p l)) ∧
    reply.take 64 = dig O "range-keys/digests" (cut reply (cmsAt g) (c - cmsAt g)) ∧
    cut reply 64 64 = dig O "range-keys/bodies" (cut reply c (p[0]! - c)) ∧
    Sealed O x.sid i (cut x.lives (64 * (i - 1)) 64) (reply.take g.headerLen) (cut reply g.headerLen 7219)
  then p else []
/-- apart holds the parcels that came apart from their dealings, in N places for each dealer. -/
structure Checking where (opened : Opened) (replies : List Bytes) (places : List (List ℕ)) (apart : List Bytes) (out : List Bool)
def Checking.slot (x : Checking) (i l : ℕ) : ℕ := x.places.length * (i - 1) + l - 1
/-- The dealing of i holds a parcel for l. -/
def Checking.Holds (x : Checking) (i l : ℕ) : Prop := (x.places[i - 1]!)[l - 1]! < (x.places[i - 1]!)[l]!
/-- The dealing of i passed, and its parcel for l is at hand. -/
def Checking.Shows (x : Checking) (i l : ℕ) : Prop := x.places[i - 1]! ≠ [] ∧ (x.Holds i l ∨ x.apart[x.slot i l]! ≠ [])
def Checking.parcel (x : Checking) (i l : ℕ) : Bytes :=
  if x.Holds i l then between x.replies[i - 1]! x.places[i - 1]! l else x.apart[x.slot i l]!
def Opened.check (x : Opened) (replies : List Bytes) : Checking × List Bytes :=
  let y : Checking :=
    ⟨x, replies, g.parties.map fun i => x.cutUp O g i replies[i - 1]!, .replicate (g.n * g.n) [], .replicate g.n false⟩
  (y, g.parties.map fun l => (g.parties.map fun i => if y.Shows i l then 1 else 0) ++
    g.parties.flatMap fun i => if y.Shows i l then replies[i - 1]!.take (bodyAt g x.shape 0) ++ y.parcel i l else [])
/-- The same for a dealing whose parcels went to their receivers directly. All places lie at its end. -/
def Opened.cutFront (x : Opened) (i : ℕ) (reply : Bytes) : List ℕ :=
  let e := bodyAt g x.shape (x.shape.lots g); let c := bodyAt g x.shape 0
  if x.keys[i - 1]! ≠ [] ∧ reply.length = e ∧ reply.take 64 = dig O "range-keys/digests" (cut reply (cmsAt g) (c - cmsAt g)) ∧
    cut reply 64 64 = dig O "range-keys/bodies" (cut reply c (e - c)) ∧
    Sealed O x.sid i (cut x.lives (64 * (i - 1)) 64) (reply.take g.headerLen) (cut reply g.headerLen 7219)
  then .replicate (g.n + 1) e else []
/-- One flag for each dealer, and the fronts of the flagged dealings. -/
def Opened.checkFronts (x : Opened) (replies : List Bytes) : Checking × Bytes :=
  let p i := x.cutFront O g i replies[i - 1]!
  (⟨x, replies, g.parties.map p, .replicate (g.n * g.n) [], .replicate g.n false⟩, (g.parties.map fun i => if p i = [] then 0 else 1) ++
    g.parties.flatMap fun i => if p i = [] then [] else replies[i - 1]!.take (bodyAt g x.shape 0))
/-- Either form of round 4 needs a quorum of dealings that pass. No claim shows a run through the second form. -/
def enough {α : Type} (y : Checking × α) : Except Stop (Checking × α) :=
  if (y.1.places.filter (· ≠ [])).length < g.quorum then .error (.tooFew, []) else .ok y
/-- On the group of the session, a parcel that gives the leaf in the header is taken, and kept if none was at hand. -/
def Checking.supply (x : Checking) (i l : ℕ) (pc : Bytes) : Bool × Checking :=
  let r := x.replies[i - 1]!; let p := x.places[i - 1]!; let k := x.opened.keys[l - 1]!
  if x.opened.group = g.mark ∧ i ∈ g.parties ∧ l ∈ g.parties ∧ i ≠ l ∧ p ≠ [] ∧ k ≠ [] ∧
    pc.length = parcelLen g x.opened.shape i l ∧ cut r (128 + 64 * (l - 1)) 64 = leaf O (cut k (64 * (i - 1)) 64) pc then
    (true, if x.Shows i l then x else { x with apart := x.apart.set (x.slot i l) pc })
  else (false, x)
def Checking.leaveOut (x : Checking) (i : ℕ) : Checking := if 1 ≤ i then { x with out := x.out.set (i - 1) true } else x
/-- The complaint of l with this seed convicts dealer i. -/
def Checking.Convicts (x : Checking) (i l : ℕ) (seed : Bytes) : Prop :=
  x.Shows i l ∧ cut x.opened.keys[l - 1]! (64 * (i - 1)) 64 = keyDig O (O.kemKey seed) ∧
    ¬ (receive O g x.opened.shape x.opened.sid i l (x.replies[i - 1]!.take g.headerLen) (x.parcel i l)
      (O.decaps seed ((x.parcel i l).take 1568))).toBool
/-- A verdict has a byte for each dealer and a seed for each complaint. -/
def Whole (verdict : Bytes) : Prop := verdict.length = g.n + 64 * (g.parties.filter fun i => verdict[i - 1]! = 2).length
/-- The dealers of which such a verdict complains, each with the seed shown. -/
def complaints (verdict : Bytes) : List (ℕ × Bytes) :=
  let S := g.parties.filter fun i => verdict[i - 1]! = 2
  if verdict.length = g.n + 64 * S.length then S.zipIdx.map fun e => (e.1, cut verdict (g.n + 64 * e.2) 64) else []
structure Counted where (opened : Opened) (dealings : List Bytes) (dealers : List ℕ) (deal : Bytes) (named : List ℕ)
/-- It needs a quorum of whole verdicts, among which those of corrupt parties count too. -/
def Checking.count (x : Checking) (verdicts : List Bytes) (barred : List ℕ) (salt : Bytes) : Except Stop (Counted × Bytes) :=
  let Convicted i := ∃ l ∈ g.parties, ∃ e ∈ complaints g verdicts[l - 1]!, e.1 = i ∧ x.Convicts O g i l e.2
  let Lied l := ∃ e ∈ complaints g verdicts[l - 1]!, ¬ x.Convicts O g e.1 l e.2 ∧ x.Shows e.1 l
  let S := g.parties.filter fun i => x.places[i - 1]! ≠ [] ∧ x.out[i - 1]! = false ∧ ¬ Convicted i ∧ i ∉ barred
  let headers := S.flatMap fun i => headerDig O x.opened.sid i (x.replies[i - 1]!.take g.headerLen)
  let named := g.parties.filter fun i => Convicted i ∨ Lied i
  if (g.parties.filter fun l => Whole g verdicts[l - 1]!).length < g.quorum then .error (.tooFew, []) else
  if S.length < g.f + 1 then .error (.spoiled, named) else
  .ok (⟨x.opened, g.parties.map fun i => if i ∈ S then x.replies[i - 1]!.take (x.places[i - 1]!)[0]! else [], S,
    dig O "range-keys/deal" (x.opened.sid ++ salt ++ byteList S ++ headers), named⟩, salt ++ byteList S)
def Counted.cm (x : Counted) (i a : ℕ) : Bytes := cut x.dealings[i - 1]! (cmsAt g + 64 * a) 64
def Counted.body (x : Counted) (i a : ℕ) : Bytes :=
  cut x.dealings[i - 1]! (bodyAt g x.opened.shape a) (bodyAt g x.opened.shape (a + 1) - bodyAt g x.opened.shape a)
/-- The spares of dealer i, formed again from their opened seeds, agree with all that it sent. -/
def Counted.Passes (x : Counted) (i : ℕ) (opened : Vals) : Prop :=
  let sh := x.opened.shape; let spare := (sort O g sh x.deal i).spare
  let lot a := form O g sh x.opened.sid i a (cut opened (17 * spare.idxOf a) 17)
  (∀ a ∈ spare, (lot a).cm = x.cm g i a ∧ (lot a).body = x.body g i a) ∧ spotValues O g sh x.deal i
    ((List.range (sh.lots g)).flatMap fun a => if a ∈ spare then (lot a).values else .replicate 1314 0) = opened
def own (seed : Bytes) (n : ℕ) : Vals := vals O "range-keys/coordinator" seed 0 n
/-- The lots of nonce v, and the sum of their bodies. -/
def Layout.lots (y : Layout) (v : ℕ) : List (ℕ × ℕ) := (List.range (g.f + 1)).map (y.place v)
def Counted.nonceSum (x : Counted) (y : Layout) (v : ℕ) : Pad g.b := ((y.lots g v).map fun e => padFrom g.b (x.body g e.1 e.2)).sum
structure Planned where (counted : Counted) (plan : Plan) (digest : Bytes) (named : List ℕ)
/-- A dealer fails only on values that pass the test place by place. One that also sent a false vector is named once. -/
def Counted.plan (x : Counted) (replies : List Bytes) (seed : Bytes) : Except Stop (Planned × Bytes) :=
  let each := 17 * x.opened.shape.spares + 2; let len := each * x.dealers.length
  let v := vectors g replies len; let w := own O seed (2 * len + g.n)
  match robust v.1 v.2 g.f (w.take (2 * len)) with
  | none => .error (.tooFew, [])
  | some (opened, liars) =>
    let Good i := x.Passes O g i (cut opened (each * x.dealers.idxOf i) each)
    let good := x.dealers.filter Good; let bad := x.dealers.filter (¬ Good ·)
    let P := shuffled good (fun j => w[2 * len + j]!.val) good.length
    let K := g.parties.filter (· ∈ P.take (g.f + 1))
    let sum := (K.map fun i => bodyOf (x.body g i (sort O g x.opened.shape x.deal i).key)).sum
    let y := layout O g x.opened.shape x.deal P
    let marks := (List.range y.nonces).flatMap fun v => short O "range-keys/mark" (padBytes (x.nonceSum g y v))
    let req := bodyBytes sum ++ byteList K ++ le 1 P.length ++ byteList P ++ marks
    if bad ≠ [] ∧ ¬ Placewise v.1 v.2 g.f liars opened then .error (.tooFew, liars) else
    if good.length < g.f + 1 then .error (.spoiled, liars ++ bad.filter (· ∉ liars)) else
    .ok (⟨x, ⟨P, K, sum, marks⟩, dig O "range-keys/plan" (x.deal ++ req), liars ++ bad.filter (· ∉ liars)⟩, req)
/-- The dealer of the first listed lot whose opening does not give its digest. -/
def Counted.falseOpening (x : Counted) (lots : List (ℕ × ℕ)) (ops : Bytes) : Option ℕ :=
  (lots.zipIdx.find? fun e => x.cm g e.1.1 e.1.2 ≠ if e.1.2 < x.opened.shape.keyLots
    then (commitKey O x.opened.sid e.1.1 e.1.2 (cut ops (51 * e.2) 51)).1
    else (commitNonce O g.b x.opened.sid e.1.1 e.1.2 (cut ops (51 * e.2) 51)).1).map (·.1.1)
/-- The openings by the first f + 1 senders, if they give their digests. -/
def Counted.quick (x : Counted) (lots : List (ℕ × ℕ)) (S : List ℕ) (rows : List Vals) : Except Fault Bytes :=
  let ops := seedBytes (atZero (points S) rows (g.f + 1))
  if g.f + 1 ≤ S.length ∧ x.falseOpening O g lots ops = none then .ok ops else .error .tooFew
/-- f + 1 openings from shares, with the senders that decoding left out. Where decoding fails, the first f + 1 senders are
tried. A dealer is named only on values that pass the test place by place. -/
def Counted.openings (x : Counted) (lots : List (ℕ × ℕ)) (replies : List Bytes) (seed : Bytes) : Except Fault Bytes × List ℕ :=
  let d := g.f + 1; let v := vectors g replies (17 * d)
  match robust v.1 v.2 g.f (own O seed (2 * 17 * d)) with
  | none => (x.quick O g lots v.1 v.2, [])
  | some (u, liars) => match x.falseOpening O g lots (seedBytes u) with
    | none => (.ok (seedBytes u), liars)
    | some i => (.error (if Placewise v.1 v.2 g.f liars u then .badLot i else .tooFew), liars)
structure Key where (counted : Counted) (plan : Bytes) (layout : Layout) (pk : Bytes) (named : List ℕ)
def Planned.open (x : Planned) (replies : List Bytes) (seed : Bytes) : Except Stop (Key × Bytes) :=
  let c := x.counted; let K := x.plan.makers
  let lots := K.map fun i => (sort O g c.opened.shape c.deal i).key
  match c.openings O g (K.zip lots) replies seed with
  | (.error k, liars) => .error (k, liars)
  | (.ok ops, liars) => match openKey O c.opened.sid K lots ((K.zip lots).flatMap fun e => c.cm g e.1 e.2) ops x.plan.sum with
    | .error _ => .error (.spoiled, liars)
    | .ok t => if Expands (PK.of g.a t).encode then
        .ok (⟨c, x.digest, layout O g c.opened.shape c.deal x.plan.passing, (PK.of g.a t).encode, liars⟩, ops)
      else .error (.spoiled, liars)
/-- The card, from the first f + 1 vouches that verify. -/
def Key.card (x : Key) (vouches : List Bytes) : Except Fault Bytes :=
  let τ := x.counted.opened.terms
  let S := (g.parties.filter fun l => l ≤ vouches.length ∧
    g.Signed O l "range-keys/vouch" (statement g x.pk τ) vouches[l - 1]!).take (g.f + 1)
  if S.length < g.f + 1 then .error .tooFew else .ok (x.pk ++ τ.bytes ++ byteList S ++ S.flatMap fun l => vouches[l - 1]!)

/-! ## Signing -/

/-- The shift of steering, the high bits, the commitment hash and the challenge. -/
structure Found where (kappa : ℕ) (w1 : Vec 6 (ZMod 16)) (ct : Bytes) (c : Fin 256 → ℤ)
structure Attempt (b : ℕ) where (index : ℕ) (mu : Bytes) (sum : Pad b) (found : Option Found) (plan : Bytes) (named : List ℕ)
def Key.request (x : Key) (v : ℕ) (ctx M : Bytes) : Except Fault (Attempt g.b × Bytes) :=
  let sum := x.counted.nonceSum g x.layout v
  if 255 < ctx.length ∨ x.layout.nonces ≤ v then .error .request
  else .ok (⟨v, take 64 (O.h (take 64 (O.h x.pk) ++ Nilas.formatted ctx M)), sum, none, x.plan, []⟩, le 4 v ++ padBytes sum)
def Key.open (x : Key) (t : Attempt g.b) (replies : List Bytes) (seed : Bytes) : Except Fault Bytes × Attempt g.b :=
  if t.plan ≠ x.plan ∨ x.layout.nonces ≤ t.index then (.error .request, t) else
  match x.counted.openings O g (x.layout.lots g t.index) replies seed with
  | (.error k, liars) => (.error k, { t with named := liars })
  | (.ok ops, liars) =>
    let w := (x.layout.opened O x.counted.opened.sid t.index ops t.sum).2
    let R : ℤ := g.row.radius.val; let c := challenge O g t.mu w
    (.ok ops, { t with named := liars, found := some ⟨(ShortLived.pick R g.a.2 (ShortLived.dec w)).val,
      ShortLived.steered R g.a.2 (ShortLived.dec w), c.1, c.2⟩ })
/-- The signature, by FIPS 204's own hashes and with the crate's bounds on loops, on the response z with X^κ added to its first element. -/
def Key.assemble (x : Key) (y : Found) (z : Vals) : Option Bytes :=
  Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used x.pk y.ct
    (Vector.ofFn fun i => Vector.ofFn fun k => z[256 * i.val + k.val]! + if i.val = 0 ∧ k.val = y.kappa then 1 else 0)
    (Vector.ofFn fun i => Vector.ofFn fun k => ((y.w1 (finProdFinEquiv (i, k))).val : ℤ))
inductive Outcome | signed (σ : Bytes) (liars : List ℕ) | missed
def Key.combine (x : Key) (t : Attempt g.b) (replies : List Bytes) (seed : Bytes) : Except Fault Outcome :=
  let v := vectors g replies 1280
  if t.plan ≠ x.plan then .error .request else
  match t.found with
  | none => .error .request
  | some y => if v.1.length < g.f + 1 then .error .tooFew else
    match x.assemble y (atZero (points v.1) v.2 (g.f + 1)) with
    | some σ => .ok (.signed σ [])
    | none => match robust v.1 v.2 g.f (own O seed 2560) with
      | none => .error .tooFew
      | some (z, liars) => .ok ((x.assemble y z).elim .missed (.signed · liars))

end Refine.RangeKeys.Spec
