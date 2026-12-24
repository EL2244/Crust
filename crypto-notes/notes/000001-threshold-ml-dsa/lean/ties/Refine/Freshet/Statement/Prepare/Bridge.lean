import Refine.Freshet.Statement.Prepare.Party
import Refine.Freshet.Statement.Game
import Refine.RangeKeys.Statement.Game
/-!
# The preparation beside the model

Claims on the specification alone, in the terms of the model of the views. An honest dealer shares each lot as Views.shareOf does,
and any f parties see uniform points. Its dealing passes at each receiver. Each nonce takes kept lots of f + 1 dealers, and no lot
serves twice. Echoes give one decision. Rows and columns are those of Locks.dealt, and a holding gives them back to the two votes, in the form that the game deals.
No claim of this file plays the preparation against an adversary or bounds a chance. Prepare.Game does.
-/
noncomputable section
namespace Refine.Freshet.Prepare
open Common Rust Classical Spec Polynomial _root_.Freshet
open Refine.RangeKeys.Spec (Vals cut zeros inner lagrange seedBytes)
variable (O : Oracles)

/-- The draw of round 3 by a party of the group, on a shape that fits. -/
def Drew (g : Group) (y : Drawn) : Prop := g.s.Ok ∧ y.joined.session.me ∈ g.s.parties ∧ y.joined.session.shape.Fits g ∧
  ∃ req seed lasting, y.joined.draw O g req seed lasting = .ok y
/-- **Sharing.** The points of the low row lie on polynomials of degree f, whose value at zero for a lot is its seed. The points of the
high row for a lot are the model's shares of the first part of the lot that this seed gives, for each set of f corrupt parties. -/
def Shares : Prop := ∀ [Lock] (Y : Code.Setting) m a (y : Drawn), let g : Group := ⟨Y.s, m, a⟩
  Y.C.card = Y.s.f → Drew O g y → let s := y.joined.session; let d := y.dealing
  (∀ k < s.shape.low g, ∃ p : Fq[X], p.natDegree ≤ g.s.f ∧ p.eval 0 = (d.low[0]!)[k]! ∧ ∀ l : ℕ, (d.lowAt g s.me l)[k]! = p.eval (l : Fq)) ∧
  ∀ b < s.shape.lots g, ∃ coins, ∀ l : Code.Party Y, vecAt (d.highAt g s.me (l + 1)) (g.s.width * b) g.s.groups =
    Views.shareOf (St := Y.St) (modq (form O g s.shape s.sid s.me b (seedBytes (cut d.low[0]! (17 * b) 17))).x.1) coins l
/-- **Draws.** If the stream for a lot gives uniform bytes, the vector of the lot has the law of a row with the weights of the code. -/
def Draws : Prop := ∀ (O : (Fin 270336 → Fin 256) → Oracles) (g : Group) (sh : Shape) sid i b seed (w : Rows.Row),
  w.s1 = [1, 7] → w.s2 = [1, 3] → w.y1 = [1, 7, 49, 346, 519] → w.y2 = [1, 7, 49, g.s.last] →
  (∀ D k, (O D).g (Refine.Nilas.label "freshet/draw") (sid ++ lotName i b ++ seed) k = (List.ofFn D)[k]!) →
  (unif _).map (fun D => (form (O D) g sh sid i b seed).x) = if b < sh.keyLots then w.signer.share else w.signer.nonce
/-- **Hiding.** Whatever stands at zero or at the slots, the values of the f streams and the points of any f parties determine one
another. So uniform streams give uniform points. -/
def Hides : Prop := ∀ (g : Group) (i : ℕ) (C : Fin g.s.f → ℕ), g.s.Ok → i ∈ g.s.parties → Function.Injective C → (∀ c, C c ∈ g.s.parties) →
  (∀ v : Fq, Function.Bijective fun (y : Fin g.s.f → Fq) c => inner (v :: .ofFn y) (lagrange (g.lowBase i) (C c))) ∧
  ∀ v : Fin g.s.slots → Fq, Function.Bijective fun (y : Fin g.s.f → Fq) c => inner (List.ofFn v ++ List.ofFn y) (lagrange (g.highBase i) (C c))
/-- **An honest dealing passes** at each party that joined, if the calls meet Lengths and ML-KEM gives it the dealer's secret. -/
def Passes : Prop := ∀ (g : Group) (y : Drawn) (x : Dealt) (out : Deal) (l : ℕ) (seed : Bytes), Refine.RangeKeys.Code.Lengths O.toRange →
  Drew O g y → y.«seal» O g = .ok (x, out) → l ∈ y.present → O.decaps seed y.keys.ciphertexts[l - 1]! = y.keys.secrets[l - 1]! →
  let s := y.joined.session; let secret := y.keys.secrets[l - 1]!
  out.front.length = s.shape.frontLen g ∧ out.parcels[l - 1]!.length = s.shape.parcelLen g s.me l ∧
  Named O out.front l y.keys.digests[l - 1]! out.parcels[l - 1]! ∧
  receive O g s.shape s.sid s.me l (out.front.take g.headerLen) out.parcels[l - 1]! seed =
    .ok ⟨y.dealing.lowAt g s.me l, y.dealing.highAt g s.me l, link O s.sid s.me l secret, sieve O s.sid s.me l secret⟩
/-- **The layout.** The lots of a dealer fall into one kept lot for each key, within the lots of this key, the spares and the kept nonce
lots. Within the supply, the places of a nonce name kept lots of f + 1 distinct passing dealers, and no lot has two places. -/
def Layout : Prop := ∀ (g : Group) (sh : Shape) (deal : Bytes), g.s.Ok → sh.Fits g →
  (∀ i, let t := sort O g sh deal i
    (t.keys ++ t.spare ++ t.kept).Perm (List.range (sh.lots g)) ∧ t.keys.length = sh.keys ∧ t.kept.length = sh.kept g ∧
      (∀ k < sh.keys, t.keys[k]! / (1 + sh.spareKeys) = k) ∧ ∀ a ∈ t.kept, sh.keyLots ≤ a) ∧
  ∀ counted P : List ℕ, counted ⊆ g.s.parties → P ⊆ counted → P.Nodup → g.s.f < P.length →
    let spot v j := place g (sortAll O g sh deal counted) P v j
    ∀ v < sh.nonces g P.length, ∀ j ≤ g.s.f, (spot v j).1 ∈ P ∧ (spot v j).2 ∈ (sort O g sh deal (spot v j).1).kept ∧
      (∀ j' ≤ g.s.f, (spot v j').1 = (spot v j).1 → j' = j) ∧
      ∀ v' < sh.nonces g P.length, ∀ j' ≤ g.s.f, spot v' j' = spot v j → v' = v ∧ j' = j
/-- A party passes the test of echoes on its digest, and a valid tag of an honest sender whose dealing it took comes from the echo of this sender alone. -/
def Echoes (g : Group) (corrupt : List ℕ) (echoed : ℕ → Bytes) (k : Links) (tags : Bytes) : Prop :=
  k.me ∈ g.s.parties ∧ k.hold O g (echoed k.me) tags = .ok () ∧ ∀ j < g.s.n, j + 1 ∉ corrupt → k.heard[j]! = true →
    cut tags (32 * j) 32 = echoTag O k.back[j]! (echoed k.me) → echoed (j + 1) = echoed k.me
/-- **Echoes give one decision.** Let at most f parties be corrupt, and let each honest party echo one digest, as in one round of one session. Then two parties that meet Echoes
hold the same digest. -/
def Agrees : Prop := ∀ (g : Group) (corrupt : List ℕ) (echoed : ℕ → Bytes) (k k' : Links) (tags tags' : Bytes), g.s.Ok →
  corrupt.length ≤ g.s.f → Echoes O g corrupt echoed k tags → Echoes O g corrupt echoed k' tags' → echoed k.me = echoed k'.me
/-- **Echoes is met beside a party that was not heard.** A party took all dealings but that of party N, whose link is still the 98 zeros that seal writes, so all can
compute the tag at this place. All others echo the digest d of the party, and valid tags on d stand at all places. Then the party meets Echoes, whatever digest d' party N
echoed. If N is honest and d' differs from d, Echoes would fail here without its condition on heard. -/
def EchoesMet : Prop := ∀ (O : Oracles) (g : Group) (corrupt : List ℕ) (me : ℕ) (out : List Bytes) (key : ℕ → Bytes) (d d' : Bytes), g.s.Ok → 1 ≤ me → me < g.s.n →
  let n := g.s.n; let heard (j : ℕ) : Bool := j + 1 ≠ me ∧ j + 1 ≠ n
  let k : Links := ⟨me, out, (List.range n).map fun j => if heard j then key j else zeros 98, (List.range n).map heard⟩
  let tags := (List.range n).flatMap fun j => echoTag O k.back[j]! d
  k.back[n - 1]! = zeros 98 ∧ cut tags (32 * (n - 1)) 32 = echoTag O (zeros 98) d ∧ Echoes O g corrupt (fun l => if l = n then d' else d) k tags
/-- **Decoding rows.** Let 2f + 1 senders send the values of polynomials p of degree f, let at most f send others, and let one of the two
folds part each false sender from its true values. Then the party gets the coefficients of p. -/
def RowsDecode : Prop := ∀ (g : Group) (x : Opened) (columns : List Bytes) (seed : Bytes) (p : ℕ → Fq[X]), g.s.Ok →
  let len := 36 * x.session.shape.views
  let sent l := if l = x.session.me then x.rows[0]! else
    if l ≤ columns.length ∧ x.links.heard[l - 1]! = true then x.uncover O l columns[l - 1]! else []
  let right (l : ℕ) : Vals := (List.range len).map fun k => (p k).eval (l : Fq)
  let wrong := g.s.parties.filter fun l => sent l ≠ [] ∧ sent l ≠ right l
  0 < len → (∀ k, (p k).natDegree ≤ g.s.f) → 2 * g.s.f < (g.s.parties.filter fun l => sent l = right l).length → wrong.length ≤ g.s.f →
  (∀ l ∈ wrong, ∃ r < 2, inner (sent l) ((coins O seed (2 * len)).drop (len * r)) ≠ inner (right l) ((coins O seed (2 * len)).drop (len * r))) →
  x.decodeRows O g columns seed = .ok ((List.range (g.s.f + 1)).map fun e => (List.range len).map fun k => (p k).coeff e)

variable [Lock]
/-- **Rows and columns.** The rows that a dealer keeps are the coefficients of the points that it deals, and the columns that a party
computes from the points of the base are values of the dealt polynomial. Here a is the place of one of the four polynomials of a view. -/
def Rows : Prop :=
  (∀ (g : Group) (y : Drawn) x out, Drew O g y → y.«seal» O g = .ok (x, out) → let s := y.joined.session
    ∀ a, a + 9 ≤ 36 * s.shape.views → ∀ l : ℕ, ofVals (y.dealing.lowAt g s.me l) (s.shape.locksAt g + a) =
      Locks.evalRow (fun e : Fin (g.s.f + 1) => ofVals x.held.rows[e.val]! a) l) ∧
  ∀ (g : Group) (x : DealEchoed) (base : List ℕ) (r : ℕ → Fin (g.s.f + 1) → F) (a j : ℕ), g.s.Ok → g.s.Rising base →
    a + 9 ≤ 36 * x.session.shape.views →
    (∀ b ∈ base, ofVals x.held.low[b - 1]! (x.session.shape.locksAt g + a) = Locks.evalRow (r b) x.session.me) →
    ofVals (x.column g base j) a = Locks.dealt (fun i : ℕ => (i : F)) base.toFinset r j x.session.me
/-- **The holding gives back what the party prepared.** It loads under its table, and for each view the votes read the rows, the columns
at the base, the share of the key and the share of the nonce that the entry names. -/
def Records : Prop := ∀ (g : Group) (x : Opened) req columns seed lasting (z : Finished) (rows : List Vals), g.s.Ok →
  x.session.me ∈ g.s.parties → x.session.shape.Fits g → x.vouch O g req columns seed lasting = .ok z →
  (if x.columns[x.session.me - 1]! = [] then x.decodeRows O g columns (cut z.holding 65 32) else pure x.rows) = .ok rows →
  rows.length = g.s.f + 1 → x.digest.length = 64 → x.plan.sums.length = x.session.shape.keys → x.base.length = g.s.t → (∀ b ∈ x.base, b < 256) →
  x.keys.length = g.s.width * x.session.shape.keys → (∀ y ∈ x.nonces, y.length = g.s.width) →
  z.table.s = g.s ∧ z.table.base = x.base ∧ ∃ h, load z.table z.holding = .ok h ∧ h.me = x.session.me ∧ ∀ p < x.session.shape.views,
    (∀ k n, k + n ≤ 4 → h.parts z.table p k n = .ok
      ((List.range' k n).flatMap fun k => rows.map (ofVals · (36 * p + 9 * k)),
        (List.range' k n).flatMap fun k => (rowsAt x.columns x.base).map (ofVals · (36 * p + 9 * k)))) ∧
    List.ofFn (h.keyShare z.table p) = cut x.keys (g.s.width * (p / x.session.shape.span)) g.s.width ∧
    ((z.table.entry p).nonce ≠ noNonce → List.ofFn (h.nonceShare z.table p) = x.nonces[(z.table.entry p).nonce]!)
/-- **The holding has the form that the game deals.** Let the columns of a party at the base be values of the locks of a state m of the model. Let
the offsets o make up what its shares hold beyond the honest lots of m, and what its rows hold beyond the true rows. Then vouch writes dealt. -/
def Prepared : Prop := ∀ (Y : Code.Setting) l a (x : Opened) req columns seed lasting (z : Finished) (rows : List Vals)
  (m : Views.State Y.St) (i : Code.Party Y) (o : Code.Offsets Y), let g : Group := ⟨Y.s, l, a⟩; let sh := x.session.shape
  Y.Ok → x.session.me = i + 1 → sh.terms [] = Y.terms [] → x.vouch O g req columns seed lasting = .ok z →
  (if x.columns[i.val]! = [] then x.decodeRows O g columns (cut z.holding 65 32) else pure x.rows) = .ok rows →
  cut z.holding 65 32 = .ofFn (Y.seed i) → rows.length = g.s.f + 1 → x.digest.length = 64 → x.plan.sums.length = sh.keys →
  x.base.length = g.s.t → (∀ b ∈ x.base, b < 256) → x.keys = (List.range Y.count).flatMap (fun κ => .ofFn (Code.keyShare m i o κ)) →
  (∀ p < Y.views, List.ofFn (Code.nonceShare m i o z.table.bytes p) =
    if (z.table.entry p).nonce = noNonce then .replicate g.s.width 0 else x.nonces[(z.table.entry p).nonce]!) →
  (∀ p < Y.views, ∃ Φ ∈ m.locks p, ∀ k : Fin 4, (∀ b ∈ x.base, ofVals x.columns[b - 1]! (36 * p + 9 * k) = Φ k b (Y.St.x i)) ∧
    Locks.evalRow (fun e : Fin (g.s.f + 1) => ofVals rows[e.val]! (36 * p + 9 * k)) = Φ k (Y.St.x i) + Locks.evalRow (o.row p k)) →
  z.holding = Code.dealt m i o z.table

end Refine.Freshet.Prepare
