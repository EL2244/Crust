import Refine.SeedEngine.Statement.Run
import Refine.SeedEngine.Statement.Setup
import Refine.SeedEngine.Statement.PartHash
/-! # Each use of F and of H' has an input of its own

The model draws one uniform stream for each label. These claims read no code. They list calls of F and of H' in set-ups and batches, say that the
specification of this folder makes these calls, and that two calls with one label and one input are one call. They do not join the streams to the model. -/
noncomputable section
namespace Refine.SeedEngine.Labels
open Aeneas Aeneas.Std Rust seed_engine Batch
open Common (Bytes)
open Refine.Mldsa (read)

/-- The four streams of a key for covers. -/
inductive Bundled | bits | residues | ring | short

/-- The calls: under a pair key, under a seed, and under a key for covers. -/
inductive Call
  | join (rid : Bytes) (a b : ℕ)
  | pad (r : ℕ) (g : Bytes)
  | verdict (v : ℕ) (g : Bytes)
  | tag (r : ℕ) (g : Bytes) (guard sender : ℕ)
  | key (u : Entry)
  | send (a b : ℕ)
  | echo (a b : ℕ) (h : Bytes)
  | long (u : program.Use) (setup : Bytes) (U : ℕ) (rid : Bytes)
  | cover (c : Bundled) (setup : Bytes) (B r : ℕ) (g : Bytes)

def Call.label : Call → String
  | .join .. => "seed-engine/join"
  | .pad .. => "seed-engine/pad"
  | .verdict .. => "seed-engine/verdict"
  | .tag .. => "seed-engine/seal-tag"
  | .key u => if u.cover then "seed-engine/cover-key" else "seed-engine/setup-key"
  | .send .. => "seed-engine/setup-send"
  | .echo .. => "seed-engine/setup-echo"
  | .long u .. => useLabel u
  | .cover .bits .. => "seed-engine/cover-bits"
  | .cover .residues .. => "seed-engine/cover-residues"
  | .cover .ring .. => "seed-engine/cover-ring"
  | .cover .short .. => "seed-engine/cover-short"

/-- The input. Under a pair key the name of the set-up, the pair and the mark stand before it. -/
def Call.input : Call → Bytes
  | .join rid a b => rid ++ le 1 a ++ le 1 b
  | .pad r g => le 2 r ++ g
  | .verdict v g => le 1 v ++ g
  | .tag r g a b => le 2 r ++ g ++ (le 1 a ++ le 1 b)
  | .key u => le 4 u.set
  | .send a b => le 1 a ++ le 1 b
  | .echo a b h => le 1 a ++ le 1 b ++ h
  | .long _ s U rid => s ++ le 4 U ++ rid
  | .cover _ s B r g => s ++ le 4 B ++ le 1 r ++ g

/-- Numbers fit their bytes, and names of set-ups have 64 bytes. -/
def Call.Formed : Call → Prop
  | .join _ a b | .send a b | .echo a b _ => a < 256 ∧ b < 256
  | .pad r _ => r < 256 ^ 2
  | .verdict v _ => v < 256
  | .tag r _ a b => r < 256 ^ 2 ∧ a < 256 ∧ b < 256
  | .key u => u.set < 256 ^ 4
  | .long _ s U _ => s.length = 64 ∧ U < 256 ^ 4
  | .cover _ s B r _ => s.length = 64 ∧ B < 256 ^ 4 ∧ r < 256

/-- **One label and one input name one call,** and each label starts as those that the call pair refuses to callers. -/
def Apart : Prop := (∀ c c' : Call, c.Formed → c'.Formed → text c.label = text c'.label → c.input = c'.input → c = c') ∧
  ∀ c : Call, (text c.label).take 12 = text "seed-engine/"

/-- The stream of a call under the pair key with l, after the mark. -/
def Call.on (c : Call) (k : keys.Keys) (l : ℕ) : Tape := tape k l c.label c.input
def Call.at (c : Call) (h : Stock) (l : ℕ) : Tape := h.tape l c.label c.input
def Call.under (c : Bundled) (k : keys.Keys) (b r : ℕ) (g : Bytes) : Tape :=
  let x := Call.cover c (bytes k.«name».val) (nats k.crews.val)[b]! r g
  prf (keyList k.covers)[b]! x.label x.input

/-- **The specification makes these calls.** -/
def Made : Prop :=
  (∀ k id l a b, joinMac k id l a b = read ((Call.join id a b).on k l) 0 32) ∧
  (∀ (x y : Party) k m, x.round k = .ok (.ok m, y) → ∃ parts, (((listed (preparers x.plan)).erase x.me).foldlM (init := x.mine.map x.part) fun v l =>
      let c := Call.pad (x.done + 1) x.g
      Party.padded (padTape k l c.label c.input) l (x.me < l) (x.mine.map (step x.plan)) v 0) = some parts ∧
    (List.zipWith (Party.written x.plan) (x.mine.map (step x.plan)) parts).flatten <:+ m) ∧
  (∀ k rings u g ends v, covered k rings u g ends v = ends.foldlM (init := v) fun v l =>
    (nextVecs ((Call.verdict u g).on k l) 0 rings).map (List.zipWith (Vec.move (k.me.val < l)) v)) ∧
  (∀ k r g l a b, sealTag k r g l a b = read ((Call.tag r g a b).on k l) 0 32) ∧
  (∀ (h : Stock) u, ∃ l, h.derived u = read ((Call.key u).at h l) 0 32) ∧
  (∀ (h : Stock) l a b, h.mac l a b = read ((Call.echo a b (h.both l)).at h l) 0 32) ∧
  (∀ κ (h : Holder) c r, h.make κ c = .ok r →
    r.2 = (others h.n h.me).flatMap fun v => padded ((Call.send h.me v).at r.1.toStock v) ((sends h.terms h.me v).flatMap r.1.key)) ∧
  (∀ seed u s U rid, kappa seed u s U rid = read (prf seed (Call.long u s U rid).label (Call.long u s U rid).input) 0 64) ∧
  ∀ k r g n, (∀ b, coverDraw k r g n b = manyBelowQ (Call.under .residues k b r g) n 0 ∧
      coverDrawS k r g n b = manyBelowP (Call.under .short k b r g) n 0) ∧
    (∀ i, coverBits k r g n i = ∑ b ∈ Finset.range k.crews.val.length,
      planePoint (degreeOf k.terms) n (read (Call.under .bits k b r g) 0 (degreeOf k.terms * n / 8)) i *
        coverWord k.terms.n.val k.terms.slots.val (pointE (degreeOf k.terms)) (slotE k.terms) (nats k.crews.val)[b]! k.me.val) ∧
    ∀ c a i, coverRing k r g n c a i = ∑ b ∈ Finset.range k.crews.val.length,
      ringPoint (degreeOf k.terms) n c (read (Call.under .ring k b r g) a ((degreeOf k.terms * c * n + 7) / 8)) i *
        coverWord k.terms.n.val k.terms.slots.val (pointZ (degreeOf k.terms) n) (slotZ k.terms n) (nats k.crews.val)[b]! k.me.val

/-! ## The calls of H' -/
/-- The uses whose input stands here as one string. -/
inductive Whole | name | salt | holders | terms | sealedName | ciphertext | coins | pair | sealedPair | both | seed | coverSeed

inductive Ask
  | whole (u : Whole) (x : Bytes)
  | chain (r : ℕ) (g e : Bytes)
  | part (r : ℕ) (g : Bytes) (i : ℕ) (e : Bytes)
  | coin (rid : Bytes) (i : ℕ) (o : Bytes)
  | link (g : Bytes) (p i : ℕ) (h y : Bytes)
  | page (κ : Bytes) (n : ℕ)
  | «seal» (guards r j : ℕ) (g tags : Bytes)

def Ask.label : Ask → String
  | .whole .name _ => "seed-engine/name"
  | .whole .salt _ => "seed-engine/setup-salt"
  | .whole .holders _ => "seed-engine/holders"
  | .whole .terms _ => "seed-engine/setup-name"
  | .whole .sealedName _ => "seed-engine/sealed-name"
  | .whole .ciphertext _ => "seed-engine/ciphertext"
  | .whole .coins _ => "seed-engine/setup-coins"
  | .whole .pair _ => "seed-engine/setup-pair"
  | .whole .sealedPair _ => "seed-engine/sealed-pair"
  | .whole .both _ => "seed-engine/setup-both"
  | .whole .seed _ => "seed-engine/setup-seed"
  | .whole .coverSeed _ => "seed-engine/cover-seed"
  | .chain .. => "seed-engine/chain"
  | .part .. => "seed-engine/part"
  | .coin .. => "seed-engine/coin"
  | .link .. => "seed-engine/link"
  | .page .. => "seed-engine/long"
  | .«seal» .. => "seed-engine/seal"

def Ask.input : Ask → Bytes
  | .whole _ x => x
  | .chain r g e => le 2 r ++ g ++ e
  | .part r g i e => le 2 r ++ g ++ le 1 i ++ e
  | .coin rid i o => rid ++ le 1 i ++ o
  | .link g p i h y => g ++ le 1 p ++ le 2 i ++ h ++ y
  | .page κ n => κ ++ le 16 n
  | .«seal» guards r j g tags => le 4 guards ++ le 2 r ++ le 1 j ++ g ++ tags

/-- Numbers fit their bytes, and digests have 64 bytes. -/
def Ask.Formed : Ask → Prop
  | .whole .. => True
  | .chain r g _ => r < 256 ^ 2 ∧ g.length = 64
  | .part r g i _ => r < 256 ^ 2 ∧ g.length = 64 ∧ i < 256
  | .coin rid i _ => rid.length = 64 ∧ i < 256
  | .link g p i h _ => g.length = 64 ∧ p < 256 ∧ i < 256 ^ 2 ∧ h.length = 64
  | .page _ n => n < 256 ^ 16
  | .«seal» guards r j g _ => guards < 256 ^ 4 ∧ r < 256 ^ 2 ∧ j < 256 ∧ g.length = 64

/-- **One label and one input name one call of H'.** -/
def AsksApart : Prop := ∀ c c' : Ask, c.Formed → c'.Formed → text c.label = text c'.label → c.input = c'.input → c = c'

/-- The answer, and its first 64 bytes. -/
def Ask.tape (c : Ask) : Tape := oracle c.label c.input
def Ask.digest (c : Ask) : Bytes := read c.tape 0 64

/-- **The specification makes these calls.** -/
def Asked : Prop :=
  (∀ r held, rid r held = (Ask.whole .name (nameInput r held)).digest) ∧
  (∀ (x y : Party) reply a, x.taken reply = .ok (a, y) → y.done ≠ x.done →
    y.g = (Ask.chain (x.done + 1) x.g (rebuilt x.plan (x.done + 1) x.me reply x.lists)).digest) ∧
  (∀ r g i e, partHash r g i e = (Ask.part r g i e).digest) ∧
  (∀ P id x i, coinTape P id x i = (Ask.coin id (i + 1) (kBytes ((replyAt P x (coinPlace P i)).ks.getD 0 0))).tape) ∧
  (∀ g p i h part, linkTape g p i h part = (Ask.link g p (i + 1) h (kBytes part.1 ++ kBytes part.2)).tape) ∧
  (∀ aes κ j, longTape aes .Keccak κ j = (Ask.page κ (j / 1088)).tape (j % 1088)) ∧
  (∀ guards r j g tags b, underSeal guards r j g tags b = xorBytes b (read (Ask.seal guards r j g tags).tape 0 b.length)) ∧
  (∀ s, saltOf s = (Ask.whole .salt s).digest) ∧ (∀ kems, holdersOf kems = (Ask.whole .holders kems.flatten).digest) ∧
  (∀ t kems salts, nameOf t kems salts = (Ask.whole .terms (termBytes t.toTerms ++ kems.flatten ++ salts ++ Kin.familyOf t.on)).digest) ∧
  (∀ sid, sealedName sid = (Ask.whole .sealedName sid).digest) ∧ (∀ c, sentOf c = (Ask.whole .ciphertext c).digest) ∧
  (∀ d s sid j l, coinsOf d s sid j l = read (Ask.whole .coins (d ++ s ++ sid ++ le 1 j ++ le 1 l)).tape 0 32) ∧
  (∀ sid a b both ab ba, pairOf sid a b both ab ba =
    read (Ask.whole (if both.isSome then .sealedPair else .pair) (sid ++ le 1 a ++ le 1 b ++ both.getD [] ++ ab ++ ba)).tape 0 32) ∧
  ∀ (h : Stock) l, h.both l = (Ask.whole .both (((heldBy h.terms h.me).filter fun u => !u.set.testBit l).flatMap fun u =>
    (Ask.whole (if u.cover then .coverSeed else .seed) (h.key u ++ h.sid ++ le 4 u.set)).digest)).digest

end Refine.SeedEngine.Labels
