import Refine.Ogive.Statement.Blocks
import Refine.Ogive.Statement.Desk
/-! # Blocks on agreeing states

These claims speak of the specification alone, and no claim shows that a run sets up their premises. The pads of Commit cancel in the opened sums, and the gates of Open cancel in the
seeds that the coordinator passes on. -/
noncomputable section
namespace Refine.Ogive
open Classical Common
open Fips204 (part)
variable (φ : Fns)

/-- The decoder undoes Enc. -/
def Decodes : Prop := ∀ ρ ∈ rows, ∀ v : List ℕ, v.length = 768 → (∀ y ∈ v, y < ρ.m) → ρ.dec (ρ.enc v) = some v
/-- r is the reply of party l to Commit on the seed sd: cm, the parts under their pads, and t more bytes. -/
def Sent (g : Group) (pid : Bytes) (a K l : ℕ) (sd : Bytes) (parts : ℕ → List ℕ) (t : ℕ) (r : Bytes) : Prop :=
  ∃ pads, ∃ tail : Bytes, (commitment φ g pid a K l sd).2 = some pads ∧ sd.length = 48 ∧ tail.length = t ∧
    (∀ j < K, (parts j).length = 768 ∧ ∀ y ∈ parts j, y < g.τ.row.m) ∧
    r = (commitment φ g pid a K l sd).1 ++ (upTo K fun j => g.τ.row.enc (plus g.τ.row.m (parts j) pads[j]!)).flatten ++ tail
/-- The link string that a party sends for a pool. It reads the signer's number and keys and the pool's pid, places, own place and link with its partner, and neither the link key that it took nor anything of a block. -/
def linkString (s : Signer) (x : Pool) : Bytes := xor (linkPad φ s x s.i) (x.links.head!.H φ "link" [Rust.le 2 x.mate] 32)
/-- A Commit that passes sends such a reply, on the pool and block of the request, the seed that it keeps and the parts of the
nonces that it draws. Among two pairs it ends in the link string. -/
def Commits : Prop := ∀ φ (K K' : Keeper) b r, K.s.g.τ.row ∈ rows → K.commit φ b = (K', .ok r) →
  ∃ x ∈ K.pools, ∃ y parts, (x.id = (readHead b).1 ∧ (y.pool, y.first, y.count) = readHead b ∧
      y.cm = (commitment φ K.s.g x.pid y.first y.count K.s.i y.sd).1 ∧ y.opened = none) ∧ K'.blocks = K.blocks ++ [y] ∧
    Sent φ K.s.g x.pid y.first y.count K.s.i y.sd parts (if K.s.g.τ.form = .three then 0 else 32) r ∧
    (K.s.g.τ.form ≠ .three → linkString φ K.s x <:+ r) ∧
    ∀ j < y.count, ∃ z, x.links.mapM (draw φ K.s.g · x.toss (y.first + j)) = some z ∧ y.drawn[j]! = z.map (·.1) ∧
      parts j = K.s.g.τ.row.partAt K.s.g.τ.form x.p z.head!.2 z.getLast!.2
/-- All places of the coordinator c have sent such replies r to the block x. -/
def AllSent (c : Coordinator) (x : Stocking) (sd : ℕ → Bytes) (parts : ℕ → ℕ → List ℕ) (r : ℕ → Bytes) : Prop :=
  c.g.τ.row ∈ rows ∧ c.g.τ.Serves c.set ∧ x.known c = .ok () ∧ x.cms = [] ∧
  ∀ p < c.g.τ.width, Sent φ c.g x.pid x.first x.count c.places[p]! (sd p) (parts p) (if x.links then 32 else 0) (r p)
/-- Then the coordinator takes the replies, its sums decode, and the true seeds open them to Opened of Add of the parts. -/
def Unpads : Prop := ∀ φ c x sd parts r, AllSent φ c x sd parts r →
  ∃ x' q sums, x.committed c (upTo c.g.τ.width r) = .ok (x', q) ∧ readSums c.g x'.sums x.count = .ok sums ∧
    openedSums φ c.g x.pid c.places x.first x.count x'.cms sums (upTo c.g.τ.width sd).flatten =
      .ok (upTo x.count fun j => let y := addHalves c.g.τ.form c.g.τ.row.m (parts · j); c.g.τ.row.opened (y.1 ++ y.2))
/-- Among three signers, where each place holds the values of the group that the place before it leads, the cross terms of Part
cancel. -/
def Joins : Prop := ∀ ρ ∈ rows, ∀ a : ℕ → ℕ → ℕ,
  addHalves .three ρ.m (fun p => ρ.partAt .three p (a p) (a ((p + 2) % 3))) =
    (upTo 768 fun i => (ρ.bracket (a 0 i + a 2 i) + ρ.bracket (a 1 i)) % ρ.m,
     upTo 768 fun i => (ρ.bracket (a 0 (i + 768) + a 1 (i + 768)) + ρ.bracket (a 2 (i + 768))) % ρ.m)
/-- The seed under the gates that the partners give, then the gates for the partners. -/
def Keeper.locked (K : Keeper) (x : Pool) (ct sd : Bytes) : Bytes :=
  let others := (partners K.s.g.τ.form x.p).map (x.places[·]!)
  others.foldl (fun z l => xor z (K.gate φ l l ct)) sd ++ others.flatMap fun l => K.gate φ l K.s.i ct
/-- An Open that passes sends this string, on the pool, the block and the content of the request, and it keeps the values of the sums in
the request. Among two pairs the request ends in a link string of 32 bytes. A pool with no link key takes its key from this string and keeps the string, and a pool with a key
holds this string already and stays as it is. -/
def Locks : Prop := ∀ φ (K K' : Keeper) b r, K.open φ b = (K', .ok r) → ∃ x ∈ K.pools, ∃ y ∈ K.blocks, ∃ sums,
  let c := 64 * x.places.length; let k := (readHead b).2.2
  let ct := content φ K.s.g x.pid x.set y.first k (part b 19 c) (part b (19 + c) (2 * k * K.s.g.τ.row.h))
  (x.id = (readHead b).1 ∧ y.pool = (readHead b).1 ∧ y.first = (readHead b).2.1) ∧
  K'.blocks.getLast? = some { y with opened := some (part b 19 c, sums, ct) } ∧ r = K.locked φ x ct y.sd ∧
  readSums K.s.g (part b (19 + c) (2 * k * K.s.g.τ.row.h)) k = .ok sums ∧
  (K.s.g.τ.form ≠ .three → let link := b.drop (19 + c + 2 * k * K.s.g.τ.row.h)
    link.length = 32 ∧ (x.link ≠ none → x.taken = link ∧ K'.pools = K.pools) ∧ (x.link = none → ∃ n, K.pools[n]? = some x ∧
      K'.pools = K.pools.set n { x with link := some (xor (linkPad φ K.s x x.mate) link), taken := link }))
/-- The keepers K sit at the places of one pool, and each two of them hold one key. -/
def Seated (τ : Terms) (K : ℕ → Keeper) (x : ℕ → Pool) (places : List ℕ) : Prop := ∀ p < τ.width,
  (K p).s.g.τ.form = τ.form ∧ (K p).s.i = places[p]! ∧ (x p).places = places ∧ (x p).p = p ∧
    ∀ l < τ.width, (K p).s.key places[l]! = (K l).s.key places[p]!
/-- On one content their gates cancel, and the coordinator finds each seed. -/
def Ungates : Prop := ∀ φ τ K x places ct (sd : ℕ → Bytes), Seated τ K x places → (∀ p < τ.width, (sd p).length = 48) →
  ∀ p < τ.width, Stocking.ungated (upTo τ.width fun l => (K l).locked φ (x l) ct (sd l)) τ.form p = sd p
/-- The premises are met in both kinds of form, on a block of one attempt, with link strings among two pairs, and on states made by hand. -/
def BlocksMet : Prop := ∀ φ, ∀ f ∈ [Form.three, .pairs],
  (∃ c x sd parts r, c.g.τ.form = f ∧ x.count = 1 ∧ x.links = decide (f ≠ .three) ∧ AllSent φ c x sd parts r) ∧ ∃ τ K x places, τ.form = f ∧ Seated τ K x places
end Refine.Ogive
