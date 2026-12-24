import Refine.Pingo.Statement.Plays
/-! # The table reads distinct calls from distinct places

Each oracle and each cell of the table of Statement.Plays is read from one stream. Under the premise Agree, distinct calls of the oracles in the
ranges of Used have distinct labels or lists of parts, apart from a commitment and its pads, and distinct cells of active parties,
in the table of one block, name distinct streams or distinct bits. OneToOne takes lists of parts below 2^61 bytes on to strings.

Not claimed, and read off the definitions: that the calls of the steps lie in these ranges (they do on encoded requests and on the
code's draws), that tapes of distinct groups and labels of oracles, tapes and draws are apart, and that the parts of one answer
are apart. The strings of rotations are outside, and FIPS 204's hash is SHAKE256 on the string itself. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry)
open Refine.Pingo.Signer (sizes)
open List (ofFn)
variable {Γ : Family}
namespace World
variable (W : World Γ)

/-- The label and the parts that a call hashes. -/
def hashed : Ora Γ → Option (String × List Bytes)
  | .first y => some ("pingo/fold", [[0], statement (named y.1.pid y.1.b y.1.i) (ofFn y.1.ct) y.1.k (ofFn y.1.pick), two y.sent.val,
      (order (Sum.elim y.leaf y.later)).flatMap put16])
  | .level l h v => some ("pingo/fold", [[.ofNat 256 (l + 1)], ofFn h, putF v.1, putF v.2])
  | .last h x => some ("pingo/fold", [[10], ofFn h, putF x])
  | .view u => some ("pingo/view", ofFn u.ct :: (two u.k ++ ofFn u.pick ++ scores u.o) :: ofFn fun a => putProof (Γ := Γ) (u.π a))
  | .other (.digest (.pool L list)) => some ("pingo/pool",
      [W.K.kid, Pingo.request (ofFn fun p => (L.S p).val) L.blocks L.size, (ofFn fun p => ofFn (list p)).flatten])
  | .other (.digest (.leaf pid b k i salt v)) =>
      some ("pingo/leaf", [named pid b i, two k, ofFn salt, ((order (Sum.elim v 0)).take 258).flatMap put16])
  | .other (.digest (.node pid b i p x y)) => some ("pingo/node", [named pid b i, le 4 p, ofFn x, ofFn y])
  | .other (.digest (.list pid m)) => some ("pingo/list", ofFn pid :: ofFn fun p => W.putRoots (m p))
  | .other (.digest (.turn lst g d a)) => some ("pingo/turn", [ofFn lst, ofFn g, (W.putCoins d).flatMap two, (ofFn a).flatMap putF])
  | .other (.digest (.commit pid b i sd)) | .other (.pad pid b i sd _) => some ("pingo/commit", [named pid b i, ofFn sd])
  | .other (.digest (.sum pid b x)) => some ("pingo/sum", [ofFn pid, two b, putBits (.replicate (W.L.size * 1536) 10) (W.putCells x)])
  | .other (.digest (.content tr b mu cm sum)) => some ("pingo/content", [ofFn tr, two b, mu, (ofFn fun a => ofFn (cm a)).flatten, ofFn sum])
  | .other (.cover ct p i g) => some ("pingo/cover", [ofFn ct, two p, two i, ofFn g])
  | .other (.lock vw i x) => some ("pingo/lock", [ofFn vw, two i, putF x])
  | .other (.twist ..) | .other (.fips _) => none
/-- The bytes of its stream that a call reads: the first place and the count. -/
def span : Ora Γ → ℕ × ℕ
  | .first _ => (0, 64 + 32 * 37) | .level .. => (0, 96) | .last .. => (0, 32) | .view _ => (0, 64 + 32 * Γ.row.active)
  | .other (.pad _ _ _ _ k) => (64 + 1920 * k, 1920) | .other (.cover ..) => (0, 48) | .other (.lock ..) => (0, 12800)
  | .other _ => (0, 64)
/-- How a call reads its stream. -/
def reading : (z : Ora Γ) → Flow → z.Ans
  | .first _, f => (fix 64 (read f 0 64), fun i => drawF f (64 + 32 * i.val))
  | .level .., f => (fix 64 (read f 0 64), drawF f 64)
  | .last .., f => drawF f 0
  | .view _, f => (fix 64 (read f 0 64), fun p => drawF f (64 + 32 * p.val))
  | .other (.digest _), f => fix 64 (read f 0 64)
  | .other (.pad _ _ _ _ k), f => fun c => (number (read f (64 + 5 * ((k.val * 1536 + c.val) / 4)) 5) / 2 ^ (10 * ((k.val * 1536 + c.val) % 4)) % 1024 : ℕ)
  | .other (.cover ..), f => fix 48 (read f 0 48)
  | .other (.lock ..), f => vector f 0
  | .other (.twist tr b k i), _ => W.oracle (.other (.twist tr b k i))
  | .other (.fips y), _ => W.oracle (.other (.fips y))
/-- The ranges of the calls. -/
def Used : Ora Γ → Prop
  | .first y => ∀ e, Relation.Fits 128 (Sum.elim y.leaf y.later e)
  | .level l .. => l < 9
  | .view u => ∀ a, W.Shaped (u.π a)
  | .other (.digest (.leaf _ _ _ _ _ v)) => ∀ e, Relation.Fits 128 (v e)
  | .other (.digest (.node _ _ _ p _ _)) => p < 2 ^ 32
  | .other (.digest (.list _ m)) => ∀ p, (m p).Shaped W.L p
  | .other (.digest (.turn _ _ d _)) => W.Cut d
  | .other (.digest (.sum _ _ x)) => ∀ k, W.L.size ≤ k → x k = 0
  | _ => True

/-- The label and input of the stream of a cell, its first bit and its count of bits, in the table for block b. -/
def spot (b : ℕ) : Cell Γ → (String × Bytes) × ℕ × ℕ
  | .bit pid n k p l => (("pingo/bit", input (ofFn pid) [n]), 16 * (k * Γ.row.active + W.slotOf n (W.L.S p)) + l, 1)
  | .piece (.kappa pid n i e) => (("pingo/kappa", input (ofFn pid) [n, i]), place (.replicate 128 Relation.kappaSize) e, Masks.width (14 + 43))
  | .piece (.leaf pid n i e) => (("pingo/early", named pid n i), place (sizes.take 258) e.index, Masks.width (e.size + 43))
  | .piece (.later ct k i e) => (("pingo/late", named ct k i), place (sizes.drop 258) (e.index - 258), Masks.width (e.size + 43))
  | .elem (.fold ct k i m) => (("pingo/late", named ct k i),
      64 * ((place (sizes.drop 258) 53 + 63) / 64) + 256 * m.elim 18 fun x => 2 * x.1 + x.2.toNat, 256)
  | .elem (.toss lst) => (("pingo/toss", ofFn lst), 0, 256)
  | .elem (.key vw i) => (("pingo/key", ofFn vw), 256 * W.slotOf b i, 256)
  | .elem (.blind vw i) => (("pingo/blind", ofFn vw), 256 * W.slotOf b i, 256)
  | .elem (.pad vw i) => (("pingo/pad", ofFn vw), 256 * W.slotOf b i, 256)
  | .gate ct p i => (("pingo/gate", input (ofFn ct) [p, i]), 0, 256)
  | .mask vw => (("pingo/mask", ofFn vw), 0, 102400)
/-- Bits belong to an active place, and keys, blinds and pads to a party that is active in block b. -/
def Seated (b : ℕ) : Cell Γ → Prop
  | .bit _ n _ p _ => Γ.Active n p
  | .elem (.key _ i) | .elem (.blind _ i) | .elem (.pad _ i) => ∃ a, W.L.S (Γ.seat W.K.j b a) = i
  | _ => True
end World
/-- Two ranges of places do not meet. -/
def Clear (x y : ℕ × ℕ) : Prop := x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

/-- Each answer is read from the stream of its label and parts, and from the bytes of its span alone. -/
def ReadsOracle : Prop := ∀ (Γ : Family) (W : World Γ) z, (∀ h ∈ W.hashed z, W.oracle z = W.reading z (stream cshake h.1 h.2)) ∧
  ∀ f f' : Flow, (∀ i < (World.span z).2, f ((World.span z).1 + i) = f' ((World.span z).1 + i)) → W.reading z f = W.reading z f'
/-- Distinct calls in these ranges have distinct labels or lists of parts, or read distinct bytes. -/
def OraclesApart : Prop := ∀ (Γ : Family) (W : World Γ) z z' h, W.Agree → W.Used z → W.Used z' → h ∈ W.hashed z → h ∈ W.hashed z' →
  z = z' ∨ Clear (World.span z) (World.span z')
/-- A cell depends on the bits of its spot alone, in the stream of the set or of the pair. -/
def ReadsTape : Prop := ∀ (Γ : Family) (W : World Γ) b c (s t s' t' : String → Bytes → Flow), let x := W.spot b c
  (∀ i < x.2.2, bitsOf (s x.1.1 x.1.2) (x.2.1 + i) = bitsOf (s' x.1.1 x.1.2) (x.2.1 + i) ∧
    bitsOf (t x.1.1 x.1.2) (x.2.1 + i) = bitsOf (t' x.1.1 x.1.2) (x.2.1 + i)) → W.cell b s t c = W.cell b s' t' c
/-- Distinct cells of active parties name distinct streams, or distinct bits. -/
def CellsApart : Prop := ∀ (Γ : Family) (W : World Γ) b c c', W.Agree → W.Seated b c → W.Seated b c' → (W.spot b c).1 = (W.spot b c').1 →
  c = c' ∨ Clear (W.spot b c).2 (W.spot b c').2

def Apart : Prop := ReadsOracle ∧ OraclesApart ∧ ReadsTape ∧ CellsApart

end Refine.Pingo
