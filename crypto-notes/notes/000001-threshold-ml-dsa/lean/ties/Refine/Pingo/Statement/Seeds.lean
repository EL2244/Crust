import Refine.Pingo.Statement.Values
import Pingo.Masks.Statement.Piece
import Pingo.Seeds.Statement.Sharing
/-! # Values from seeds -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (keccakP)

/-- A stream of bytes as a stream of bits. -/
def bitsOf (f : Flow) : Masks.Stream := fun i => (f (i / 8)).val.testBit (i % 8)
/-- The integer pieces of the sizes m follow one another, each read as the model reads it at the step 2^(m + 43). -/
def place (m : List ℕ) (e : ℕ) : ℕ := ((m.take e).map fun k => Masks.width (k + 43)).sum
def piece (f : Flow) (m : List ℕ) (e : ℕ) : ℤ := Masks.read (m[e]! + 43) (bitsOf f) (place m e)
/-- The pieces in the field follow from the next whole word on. -/
def element (f : Flow) (m : List ℕ) (e : ℕ) : F := drawF f (8 * ((place m m.length + 63) / 64) + 32 * e)

/-- The four lanes are Keccak-f, and each way to start them gives streams of cSHAKE256 or SHAKE256. -/
def Streams : Prop := Words64 →
  (∀ a b, stream.permute a b ⦃ a' _ => ∀ l < 4, lane a' l = keccakP 24 (lane a l) ⦄) ∧
  (∀ x f k, Ahead x f k → stream.Four.block x ⦃ w y => w.length = 17 ∧ WordsOf w.val f (17 * k) ∧ Ahead y f (k + 1) ⦄) ∧
  (∀ x : Slice Lanes, ∀ m : ℕ → Bytes, (∀ l < 4, m l = x.val.flatMap fun w => le 8 (w.val[l]!).val) →
    stream.Four.shake256 x ⦃ r => Ahead r (fun l => Fips204.real.H (m l)) 0 ⦄) ∧
  ∀ t l, Named t l →
    (∀ seeds groups (x : Slice U8), x.length ≤ 95 → (stream.Label.new t >>= (stream.Four.new · seeds groups x)) ⦃ r =>
      Ahead r (fun i => seeded l (bytes (seeds.val[i]!).val) (groups.val[i]!).val (bytes x.val)) 0 ⦄) ∧
    (∀ s, stream.Four.private t s ⦃ r => Ahead r (fun i => seeded l ((bytes s.val).take 32) i ((bytes s.val).drop 32)) 0 ⦄) ∧
    (∀ x, (stream.Label.new t >>= (stream.Four.labelled · x)) ⦃ r =>
      Ahead r (fun i => cshake l (x.val.flatMap fun w => le 8 (w.val[i]!).val)) 0 ⦄) ∧
    ∀ seed group (x : Slice U8), stream.one t seed group x ⦃ r => Gives r (seeded l (bytes seed.val) group.val (bytes x.val)) 0 ⦄

/-- known gives the model's values of masks that the signer knows and its points of them, points its points of the masks of
another owner, and common its point of a value that all sets feed. -/
def Masked : Prop := Words64 → ∀ T f (π : Places T F) s j (g : Sets T f → ℕ) σ, Counts π → IsSeeds π s j g σ →
  ∀ t l (x m : Slice U8) (n : Usize), Named t l → x.length ≤ 95 → (∀ k ∈ m.val, k.val ≤ 63) → m.length < 2 ^ 16 → n.val < 2 ^ 16 →
  let int (e : ℕ) (U : Sets T f) := piece (seeded l (σ U) (g U) (bytes x.val)) (nats m.val) e
  let el (e : ℕ) (U : Sets T f) := element (seeded l (σ U) (g U) (bytes x.val)) (nats m.val) e
  let Points (i : Fin T) (p : seeds.Points) :=
    Holds p.ints.val ((List.range m.length).map fun e => π.point (without i fun U => (int e U : F)) j) ∧
    Holds p.fields.val ((List.range n.val).map fun e => π.point (without i (el e)) j)
  seeds.Seeds.known s t x m n ⦃ r => ints r.ints.val = (List.range m.length).map (fun e => value (without j (int e))) ∧
    Holds r.fields.val ((List.range n.val).map fun e => value (without j (el e))) ∧ Points j r.points ⦄ ∧
  (∀ (i : Fin T) (o : Usize), o.val = i → seeds.Seeds.points s o t x m n ⦃ Points i ⦄) ∧
  seeds.Seeds.common s t x ⦃ r => Is r (π.point (fun U => element (seeded l (σ U) (g U) (bytes x.val)) [] 0) j) ⦄

/-- new gives the seeds of the sets without the signer in rising order, each with the model's group of holders, and it gives them
at the sizes of the rows if the count of seeds is right.
lagrange gives the model's weights, and mask_of its mask of a score. -/
def Makes : Prop := Words64 → ∀ T (π : Places T F), Counts π →
  (∀ N f (S : Fin T ↪ Fin N) (set : Slice Usize) (f' me : Usize) v, N ≤ 64 → nats set.val = List.ofFn (S · |>.val) → f'.val = f →
    seeds.Seeds.new set f' me v ⦃ r => (SizesOfRow T f → me.val < T → v.length = (T - 1).choose f → r.isSome) ∧ ∀ s ∈ r, s.seeds = v ∧ s.me = me ∧ (nats s.sets.val).Pairwise (· < ·) ∧
      ∃ j σ, IsSeeds π s j (fun U : Sets T f => word (Seeds.group S U)) σ ⦄) ∧
  (∀ t : Usize, t.val = T → T ≤ 17 → seeds.lagrange t ⦃ r => Holds r.val (List.ofFn π.weight) ⦄) ∧
  ∀ f (i : Fin T) (b : Fin 13 → Sets T f → Bool) (s : Std.Array U16 13#usize), nats s.val = List.ofFn (fun l => Coin.bitSum i (b l)) →
    seeds.mask_of s ⦃ r => r.val = Coin.mask i b ⦄

def Sharing : Prop := Masked ∧ Makes

end Refine.Pingo
