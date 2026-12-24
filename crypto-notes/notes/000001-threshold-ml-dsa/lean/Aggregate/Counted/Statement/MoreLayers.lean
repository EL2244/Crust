import Aggregate.Counted.Statement.TwoLayer
import Aggregate.RingForm.Statement
import Aggregate.High.Statement
/-! # The ring form and the form near category 3, with counted reductions

The bounds of `Aggregate.RingForm.OnDemand`, with salts on request, and of `Aggregate.High.OnDemand`, with programs of the step
machine for their forgers, testers and players, on the lists that `Expands` admits. Models, extractors, lent routines, prices,
what is not counted and the heuristic on ExpandA at registration are those of `Statement.TwoLayer`, with ring-LWE of degree 4,096
and one sample for an entry. An entry takes one product in the ring and one pass over a stream of 8,600 draws. The root, the keys
and the matrices of the systems are free, and in the ring form also the hash of messages and the places of digest words. Prices
and the inner game have content only at the built ones. Both bounds end at that game, which stays an assumption on the fixed
inner hash. Near category 3 a salt is always drawn, values of the hash have 216 words, and the list decoder takes under 2^98 gates
(`High.Decoded`), so the end is priced at 2^99. A forger there does not read the witness (`Aggregate.Unread`), and the claim for all
prices lets its end cost less. At 2^170 calls the log holds about 2^184 bits. Wins are shown at zero matrices alone. -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Form Digest.Family
open Fips204 (real Bound)
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cell)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Lst Addr SName)
open Aggregate.Iop.Fields (K)
open Cost.Data (code)

/-! ## The ring form -/
instance : Data (RP (ring 4096)) := inferInstanceAs (Data (Fin 4096 → ZMod Digest.P))
/-- The free fields, the extractor, the signers' bounds on loops and registration's bound on draws. -/
structure Ringed where (F₀ : Iop.KeyLists.Fixed Reader.Nw) (e : Reading RingForm.Outer.Claim) (b : Bound) (v : ℕ)
/-- The fields with the list decoder at Koetter's interpolation. -/
abbrev Ringed.fixed (i : Ringed) := RingForm.closed i.F₀ Outer.koetter
/-- The ring form with the extractor `e`. The check and the relation, and so the game and the inner game, stay the same. -/
def Ringed.form (i : Ringed) : Form (mldsa65 real i.b) RingForm.digest := { RingForm.form i.fixed i.b Built.onRequest with
  proof := (Outer.Check.keyed { RingForm.Outer.core i.fixed with extract := i.e } Reader.cv).system
  digest := (RingForm.form i.fixed i.b Built.onRequest).digest }
/-- The scheme on the wire, with the output of the module form. A refused list leaves an empty list and no bytes. -/
def ringLayer (i : Ringed) : Setting where
  Γ := mldsa65 real i.b
  Place := Addr
  Y := Handed
  D := RingForm.digest
  F := i.form
  P := Streams.pointwise RingForm.source Addr
  names := RingForm.named
  most := 16321
  addr := Iop.KeyLists.addr
  said y := ((⟨if Expands i.v 16320 y.1 then y.1 else [], y.2.1, y.2.2.1, y.2.2.2.1.elim .each .one,
    if Expands i.v 16320 y.1 then y.2.2.2.2 else []⟩ : RingForm.Sub), ())
  cell := inferInstanceAs (Data (Option (Fin 8 → Word) × Cell Reader.Srt))
  value := inferInstanceAs (Data (Fin 110 → Word))
  entry := inferInstanceAs (Data (Draws 8600))
  list := inferInstanceAs (Data (Lst ⊕ SName))
  salt := inferInstanceAs (Data Iop.KeyLists.Salt)
  someOut := ⟨([], 0, Reader.cut [], .inr [], [])⟩
instance (i) : Data (ringLayer i).P.Secret := inferInstanceAs (Data (Fin 1 → Secret (ring 4096)))
instance (i) : Data (ringLayer i).P.Coins :=
  inferInstanceAs (Data ((Fin 1 → (Fin 1 → RP (ring 4096)) × (Fin 1 → Coins (ring 4096) 6)) × Draws 8600))
/-- The extractor follows the model's. -/
def Ringed.Good (i : Ringed) : Prop := Follows (RingForm.Outer.core i.fixed).extract i.e
/-- **The bound for the ring form.** For each key there are one tester against ring-LWE, one forger and one player. The model's own
extractor is one of those that follow it, and gives the form of `Aggregate.RingForm`. -/
def RingBound : Prop :=
  (∀ i : Ringed, i.e = (RingForm.Outer.core i.fixed).extract → i.Good ∧ i.form = RingForm.form i.fixed i.b Built.onRequest) ∧
  ThreePrograms ringLayer Ringed.Good (ring 4096) (fun _ => RingForm.source.write) (fun _ => wordsOfTable) (fun _ => tableOfWords)
    1692 Outer.error
/-- **The bound at the prices.** -/
def RingPriced : Prop := ThreePriced ringLayer (fun i => i.Good ∧ i.b = Forgers.priced ∧ i.v = 1024) (ring 4096)
  (fun _ => RingForm.source.write) (fun _ => wordsOfTable) (fun _ => tableOfWords) 1692 Outer.error

/-! ## The form near category 3 -/
instance : Data (RP (shown 1024)) := inferInstanceAs (Data (Fin 4096 → ZMod Digest.P))
/-- The free fields, an extractor on one copy of the hash, the signers' bounds on loops and registration's bound on draws. -/
structure Raised where
  F : High.Fixed
  e : (Cell Flat3.Srt → Option Flat3.Val) → (Cell Flat3.Srt → Option Flat3.Val) → High.Claim → Unit → ℕ → K
  b : Bound
  v : ℕ
/-- The form with the extractor `e`. The check and the relation stay the same. -/
def Raised.form (i : Raised) : Form (mldsa65 real i.b) High.digest := High.form i.F { High.engine i.F with
  extract := fun R x => (Outer.Check.keyed { High.core i.F with extract := i.e } Flat3.cv).extract R R x () } i.b
/-- The scheme on the wire, with the output of the tree. A refused list leaves an empty list and no bytes. -/
def highLayer (i : Raised) : Setting where
  Γ := mldsa65 real i.b
  Place := Addr
  Y := Lst × Iop.KeyLists.Salt × Words Reader.Nw × Bytes × Bytes
  D := High.digest
  F := i.form
  P := Streams.pointwise High.source Addr
  names := High.named
  most := 1025
  addr := Iop.KeyLists.addr
  said y := ((⟨if Expands i.v 1024 y.1 then y.1 else [], y.2.1, y.2.2.1, y.2.2.2.1,
    if Expands i.v 1024 y.1 then y.2.2.2.2 else []⟩ : High.Sub), ())
  cell := inferInstanceAs (Data (Option (Fin 8 → Word) × Cell Flat3.Srt))
  value := inferInstanceAs (Data (Fin 216 → Word))
  entry := inferInstanceAs (Data (Draws 8600))
  list := inferInstanceAs (Data Lst)
  salt := inferInstanceAs (Data Iop.KeyLists.Salt)
  someOut := ⟨([], 0, Reader.cut [], [], [])⟩
instance (i) : Data (highLayer i).P.Secret := inferInstanceAs (Data (Fin 1 → Secret (shown 1024)))
instance (i) : Data (highLayer i).P.Coins :=
  inferInstanceAs (Data ((Fin 1 → (Fin 1 → RP (shown 1024)) × (Fin 1 → Coins (shown 1024) 6)) × Draws 8600))
/-- The extractor is the model's where no two cells of one label share a digest, and its tables are zero from 2^22 on. -/
def Raised.Good (i : Raised) : Prop :=
  (∀ R D x π, ¬ (High.gameAt i.F).system.sys.ST D → i.e R D x π = (High.core i.F).extract R D x π) ∧
    ∀ R D x π j, 2 ^ 22 ≤ j → i.e R D x π j = 0
/-- The codes of the setting and of the three roles fit, with 2^14 bits for values and salts. -/
def Raised.Fit (i : Raised) : Prop := (highLayer i).Fits (2 ^ 20) 2048 (2 ^ 25) (2 ^ 14) ∧ (forger (highLayer i)).Fits (2 ^ 20) (2 ^ 29) ∧
  (∀ r, (tester (X := highLayer i) (p := shown 1024) High.source.write (highLayer i).F.proof.rel r).Fits (2 ^ 20) (2 ^ 29)) ∧
  (player (X := highLayer i) wordsOfTable).Fits (2 ^ 20) (2 ^ 29)
/-- **The bound near category 3.** For each key there are one tester against ring-LWE, one forger and one player. The model's own
extractor is one of those that follow it, and gives the form of `Aggregate.High`. The programs are fixed first. -/
def HighBound : Prop := (∀ i : Raised, i.e = (High.core i.F).extract → i.Good ∧ i.form = High.scheme i.F i.b) ∧
  ∀ U, ∃ M T Z : Fin U → Reduction,
    (∀ u, (M u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧ (T u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size ∧ (Z u).size ≤ 2 ^ 13 + 2 ^ 5 * U.size) ∧
    ∀ i : Raised, i.Good → i.Fit ∧ ∀ p x (B : Player (highLayer i) U), Capped B x →
      Bounded (shown 1024) High.source.write wordsOfTable tableOfWords p M T Z
        (fun m a => steps p U (2 ^ 20) 2048 (2 ^ 25) (2 ^ 14) (2 ^ 29) m 1025 a x) (High.error x.n) x B
/-- The prices of the two-layer form, with 2^14 for a value of the hash and 2^99 for the end. -/
def highPrices (request : ℕ) : Prices := ⟨{ (layerPrices request).toPrices with draw := 2 ^ 14, decode := 2 ^ 99 }, 2 ^ 34⟩
/-- At these prices a program takes 2^100 steps, 2^19 for each call of the outer hash or registration, and the rest as in
`layerRounded`. -/
def highRounded (ζ : ℕ) (x : Caps) (m a : ℕ) : ℕ :=
  2 ^ 100 + x.q * 2 ^ 40 + x.r * 2 ^ 37 + (x.n + x.g) * 2 ^ 19 + x.t * 2 ^ 7 + x.m * 2 ^ 12 + (a + m * (x.r + 1025)) * ζ
/-- The rounded count holds for up to 16,384 honest keys and outputs of 2^32 bits. With 2^64 moves of each kind and 2^20 bits for
each it is 2^105, and with 2^170 calls of the hash, of 2^11 bits each, it is 2^190. Each bit of a call is charged, while an attacker that keeps the state after a prefix pays about one block for a long call. For such
calls the factor is larger: 2^193 or more for calls of 2,048 words. -/
def HighSteps : Prop := (∀ ζ x a, ∀ U ≤ 16384, ∀ m ≤ 1, x.o ≤ 2 ^ 32 →
    steps (highPrices ζ) U (2 ^ 20) 2048 (2 ^ 25) (2 ^ 14) (2 ^ 29) m 1025 a x ≤ highRounded ζ x m a) ∧
  highRounded 0 ⟨2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 86, 0, 2 ^ 64, 2 ^ 84⟩ 0 0 ≤ 2 ^ 105 ∧
  highRounded 0 ⟨2 ^ 64, 2 ^ 64, 2 ^ 64, 2 ^ 170, 2 ^ 181, 0, 2 ^ 64, 2 ^ 84⟩ 0 0 ≤ 2 ^ 190
/-- **The bound at the prices.** -/
def HighPriced : Prop := ∀ U ≤ 16384, ∃ M T Z : Fin U → Reduction,
  (∀ u, (M u).size ≤ 2 ^ 14 ∧ (T u).size ≤ 2 ^ 14 ∧ (Z u).size ≤ 2 ^ 14) ∧
  ∀ (i : Raised) ζ x (B : Player (highLayer i) U), i.Good → i.b = Forgers.priced → i.v = 1024 → Capped B x → x.o ≤ 2 ^ 32 →
    i.Fit ∧ Bounded (shown 1024) High.source.write wordsOfTable tableOfWords (highPrices ζ) M T Z (highRounded ζ x)
      (High.error x.n) x B
end Aggregate.Planted
