import Refine.SeedEngine.Proof.Draw.Weights
import Refine.SeedEngine.Proof.Draw.Spread
import Refine.SeedEngine.Proof.Draw.Parts
import Refine.SeedEngine.Proof.Draw.Room
import Refine.SeedEngine.Proof.Draw.Of
import Refine.SeedEngine.Proof.Draw.Words
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Gr.Lifts
import Refine.SeedEngine.Proof.Lam
import Refine.SeedEngine.Proof.Kernels
/-! # Terms for the proof on regions of numbers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

/-! ## Pieces -/
/-- The bytes of one unit of a region. -/
def unitSize : program.Unit → ℕ
  | .Number s => s.val
  | .String | .Up | .Small => 4
  | _ => 8
/-- Number i of a region, from the stream under the key κ. -/
def numberAt (aes : Cipher) (form : keys.Long) (G : Region) (κ : Bytes) (i : ℕ) : ℕ :=
  number (read (longTape aes form κ) (16 * G.start.val + unitSize G.unit * i) (unitSize G.unit))
/-- String i of eight bytes, or its spare if it is refused. -/
def stringAt (aes : Cipher) (form : keys.Long) (G : Region) (κ : Bytes) (i : ℕ) : ℕ :=
  if numberAt aes form G κ i < wideRoom then numberAt aes form G κ i else spareWide aes form κ (4 * G.start.val + 2 * i)
/-- The residue next to P r / 2^17, for the low 17 bits r. -/
def upOf (x : ℕ) : ℕ := 330 * q * (x % 2 ^ 17) + x % 2 ^ 17 / 2 ^ 16
/-- Piece i as the wires modulo 2^n read it. -/
def pieceZ (aes : Cipher) (form : keys.Long) (G : Region) (κ : Bytes) (i : ℕ) : ℕ :=
  if G.unit = .Down then 2 ^ 41 * (stringAt aes form G κ i % wideP) / wideP else numberAt aes form G κ i
/-- Piece i as the wires modulo P, and the wire modulo q of a small source, read it. -/
def pieceP (aes : Cipher) (form : keys.Long) (G : Region) (κ : Bytes) (i : ℕ) : ℕ :=
  if G.unit = .Up then upOf (numberAt aes form G κ i) else if G.unit = .Small then numberAt aes form G κ i % 2 ^ 26
  else stringAt aes form G κ i

/-! ## Weights -/
/-- The weight of the held set number i in the Galois ring, its coordinates as words, and its weight modulo P. -/
def weightG (k : keys.Keys) (slot n i : ℕ) : GR (degreeOf k.terms) n :=
  phi (pointG (degreeOf k.terms) n) (slotG k.terms n slot) (setAt k i) k.me.val
def wordG (k : keys.Keys) (slot i c : ℕ) : ℕ := if c < degreeOf k.terms then (coordsG _ 64 (weightG k slot 64 i))[c]! else 0
def weightP (k : keys.Keys) (i : ℕ) : Fp := phi pointP 0 (setAt k i) k.me.val
/-- The weights of the sets with one member. -/
def ratioG (k : keys.Keys) (slot n u : ℕ) : GR (degreeOf k.terms) n :=
  phi (pointG (degreeOf k.terms) n) (slotG k.terms n slot) (2 ^ u) k.me.val
/-- The tables in the Galois ring for a slot. -/
structure WeighsG (k : keys.Keys) (slot : ℕ) (w : draw.numbers.Weights) : Prop where
  small : Degree (degreeOf k.terms) ∧ degree w.points.val = degreeOf k.terms
  half : w.half.val = k.terms.n.val / 2
  low : w.low.val.length = 2 ^ w.half.val ∧ ∀ S < 2 ^ w.half.val,
    IsG (degreeOf k.terms) w.low.val[S]! fun n => bitsProd w.half.val (ratioG k slot n) S
  high : w.high.val.length = 2 ^ (k.terms.n.val - w.half.val) ∧ ∀ S < 2 ^ (k.terms.n.val - w.half.val),
    IsG (degreeOf k.terms) w.high.val[S]! fun n => bitsProd (k.terms.n.val - w.half.val) (fun u => ratioG k slot n (w.half.val + u)) S
  columns : ∀ d < 8, IsG (degreeOf k.terms) w.columns.val[d]! fun n => if d < degreeOf k.terms then
    bitsProd (k.terms.n.val - w.half.val) (fun u => ratioG k slot n (w.half.val + u)) w.last.val * genG _ n ^ d else 0
/-- The tables modulo P and q give the weights of all held sets. -/
def WeighsP (k : keys.Keys) (p : draw.numbers.Primes) : Prop := ∀ i (h : i < k.sets.val.length),
  draw.numbers.Primes.of p k.sets.val[i] ⦃ r => IsP r (weightP k i) ⦄ ∧ draw.numbers.Primes.residue p k.sets.val[i] ⦃ r => IsQ r (Draw.weightQ k 0 i) ⦄

/-! ## Sums -/
/-- The numbers of the held sets of the family, rising. -/
def heldOf (k : keys.Keys) (G : Region) : List ℕ := (List.range k.sets.val.length).filter fun i => InFamily G.family (setAt k i)
theorem sum_held (k : keys.Keys) (G : Region) {R : Type} [AddCommMonoid R] (g : ℕ → R) :
    ∑ j ∈ Finset.range (heldOf k G).length, g (heldOf k G)[j]! = ∑ i ∈ inFamily k G, g i := by
  rw [← sum_map_range, heldOf, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  congr 1; ext i; simp [inFamily]
theorem held_lt {k : keys.Keys} {G : Region} {j : ℕ} (h : j < (heldOf k G).length) : (heldOf k G)[j]! < k.sets.val.length := by
  rw [getElem!_pos (heldOf k G) j h]
  exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem h)).1
theorem held_le (k : keys.Keys) (G : Region) : (heldOf k G).length ≤ k.sets.val.length := (List.length_filter_le ..).trans (by simp)
/-- v is coordinate c of the sum at place p, modulo 2^b. -/
def RingSum (b : ℕ) (S : Finset ℕ) (y x : ℕ → ℕ → ℕ) (c p : ℕ) (v : U64) : Prop :=
  v.val ≡ ∑ i ∈ S, x i p * y i c [MOD 2 ^ b] ∧ (b ≤ 32 → v.val < 2 ^ b)
/-- v is the sum at place p modulo P, with the weights y in plane 0 and with none in plane 1. -/
def PrimeSum (S : Finset ℕ) (y : ℕ → Fp) (x : ℕ → ℕ → ℕ) (c p : ℕ) (v : U64) : Prop :=
  IsP v (∑ i ∈ S, (if c = 0 then y i else 1) * x i p)
abbrev Marks := List (Usize × Usize × Usize)

/-- The keys, the keys of the streams, and the caps on a region. -/
structure Scene (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) : Prop where
  fit : Keyed k
  length : streams.length = k.sets.val.length
  start : G.start.val < 2 ^ 50
  len : G.len.val < 2 ^ 39
/-- What is fixed while a region is drawn: the slots of its copies, the marks of their wires, of those modulo P and of that modulo q. -/
structure Layout where
  (slots : List ℕ) (rings : ℕ → Marks) (primes residues : Marks) (own : Bool)
/-- Which units have which wires. The wire modulo q ends with the region. -/
structure Layout.Ok (L : Layout) (k : keys.Keys) (G : Region) : Prop where
  slots : ∀ s ∈ L.slots, s < k.terms.slots.val
  few : L.slots.length < 2 ^ 32
  number : (∃ s, G.unit = .Number s) → L.primes = []
  prime : G.unit = .Prime → L.slots = []
  small : G.unit ≠ .Small → L.residues = []
  whole : ∀ x ∈ L.residues, x.2.1.val + x.2.2.val = G.len.val
  own : L.own = true → G.unit = .Prime ∨ G.unit = .Down
/-- The wires hold the sums below the place upto, where those in the Galois ring count modulo 2^b. -/
structure Filling (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (L : Layout) (b upto : ℕ)
    (w : draw.numbers.Wires) : Prop where
  lengths : w.rings.val.length = L.slots.length ∧ w.next.val.length = L.slots.length + 1
  rings : ∀ s < L.slots.length, Spread (degreeOf k.terms) false G.len.val (RingSum b (inFamily k G) (wordG k L.slots[s]!)
    fun i => pieceZ aes k.terms.long G (keyAt streams i)) (L.rings s) upto (w.next.val[s + 1]!).val (w.rings.val[s]!).val
  primes : Spread 1 L.own G.len.val (PrimeSum (inFamily k G) (weightP k) fun i => pieceP aes k.terms.long G (keyAt streams i))
    L.primes upto (w.next.val[0]!).val w.primes.val
  residues : ∃ next, Spread 1 false G.len.val (StringSum (inFamily k G) (Draw.weightQ k 0)
    (fun i => pieceP aes k.terms.long G (keyAt streams i)) 0) L.residues upto next w.residues.val
deriving instance Inhabited for small.Small, draw.numbers.Weights
/-- The sets and the weights of a task. -/
structure Tabled (k : keys.Keys) (G : Region) (L : Layout) (s : draw.numbers.Seeds) (w : List draw.numbers.Weights) : Prop where
  held : nats s.held.val = heldOf k G
  primes : WeighsP k s.primes
  weights : w.length = L.slots.length ∧ ∀ i < w.length, WeighsG k L.slots[i]! w[i]!

/-- With no parts it reads nothing. -/
theorem spread_nil {T : Type} [Inhabited T] {planes own len G a'} (inst : core.marker.Copy T) (parts : Slice (draw.Part T)) (next : Usize)
    (run : Slice T) (p : Usize × Usize) (a count : Usize) (h : Spread planes own len G [] a' next.val parts.val) (upto : ℕ) :
    draw.spread inst parts next run p a count ⦃ next' parts' => Spread planes own len G [] upto next'.val parts'.val ⦄ := by
  have e : parts.val = [] := by simpa [marks] using h.marks
  have n : next.val = 0 := by simpa [e] using h.next.1
  obtain ⟨pl, room⟩ := p
  unfold draw.spread draw.spread_loop0
  refine loop.spec_decr_nat (fun _ => 0) (fun x => x = (parts, next, next)) _ _ _ ?_ rfl
  rintro _ rfl
  simp only [draw.spread_loop0.body]
  rw [if_neg (by simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, e]; simp)]
  exact (spec_ok _).2 ⟨h.marks, h.order, by simp [e], by simp [e], by simp [e, n], by simp [e]⟩

end Refine.SeedEngine.Batch.Proof.Num
