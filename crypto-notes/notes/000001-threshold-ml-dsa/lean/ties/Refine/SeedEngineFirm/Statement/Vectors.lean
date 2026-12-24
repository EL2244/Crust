import Refine.SeedEngineFirm.Statement.Layout
import Refine.SeedEngineFirm.Statement.Sweep
import Refine.SeedEngine.Statement.Covers
/-! # Bundles, covers and whole points of bits

The paragraphs on messages, batches and runs in section 3 of specs/exact-robust.md, as far as bundle/firm.rs computes them. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open seed_engine.firm.pads (Label)
open seed_engine.firm.crew (Crew)

/-! ## Weights -/
/-- The product of the differences from the point a to the slots of the run σ but one, and to the holders in U. -/
def zerosAt (t : keys.Terms) (σ : ℕ × ℕ) (but : Option ℕ) (U : ℕ) (a : Weights) : Weights :=
  prodOn ((Ico σ.1 (σ.1 + σ.2)).filter (some · ≠ but)) (a - slotAt t ·) * prodOn (members U) (a - holderAt (degreeOf t) ·)
/-- I_s at the point of holder j. -/
def indicatorAt (t : keys.Terms) (σ : ℕ × ℕ) (j s : ℕ) : Weights :=
  zerosAt t σ (some s) 0 (holderAt (degreeOf t) j) * (zerosAt t σ (some s) 0 (slotAt t s))⁻¹
/-- A word holds the weight in E for bits, modulo p for the class Short and modulo q for all other classes, and eight words hold the weight in the Galois ring. -/
def IsFactor (m : ℕ) : firm.pads.Class → U32 → Weights → Prop
  | .Bits, a, w => a.val < 2 ^ m ∧ inE m a.val = w.k
  | .Short, a, w => IsS a w.s
  | _, a, w => IsQ a w.q
def IsWideFactor (m : ℕ) (a : Array U64 8#usize) (w : Weights) : Prop :=
  (∀ c, m ≤ c → (nats a.val)[c]! = 0) ∧ ∀ n, 1 ≤ n → n ≤ 64 → elZ m n a = w.l n
/-- The class of the pads and words of a ring. -/
def classAt (ring : Ring) : firm.pads.Class := [.Bits, .Long, .Short, .Wide].getD (classOf ring) .Large

/-! ## Points -/
/-- d holds count points of a ring. Modulo 2^n only the low n bits of a word count. -/
def IsPoints (m : ℕ) (ring : Ring) (count : ℕ) (d : store.Data) (v : Vec) : Prop := match ring with
  | .Z n => ∃ x, d = .Wide x ∧ x.val.length = m * count ∧ v = .two n.val (pointsZ m n.val m count x.val)
  | ring => IsVec m m ring count d v ∧ v.There
/-- A vector in the bits of its ring. -/
def narrowed : Ring → Vec → Vec
  | .Z n, v | .L n, v => .two n.val (v.ls n.val)
  | _, v => v
/-- Some vectors of a ring, one after another. -/
def joined : Ring → List Vec → Vec
  | .Bit, l => .k (l.flatMap Vec.ks)
  | .Short, l => .ten (l.flatMap Vec.ss)
  | .Z n, l => .two n.val (l.flatMap (Vec.ls n.val))
  | _, l => .q (l.flatMap Vec.qs)
/-- For bits and values modulo 2^n, lane b count + i becomes coefficient b of point i. -/
def laid (m : ℕ) (ring : Ring) (count : ℕ) (v : Vec) : Vec :=
  let fold {R : Type} [CommRing R] (z : R) (l : List R) := (List.range count).map fun i => ∑ b ∈ range m, z ^ b * l.getD (b * count + i) 0
  match ring with
  | .Bit => .k (fold (zeta m) v.ks)
  | .Z n => .two n.val (fold (zetaL m n.val) (v.ls n.val))
  | _ => v
/-- The count lanes from lane a on that the public points v of a vector with this many points carry. -/
def unlaid (m : ℕ) (ring : Ring) (points a count : ℕ) (v : Vec) : Vec :=
  let lanes := List.range' a count
  match ring with
  | .Bit => .k (lanes.map fun i => bitK ((coords m (v.ks.getD (i % points) 0)).testBit (i / points)))
  | .Z n => numbersOf n.val (lanes.map fun i => (coordsZ m n.val ((v.ls n.val).getD (i % points) 0))[i / points]!)
  | .Short => .ten (lanes.map (v.ss.getD · 0))
  | _ => .q (lanes.map (v.qs.getD · 0))
/-- The bytes of such points. Those of bits and modulo 2^n go plane by plane, with no fill between planes. -/
def putPoints (m : ℕ) : Ring → Vec → Bytes
  | .Bit, v => pack 1 ((List.range m).flatMap fun c => v.ks.map fun y => ((coords m y).testBit c).toNat)
  | .Z n, v => ringPlanes m n.val (v.ls n.val)
  | ring, v => encode m ring v

/-! ## Terms, covers and replies -/
variable (P : Plan)
/-- The vector travels as points: a bundle, a bare place, or a place on bits of a run. -/
def InPoints (l : Load) : Prop := l.Packed ∨ (∃ p, l.carry = .bare p) ∨ l.Plain ∧ P.run ∧ l.ring = .Bit
/-- Its places, with their slots and first lanes. -/
def Load.places (l : Load) : List (ℕ × ℕ × ℕ) := match l.carry with
  | .packed s => s
  | .plain p | .bare p | .list p => [(p, (step P p).slot.val, 0)]
/-- The term of sender j in a bundle, or at a place on bits of a run, before its cover or word. -/
def termOf (x : ℕ → Vec) (l : Load) (j : ℕ) : Vec := match l.carry with
  | .packed s => combine l.ring l.count (Ico l.slots.1 (l.slots.1 + l.slots.2)) (indicatorAt P.terms l.slots j) fun a =>
      laid (deg P) l.ring l.count (joined l.ring ((s.filter (·.2.1 = a)).map fun e => masked x (step P e.1) .none))
  | .plain p => let s := step P p
    let weighed (v : Vec) (slot : ℕ) := (laid (deg P) l.ring l.count v).scale (weightsAt P.terms s.senders.val j slot)
    s.parts.val.foldl (fun v a => v.add (weighed (x a.val) (node P a.val).slot.val)) (weighed (masked x s .none) s.slot.val)
  | _ => .none
/-- Value i modulo 2^n from units of 16 bits, where two units lie gap apart. -/
def wideAt (n gap : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := if 16 < n then x i + 2 ^ 16 * x (i + gap) else x i
/-- The points that the stream x gives to a bundle, modulo 2^n from unit a on. -/
def coverRow (l : Load) (a : ℕ) (x : ℕ → ℕ) : Vec :=
  let m := deg P; let lanes {R : Type} (f : ℕ → R) := (List.range l.count).map f
  match l.ring with
  | .Bit => .k (lanes fun i => ∑ c ∈ range m, bitK ((x ((c * l.count + i) / 8)).testBit ((c * l.count + i) % 8)) * zeta m ^ c)
  | .Z n => .two n.val (lanes fun i => along (zetaL m n.val) m fun c => wideAt n.val (m * l.count) x (a + c * l.count + i))
  | .Short => .ten (lanes fun i => x i)
  | _ => .q (lanes fun i => x i)
/-- The cover of holder j with the keys c, in round r after the digest g. -/
def coverOf (c : Crew) (setup : Bytes) (r : ℕ) (g : Bytes) (l : Load) (a j : ℕ) : Vec :=
  let set (i : ℕ) := (nats c.sets.val)[i]!
  combine l.ring l.count (range c.sets.val.length)
    (fun i => zerosAt P.terms l.slots none (c.preparers.val.ldiff (set i)) (holderAt (deg P) j)) fun i =>
      coverRow P l a (padValue (keyList c.covers)[i]! (padInput setup r g (classAt l.ring) (set i)) (classAt l.ring))
/-- The replies to the places of such a vector, slot by slot, from the points of its senders by rank. At a place on bits of a run they
are summed, and else they take the weights of the slot. -/
def openedOf (l : Load) (sent : List Vec) : List (ℕ × Bytes) := (List.range P.terms.slots.val).flatMap fun s =>
  let sum := combine l.ring l.count (range (listed l.senders).length)
    (fun i => if l.Plain then 1 else weightsAt P.terms l.senders (listed l.senders)[i]! s) (sent[·]!)
  ((l.places P).filter (·.2.1 = s)).map fun a => (a.1, encode (deg P) l.ring (unlaid (deg P) l.ring l.count a.2.2 (step P a.1).count.val sum))

/-! ## Rules -/
/-- The rules on places that these calls need. -/
structure Carried : Prop where
  framed : Framed P
  laid : Laid P
  wide : ∀ s ∈ P.steps.val, ∀ n, s.ring = .Z n → s.mask = none
  bare : ∀ p < P.steps.val.length, IsBare P p → (step P p).ring = .Residue ∧ (step P p).form.isSome
/-- One key for each holder and for each set, with sets among the holders. -/
structure Manned (t : keys.Terms) (c : Crew) : Prop where
  pairs : c.pairs.val.length = t.n.val
  covers : c.covers.val.length = c.sets.val.length ∧ c.sets.val.length < cap
  sets : c.preparers.val < 2 ^ t.n.val ∧ ∀ B ∈ nats c.sets.val, B < 2 ^ t.n.val
/-- All that the form of a place reads is there, and the star that was kept last on its wires is that of the points. -/
def Readable (x : Mem) (s : Step) : Prop := Sendable x.points s .none ∧ (∀ a ∈ s.parts.val, (x.points a.val).There) ∧
  ∀ a ∈ s.form.bind (·.star), ∀ e ∈ (x.stars.filter (·.1 = (a.1.val, a.2.val))).getLast?,
    e.2 = starred s.ring s.count.val (x.points a.1.val) (x.points a.2.val)

/-! ## Claims -/
/-- **Weights,** for a holder, a run of slots and a set of holders of valid terms. -/
def Factors : Prop := ∀ t (j a b : Usize) (U : U32), Valid t → j.val < t.n.val → a.val + b.val ≤ t.slots.val → U.val < 2 ^ t.n.val →
  let m := degreeOf t; let σ := (a.val, b.val)
  (∀ c but, bundle.firm.zeros t c j (a, b) but U ⦃ r => IsFactor m c r (zerosAt t σ (some but.val) U.val (holderAt m j.val)) ⦄) ∧
  (∀ (x : U8) but, x.val = j.val + 1 →
    bundle.firm.wide_zeros t x (a, b) but U ⦃ r => IsWideFactor m r (zerosAt t σ (some but.val) U.val (holderAt m j.val)) ⦄) ∧
  ∀ s : Usize, s.val < t.slots.val → (∀ c, bundle.firm.indicator t c j (a, b) s ⦃ r => IsFactor m c r (indicatorAt t σ j.val s.val) ⦄) ∧
    bundle.firm.wide_indicator t j (a, b) s ⦃ r => IsWideFactor m r (indicatorAt t σ j.val s.val) ⦄ ∧
    ∀ c, classNo c < 3 → bundle.firm.weight t c U j s ⦃ r => IsFactor m c r (weightsAt t U.val j.val s.val) ⦄

/-- add_scaled adds a multiple of points of bits or of residues. -/
def Scales : Prop := Words64 → ∀ t ring count sum x a u v w, Valid t → LaneRing ring → count < cap → let m := degreeOf t
  IsPoints m ring count sum u → IsPoints m ring count x v → IsFactor m (classAt ring) a w →
  bundle.firm.add_scaled t (classAt ring) sum x a ⦃ r => IsPoints m ring count r (u.add (v.scale w)) ⦄

/-- part gives the form of a place on bits, on residues or modulo 2^n less its mask. -/
def Parts : Prop := Words64 → ∀ P s x, Carried P → Stands P s x → ∀ p < P.steps.val.length, let t := step P p
  t.form.isSome → LaneRing t.ring ∨ (∃ n, t.ring = .Z n) → Readable x t →
  bundle.firm.part P s t ⦃ r => IsPoints (deg P) t.ring t.count.val r (narrowed t.ring (masked x.points t .none)) ⦄

/-- **The calls on the vectors of a round.** take returns on all bytes. -/
def Vectors : Prop := Words64 → ∀ P, Carried P → ∀ r, 1 ≤ r → r ≤ rounds P → let m := deg P
  (∀ a l, l ∈ loads P r → IsLoad a l → InPoints P l →
    (∀ s x (j : Usize), Stands P s x → j.val < P.terms.n.val → l.Packed ∨ l.Plain → (∀ e ∈ l.places P, Readable x (step P e.1)) →
      bundle.firm.term P s a j ⦃ d => IsPoints m l.ring l.count d (termOf P x.points l j.val) ⦄) ∧
    (∀ c (j : Usize) (L : Label) d v, Manned P.terms c → j.val < P.terms.n.val → l.Packed → LaneRing l.ring → L.«class» = classAt l.ring →
      IsPoints m l.ring l.count d v → bundle.firm.cover P.terms c j L a d ⦃ d' =>
        IsPoints m l.ring l.count d' (v.add (coverOf P c (bytes L.setup.val) L.round.val (bytes L.view.val) l 0 j.val)) ⦄) ∧
    (∀ d v (out : alloc.vec.Vec U8), IsPoints m l.ring l.count d v → out.val.length < 2 ^ 59 →
      bundle.firm.put P.terms a d out ⦃ o => bytes o.val = bytes out.val ++ putPoints m l.ring v ∧ (putPoints m l.ring v).length = l.bytes ⦄) ∧
    (∀ b : Slice U8, bundle.firm.take P.terms a b ⦃ o =>
      Matches (IsPoints m l.ring l.count) o (orElse .Malformed (takeBundle m l (bytes b.val))) ⦄) ∧
    ∀ (sent : Slice store.Data) y, y.length = (listed l.senders).length → List.Forall₂ (IsPoints m l.ring l.count) sent.val y →
      bundle.firm.open P a sent ⦃ o => o.val.map (fun e => (e.1.val, bytes e.2.val)) = openedOf P l y ⦄) ∧
  ∀ c (j : Usize) (L : Label) (a : Slice program.firm.Load), let all := loads P r; let Wide (l : Load) := l.Packed ∧ ∃ n, l.ring = .Z n
    Manned P.terms c → j.val < P.terms.n.val → L.«class» = .Wide → List.Forall₂ IsLoad a.val all →
    (∀ l ∈ all, ∀ l' ∈ all, Wide l → Wide l' → l.slots = l'.slots) → (∀ l ∈ all, ∀ n, l.ring = .Z n → n.val ≤ 32) →
    bundle.firm.wide_covers P c j L a ⦃ o => o.val.length = all.length ∧ ∀ i (h : i < o.val.length), if Wide all[i]! then
      IsPoints m all[i]!.ring all[i]!.count o.val[i]
        (coverOf P c (bytes L.setup.val) L.round.val (bytes L.view.val) all[i]! (coverAt m all i) j.val) else o.val[i] = .None ⦄

end Refine.SeedEngineFirm
