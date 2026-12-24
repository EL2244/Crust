import Refine.SeedEngine.Statement.Plan
import Refine.SeedEngine.Statement.Long
/-! # Local operations, terms and parts

Section 2 of specs/seed-engine.md and steps 1, 2 and 4 of Algorithm 2: the wires that a party forms by itself, and its part of a place. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

namespace Vec
def sub (a b : Vec) : Vec := a.add b.neg
/-- a + b or a - b. -/
def move (plus : Bool) (a b : Vec) : Vec := if plus then a.add b else a.sub b
/-- The coefficients of z^0 of some points of bits. -/
def low (m : ℕ) (v : Vec) : Vec := .k (v.ks.map fun y => bitK (pr m y))
/-- The same for points modulo 2^n. Other vectors stay. -/
def first (m : ℕ) : Ring → Vec → Vec
  | .Z n, v => numbersOf n.val ((v.ls n.val).map (prZ m n.val))
  | _, v => v
end Vec

/-! ## Local operations -/
/-- The wires that an operation reads, and its public coefficients. -/
def operands : Op → List ℕ
  | .Xor a b => [a.val, b.val]
  | .Not a | .And a _ | .Flip a _ | .Low a => [a.val]
  | .Sum l _ | .Pick l _ => l.val.map (·.val)
  | .Concat l => l.val.map (·.1.val)
  | _ => []
def coefficients : Op → List ℕ
  | .And _ p | .Flip _ p | .Pick _ p => [p.val]
  | _ => []
/-- The operations that a party runs by itself. -/
def Local : Op → Prop
  | .Drawn .. | .Second .. | .Given | .Shown => False
  | _ => True
/-- A sum of bits, on the points or the values x and the public vectors u. -/
def linear (n : Node) (x u : ℕ → Vec) : Vec := match n.op with
  | .Xor a b => (x a.val).add (x b.val)
  | .Not a => (x a.val).add (.k (List.replicate n.count.val 1))
  | .And a p => (x a.val).mul (u p.val)
  | .Flip a p => (x a.val).add (u p.val)
  | .Sum l one => l.val.foldl (fun sum a => sum.add (x a.val)) (.k (List.replicate n.count.val (bitK one)))
  | .Concat l => .k (l.val.flatMap fun a => ((x a.1.val).ks.drop a.2.1.val).take a.2.2.val)
  | .Low a => .k (x a.val).lows
  | .Pick l p => .k ((u p.val).ns.map fun i => (l.val.flatMap fun a => (x a.val).ks).getD i 0)
  | _ => .zero .Bit n.count.val
/-- Party j knows the values of wire w. -/
def Knows (P : Plan) (w j : ℕ) : Prop := (node P w).known.val.testBit j
/-- All that party j reads to form wire w is there. -/
def Formable (P : Plan) (x : Mem) (w j : ℕ) : Prop := match (node P w).op with
  | .OfSet _ => Knows P w j → (x.values w).There
  | op => (∀ a ∈ operands op, (x.points a).There ∧ (Knows P w j → (x.values a).There)) ∧ ∀ p ∈ coefficients op, (x.publics p).There
/-- The memory of party j after it has formed wire w. The values of a set U have the points x phi_U(j). -/
def formed (P : Plan) (x : Mem) (w j : ℕ) : Mem :=
  let n := node P w
  match n.op with
  | .OfSet U => { x with points := Function.update x.points w (.k ((List.range n.count.val).map fun i =>
      (x.values w).ks.getD i 0 * phi (pointE (deg P)) (slotE P.terms n.slot.val) U.val j)) }
  | _ => { x with points := Function.update x.points w (linear n x.points x.publics),
                  values := if Knows P w j then Function.update x.values w (linear n x.values x.publics) else x.values }

/-! ## Weights and terms -/
/-- L_{j,s} over a panel, in E, modulo q, in the Galois ring and in all rings. Modulo P and the large prime it is taken at 0. -/
def weightE (t : keys.Terms) (panel j s : ℕ) : K := weight (pointE (degreeOf t)) (slotE t s) panel j
def weightQ (panel j s : ℕ) : Fq := weight pointQ (-s) panel j
def weightZ (t : keys.Terms) (n panel j s : ℕ) : Lam n := weight (pointZ (degreeOf t) n) (slotZ t n s) panel j
def weightsAt (t : keys.Terms) (panel j s : ℕ) : Weights :=
  ⟨weightE t panel j s, weightQ panel j s, fun n => weightZ t n panel j s, weight pointP 0 panel j, weight pointS (-s) panel j,
    weight Large.pointP 0 panel j⟩
/-- w holds these weights, but for the one modulo the large prime. -/
structure IsWeight (t : keys.Terms) (panel j s : ℕ) (w : terms.Weight) : Prop where
  place : w.panel.val = panel ∧ w.slot.val = s ∧ w.m.val = degreeOf t
  row : ∀ i, w.row.val.testBit i = (i < 2 * degreeOf t - 1 && pr (degreeOf t) (weightE t panel j s * zeta (degreeOf t) ^ i))
  k : elK w.k = weightE t panel j s
  residue : IsQ w.residue (weightQ panel j s)
  ring : ∀ n, 1 ≤ n → n ≤ 64 → elZ (degreeOf t) n w.ring = weightZ t n panel j s
  prime : IsP w.prime (weight pointP 0 panel j)
  short : IsS w.short (weight pointS (-s) panel j)
/-- The lanes of a dot on the vectors of its two sides. -/
def dotOn (d : Dot) : Vec → Vec → Vec
  | .k a, .k b => .k (dotLanes d a b)
  | .ten a, .ten b => .ten (dotLanes d a b)
  | _, _ => .none
/-- The points of the form f of a place, with its dot. At an early place the inner dot gives the right side. -/
def pointsAt (x : ℕ → Vec) (s : Step) (f : Form) : Vec :=
  let y := evaluate x s.ring s.count.val f
  s.dot.elim y fun d => y.add (dotOn d (x d.left.wire.val) (s.inner.elim (x d.right.wire.val) fun e => dotOn e (x e.left.wire.val) (x e.right.wire.val)))
/-- The points of the form of a place, or those that were handed in, less the mask. -/
def masked (x : ℕ → Vec) (s : Step) (handed : Vec) : Vec :=
  let y := s.form.elim handed (pointsAt x s)
  s.mask.elim y fun a => y.sub (x a.val)
/-- The term of party j at a kept, open or loose place: L_j (form - mask), with pr for bits and values modulo 2^n. -/
def term (P : Plan) (x : ℕ → Vec) (s : Step) (handed : Vec) (j : ℕ) : Vec :=
  let y := (masked x s handed).scale (weightsAt P.terms s.senders.val j s.slot.val)
  if s.ring = .Bit then y.low (deg P) else y.first (deg P) s.ring
/-- The term of the further part a of a place, with the weight at the slot of a. -/
def further (P : Plan) (x : ℕ → Vec) (s : Step) (j a : ℕ) : Vec :=
  let y := (x a).scale (weightsAt P.terms s.senders.val j (node P a).slot.val)
  if s.ring = .Bit then y.low (deg P) else y
/-- The star of a place modulo 2^n, which its sender keeps for the check. -/
def keptStar (x : ℕ → Vec) (s : Step) : List ((ℕ × ℕ) × Vec) := match s.ring, s.form.bind (·.star) with
  | .Z _, some a => [((a.1.val, a.2.val), starred s.ring s.count.val (x a.1.val) (x a.2.val))]
  | _, _ => []
/-- All that the term reads is there. -/
def Sendable (x : ℕ → Vec) (s : Step) (handed : Vec) : Prop :=
  (∀ a ∈ s.mask, (x a.val).There) ∧ s.form.elim handed.There fun f => ∀ a ∈ reads f ++ dotWires s, (x a).There

/-! ## Parts -/
/-- Elements of K from 32 bytes each, and elements of F from eleven coefficients each. -/
def wholeK (c : ℕ) (b : Bytes) : Vec := .k ((List.range c).map fun i => kOf ((b.drop (32 * i)).take 32))
def wholeF (c : ℕ) (l : List ℕ) : Vec := .f ((List.range c).map fun i => fOf ((l.drop (11 * i)).take 11))
/-- A part holds c values of a ring as bytes, where fill bits do not count, as residues, or as words whose low n bits count. -/
def IsPart : Ring → ℕ → terms.Part → Vec → Prop
  | .Bit, c, .Bytes b, v => b.val.length = (c + 7) / 8 ∧ v = bitsOf c (number (bytes b.val))
  | .K, c, .Bytes b, v => b.val.length = 32 * c ∧ v = wholeK c (bytes b.val)
  | .Residue, c, .Values l, v => l.val.length = c ∧ Red l.val ∧ v = residuesOf (nats l.val)
  | .F, c, .Values l, v => l.val.length = 11 * c ∧ Red l.val ∧ v = wholeF c (nats l.val)
  | .Z n, c, .Wide l k, v => l.val.length = c ∧ (k = n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∧ v = numbersOf n.val (nats l.val)
  | .L n, c, .Wide l k, v => l.val.length = 256 * c ∧ (k = n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∧ v = .two n.val (wholeL n.val c (nats l.val))
  | .P, c, .Primes l, v => l.val.length = c ∧ RedP l.val ∧ v = .big (l.val.map resP)
  | .Six, c, .Primes l, v => l.val.length = 6 * c ∧ RedP l.val ∧ v = wholeSix c (nats l.val)
  | .Short, c, .Short l, v => l.val.length = c ∧ RedS l.val ∧ v = .ten (l.val.map resS)
  | .P26, c, .Short l, v => l.val.length = 26 * c ∧ RedS l.val ∧ v = .p26 (pList c (nats l.val))
  | .Large, c, .Large l, v => l.val.length = c ∧ Large.RedP l.val ∧ v = .large (l.val.map Large.resP)
  | .Large6, c, .Large l, v => l.val.length = 6 * c ∧ Large.RedP l.val ∧ v = wholeLarge c (nats l.val)
  | _, _, _, _ => False
/-- The next c values of a ring from place i of a stream, and the place after them. -/
def nextVec (t : Tape) (i : ℕ) : Ring → ℕ → Option (Vec × ℕ)
  | .Bit, c => some (bitsOf c (number (read t i ((c + 7) / 8))), i + (c + 7) / 8)
  | .K, c => some (wholeK c (read t i (32 * c)), i + 32 * c)
  | .Residue, c => (manyBelowQ t c i).map fun r => (residuesOf r.1, r.2)
  | .Z n, c => some (numbersOf n.val (split n.val c (number (read t i (ringBytes (.Z n) c)))), i + ringBytes (.Z n) c)
  | .L n, c => some (.two n.val (wholeL n.val c (split n.val (256 * c) (number (read t i (ringBytes (.L n) c))))), i + ringBytes (.L n) c)
  | .P, c => (manyBelowWide t c i).map fun r => (.big (r.1.map fun x => (x : Fp)), r.2)
  | .Six, c => (manyBelowWide t (6 * c) i).map fun r => (wholeSix c r.1, r.2)
  | .Short, c => (manyBelowP t c i).map fun r => (.ten (r.1.map fun x => (x : Fs)), r.2)
  | .P26, c => (manyBelowP t (26 * c) i).map fun r => (.p26 (pList c r.1), r.2)
  | .Large, c => (Large.manyBelowP t c i).map fun r => (.large (r.1.map fun x => (x : Large.Fp)), r.2)
  | .Large6, c => (Large.manyBelowP t (6 * c) i).map fun r => (wholeLarge c r.1, r.2)
  | _, c => (manyBelowQ t (11 * c) i).map fun r => (wholeF c r.1, r.2)
/-- The bytes of a pad if no string is refused. -/
def padBytes : Ring → ℕ → ℕ
  | .Residue, c => 3 * c
  | .F, c => 33 * c
  | .P, c | .Large, c => 8 * c
  | .Six, c | .Large6, c => 48 * c
  | .Short, c => 2 * c
  | .P26, c => 52 * c
  | ring, c => ringBytes ring c

/-! ## Claims -/
/-- form gives the wire if all that it reads is there, and else changes nothing. -/
def Forms : Prop := (∀ op, terms.operands op ⦃ r => r.val.map (·.val) = operands op ⦄) ∧ (Words64 →
  ∀ P s x (w j : Usize) e, Framed P → Stands P s x → w.val < P.nodes.val.length → Local (node P w.val).op → j.val < P.terms.n.val →
    IsSmall e (deg P) → terms.form P s w e j ⦃ b s' =>
      (b = true ↔ Formable P x w.val j.val) ∧ Stands P s' (if Formable P x w.val j.val then formed P x w.val j.val else x) ⦄)

/-- The weights of a sender. -/
def Weighs : Prop := ∀ t (panel : U32) (j s : Usize), Valid t → panel.val < 2 ^ t.n.val → j.val < t.n.val → s.val < t.slots.val →
  terms.Weight.new t panel j s ⦃ IsWeight t panel.val j.val s.val ⦄

/-- The points of a form modulo q and p and over K, F and the check ring modulo p, and the term of a place whose points are not modulo 2^n or the
large prime. -/
def Weighed : Prop := Words64 → ∀ P s x, Framed P → Stands P s x → ∀ p < P.steps.val.length, let t := step P p
  (∀ f ∈ t.form, t.ring ≠ .Bit → PlainRing t.ring ∨ ShortRing t.ring → (∀ a ∈ formWires f ++ dotWires t, (x.points a).There) →
    terms.points_of s t ⦃ r => IsVec (deg P) (deg P) t.ring t.count.val r (pointsAt x.points t f) ⦄) ∧
  ∀ handed y w j, (t.form = none → t.ring ≠ .Bit) → (∀ n, t.ring ≠ .Z n ∧ t.ring ≠ .L n) → (t.ring ≠ .Large ∧ t.ring ≠ .Large6) →
    IsVec (deg P) 1 t.ring t.count.val handed y → Sendable x.points t y →
    IsWeight P.terms t.senders.val j t.slot.val w → terms.term s t handed w ⦃ r => IsPart t.ring t.count.val r (term P x.points t y j) ⦄

/-- The term of a further part, and the sum of two parts. -/
def WeighedParts : Prop := Words64 →
  (∀ P s x, Framed P → Stands P s x → ∀ p < P.steps.val.length, let t := step P p
    ∀ a ∈ t.parts.val, ∀ w j, (x.points a.val).There → IsWeight P.terms t.senders.val j (node P a.val).slot.val w →
      terms.further s t a w ⦃ r => IsPart t.ring t.count.val r (further P x.points t j a.val) ⦄) ∧
  ∀ ring c a b x y, LaneRing ring → IsPart ring c a x → IsPart ring c b y → terms.Part.join a b ⦃ r => IsPart ring c r (x.add y) ⦄

/-- ring_form gives the points of a form less its mask modulo 2^n and keeps its star, and weigh_l weighs elements of the check ring. -/
def WeighedWide : Prop := Words64 →
  (∀ P s x e (n : Usize), Framed P → Stands P s x → IsSmall e (deg P) → ∀ p < P.steps.val.length, let t := step P p
    t.ring = .Z n → Sendable x.points t .none → s.stars.val.length < 2 ^ 60 → terms.ring_form e s t n ⦃ r s' =>
      r.val.length = deg P * t.count.val ∧ Under n.val r.val ∧
      pointsZ (deg P) n.val (deg P) t.count.val r.val = (masked x.points t .none).ls n.val ∧
      Stands P s' { x with stars := x.stars ++ keptStar x.points t } ⦄) ∧
  ∀ (n : Usize) (a b : Slice lam.Lam) w, 1 ≤ n.val → n.val ≤ 41 → a.val.length < cap → b.val = [] ∨ b.val.length = a.val.length →
    terms.weigh_l a b w n ⦃ r => IsPart (.L n) a.val.length r (.two n.val (a.val.mapIdx fun i y =>
      elL n.val w * (elL n.val y - (b.val.map (elL n.val)).getD i 0))) ⦄

/-- The term of a place modulo the large prime or in its check ring. -/
def WeighedLarge : Prop := Words64 → ∀ P s x, Framed P → Stands P s x → ∀ p < P.steps.val.length, let t := step P p
  ∀ handed y w j, t.ring = .Large ∨ t.ring = .Large6 → IsVec (deg P) 1 t.ring t.count.val handed y → Sendable x.points t y →
    Large.IsP w (weight Large.pointP 0 t.senders.val j) →
    terms.large.term s t handed w ⦃ r => IsPart t.ring t.count.val r (term P x.points t y j) ⦄

/-- The list of an input is its values less the mask. shift adds a reply to the points of a mask, as constant points. For values
modulo 2^n it is given the bits in which the points are held. -/
def Lists : Prop := Words64 → ∀ m ring (c : Usize) a b x y, RingOk ring → c.val < cap → IsVec m 1 ring c.val b y → y.There →
  (PlainRing ring → IsVec m 1 ring c.val a x → x.There → terms.list a b c ⦃ r => IsPart ring c.val r (x.sub y) ⦄) ∧
  (Degree m → IsVec m m ring c.val a x → ∀ ring', (∀ n, ring = .Z n → ∀ h l, x = .two h l → ∃ k, ring' = .Z k ∧ k.val = h) →
    ((∀ n, ring ≠ .Z n) → ring' = ring) → terms.shift a b ring' ⦃ r => IsVec m m ring c.val r (x.add y) ⦄)

/-- The sums of blinds times tested wires. Further blinds are not read. -/
def Blinds : Prop :=
  (∀ a b : Slice k.K, b.val.length ≤ a.val.length → terms.blinded_k a b ⦃ r => elK r = dot (elsK a.val) (elsK b.val) ⦄) ∧
  ∀ a b : Slice fq.F, b.val.length ≤ a.val.length → RedF a.val → RedF b.val →
    terms.blinded_f a b ⦃ r => IsF r (dot (elsF a.val) (elsF b.val)) ⦄

/-- The pad of a part is the next vector of a stream, added or subtracted. -/
def PadsParts : Prop := Words64 → ∀ ring c part v, c < cap → IsPart ring c part v →
  terms.Part.pad_bytes part ⦃ r => r.val = padBytes ring c ⦄ ∧
  ∀ p n t next (i : Usize) plus pad j, Holds p n t next → i.val < n → j ≤ 2 ^ 56 → nextVec (t i.val) (next i.val) ring c = some (pad, j) →
    pads.Pads.add p i part plus ⦃ p' r => IsPart ring c r (v.move plus pad) ∧ Holds p' n t (Function.update next i.val j) ⦄

end Refine.SeedEngine.Batch
