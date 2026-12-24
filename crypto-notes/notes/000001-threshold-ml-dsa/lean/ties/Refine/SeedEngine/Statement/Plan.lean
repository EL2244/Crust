import Refine.SeedEngine.Statement.Images
import Refine.SeedEngine.Statement.Prime
import Refine.SeedEngine.Statement.Views
import Refine.SeedEngine.Statement.Large
import Rust.SeedEnginePlan.Funs
/-! # Plans, vectors and their byte forms

Section 2 of specs/seed-engine.md, with section 1 of specs/serac.md and, for the large prime, section 1 of
specs/frazil.md. The specification reads the fields of a plan as numbers. It covers batches on bits, residues modulo q, P, p and
the large prime, values modulo 2^n and their six check rings, with dots, picks and parts, and runs with checks in K, F and the ring over p (Plain). -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The ring of a vector. -/
abbrev Ring := program.Ring
deriving instance Inhabited for keys.Long, keys.Terms, program.Use, program.Ring, Family, program.Unit, Region, Op, Node, Form, Cut, Kind, Step, Shown,
  Line, Factors, Numbers, Sums, Dealer, Folds

/-! ## Fields of a plan -/
def node (P : Plan) (w : ℕ) : Node := P.nodes.val[w]!
def step (P : Plan) (p : ℕ) : Step := P.steps.val[p]!
def shown (P : Plan) (p : ℕ) : Shown := P.publics.val[p]!
def line (P : Plan) (i : ℕ) : Line := P.lines.val[i]!
def region (P : Plan) (r : ℕ) : Region := P.regions.val[r]!
/-- The degree of E, and the number of rounds. -/
def deg (P : Plan) : ℕ := degreeOf P.terms
def rounds (P : Plan) : ℕ := P.rounds.val.length
/-- The places of round r, from 1. -/
def places (P : Plan) (r : ℕ) : List ℕ := nats (P.rounds.val[r - 1]!).val
/-- The members of a set, rising. -/
def listed (U : ℕ) : List ℕ := (List.range 32).filter U.testBit
def preparers (P : Plan) : ℕ := P.parties.preparers.val
def allTargets (P : Plan) : List ℕ := listed (preparers P ||| P.parties.outsiders.val)
/-- The guards, or the empty set. -/
def guards (P : Plan) : ℕ := P.seals.elim 0 (·.guards.val)
def Sends (s : Step) (j : ℕ) : Prop := s.senders.val.testBit j
/-- The wires of a form. -/
def formWires (f : Form) : List ℕ := (f.products.val.flatMap fun p => [p.1.val, p.2.val]) ++ f.linear.toList.map (·.val)
/-- The two wires of its star, and all wires that it reads. -/
def starWires (f : Form) : List ℕ := f.star.toList.flatMap fun s => [s.1.val, s.2.val]
def reads (f : Form) : List ℕ := formWires f ++ starWires f
/-- The wires that the dot of a place reads. At an early place those of the inner dot stand for the right one. -/
def dotWires (s : Step) : List ℕ :=
  s.dot.toList.flatMap fun d => d.left.wire.val :: s.inner.elim [d.right.wire.val] fun e => [e.left.wire.val, e.right.wire.val]
/-- The ring of values modulo 2^n. -/
def zRing (n : ℕ) : Ring := .Z ⟨.ofNat _ n⟩
/-- The bits of the check ring over 2^n, or 0 if the plan has none. A firm plan names them. -/
def checkBits (P : Plan) : ℕ := (P.folds.val.map fun f => match f.ring with | .L n => n.val | _ => 0).foldr max (P.firm.elim 0 (·.wide.val))
/-- Points of values modulo 2^n are held in the bits of the check ring if the check folds and these are more than n, and else in n bits. -/
def held (P : Plan) (n : ℕ) : ℕ := if P.parties.folds then max n (checkBits P) else n
/-- Wire w comes from a small source. -/
def FromSmall (P : Plan) (w : ℕ) : Prop := ∃ r a, (node P w).op = .Drawn r a ∧ (region P r.val).unit = .Small
/-- The bits in which the points of wire w are held. The code holds those of a small source in at most 32. -/
def heldBits (P : Plan) (w : ℕ) : ℕ := match (node P w).ring with
  | .Z n => if FromSmall P w then min 32 (held P n.val) else held P n.val
  | .L n => n.val
  | _ => 0

/-! ## Sizes in bytes -/
def ringBytes : Ring → ℕ → ℕ
  | .Bit, c => (c + 7) / 8
  | .Residue, c => (c * 23 + 7) / 8
  | .Z n, c => (c * n.val + 7) / 8
  | .L n, c => 32 * n.val * c
  | .P, c => (c * 49 + 7) / 8
  | .Six, c => 37 * c
  | .Short, c => (c * 10 + 7) / 8
  | .P26, c => (c * 260 + 7) / 8
  | .Large, c => (c * 49 + 7) / 8
  | .Large6, c => (6 * c * 49 + 7) / 8
  | _, c => 32 * c
/-- The bytes of the values of a place, or of one sender's list and cells. -/
def size (s : Step) : ℕ := match s.kind with
  | .Cut c => (s.count.val / c.group.val + 7) / 8 + (s.count.val * c.bits.val + 7) / 8
  | _ => ringBytes s.ring s.count.val
def sent (s : Step) : ℕ := if s.packed.isSome then 0 else size s
/-- The bytes of a place in the reply to target v, if no part hides it from v. -/
def replied (s : Step) (v : ℕ) : ℕ := match s.kind with
  | .Input p | .Note p => if p.val = v then 0 else sent s
  | .Loose t => if t.val = v then sent s else 0
  | .Cut c => ((members s.senders.val).erase v).card * ((s.count.val / c.group.val + 7) / 8) + (s.count.val * c.kept.val + 7) / 8
  | _ => size s
/-- The packed places of a ring and a slot among some places. -/
def packedIn (P : Plan) (ring : Ring) (slot : ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun p => (step P p).ring = ring ∧ (step P p).packed.map (·.val) = some slot
def lanesIn (P : Plan) (ring : Ring) (slot : ℕ) (l : List ℕ) : ℕ := ((packedIn P ring slot l).map fun p => (step P p).count.val).sum
/-- The points of a bundle of round r, or modulo 2^n the most lanes of a slot. -/
def bundle (P : Plan) (r : ℕ) (ring : Ring) : ℕ :=
  let most := (Finset.range P.terms.slots.val).sup fun s => lanesIn P ring s (places P r)
  if ring = .Bit then 8 * ((most + 8 * deg P - 1) / (8 * deg P)) else most
/-- The bundles modulo 2^n of round r by falling n, each with n and its points. A point carries m lanes. -/
def ringBundles (P : Plan) (r : ℕ) : List (ℕ × ℕ) := ((List.range 42).reverse.filter fun n => 0 < bundle P r (zRing n)).map fun n =>
  (n, (bundle P r (zRing n) + deg P - 1) / deg P)
/-- The bytes of some of these bundles, of the bundles of bits and residues, and of all. -/
def ringBundled (P : Plan) (l : List (ℕ × ℕ)) : ℕ := (l.map fun b => (deg P * b.2 * b.1 + 7) / 8).sum
def bundledFirst (P : Plan) (r : ℕ) : ℕ :=
  deg P * bundle P r .Bit / 8 + ringBytes .Residue (bundle P r .Residue) + ringBytes .Short (bundle P r .Short)
def bundled (P : Plan) (r : ℕ) : ℕ := bundledFirst P r + ringBundled P (ringBundles P r)
/-- The bytes that party j sends before the places l end, and those of all places in the reply to v if no part hides one from v. -/
def sentBy (P : Plan) (r j : ℕ) (l : List ℕ) : ℕ :=
  (if (preparers P).testBit j then bundled P r else 0) + (l.map fun p => if Sends (step P p) j then sent (step P p) else 0).sum
def repliedTo (P : Plan) (r v : ℕ) : ℕ := ((places P r).map fun p => replied (step P p) v).sum

/-! ## Vectors -/
/-- A vector: nothing, elements of K (bits and points of bits among them), elements of F, residues modulo q, elements of the check ring
with n bits (values and points modulo 2^n among them), residues modulo P, p or the large prime and their check rings, or a list of lane
numbers. -/
inductive Vec
  | none
  | k (l : List K)
  | f (l : List F)
  | q (l : List Fq)
  | sized (x : (n : ℕ) × List (Lam n))
  | big (l : List Fp)
  | six (l : List Six)
  | ten (l : List Fs)
  | p26 (l : List P26)
  | lanes (l : List ℕ)
  | large (l : List Large.Fp)
  | large6 (l : List Large.Six)
instance : Inhabited Vec := ⟨.none⟩
/-- A weight in each ring of points. -/
structure Weights where
  k : K
  q : Fq
  l : (n : ℕ) → Lam n
  p : Fp
  s : Fs
  g : Large.Fp
instance : One Weights := ⟨⟨1, 1, 1, 1, 1, 1⟩⟩
namespace Vec
/-- Elements of the check ring with n bits. -/
@[match_pattern] abbrev two (n : ℕ) (l : List (Lam n)) : Vec := .sized ⟨n, l⟩
def ks : Vec → List K | .k l => l | _ => []
def fs : Vec → List F | .f l => l | _ => []
def qs : Vec → List Fq | .q l => l | _ => []
def ps : Vec → List Fp | .big l => l | _ => []
def sixes : Vec → List Six | .six l => l | _ => []
def ss : Vec → List Fs | .ten l => l | _ => []
def ts : Vec → List P26 | .p26 l => l | _ => []
def ns : Vec → List ℕ | .lanes l => l | .q l => l.map ZMod.val | _ => []
def larges : Vec → List Large.Fp | .large l => l | _ => []
def large6s : Vec → List Large.Six | .large6 l => l | _ => []
/-- Elements of a check ring over 2^h, read in n bits and modulo 2. -/
def ls (n : ℕ) : Vec → List (Lam n) | .two _ l => l.map (readAt (genL n)) | _ => []
def lows : Vec → List K | .two _ l => l.map (readAt gen) | _ => []
def There (v : Vec) : Prop := v ≠ .none
/-- Lane by lane, in the bits of the first vector. -/
def add : Vec → Vec → Vec
  | .k a, .k b => .k (List.zipWith (· + ·) a b)
  | .f a, .f b => .f (List.zipWith (· + ·) a b)
  | .q a, .q b => .q (List.zipWith (· + ·) a b)
  | .sized a, .sized b => .two a.1 (List.zipWith (· + ·) a.2 (b.2.map (readAt (genL a.1))))
  | .big a, .big b => .big (List.zipWith (· + ·) a b)
  | .six a, .six b => .six (List.zipWith (· + ·) a b)
  | .ten a, .ten b => .ten (List.zipWith (· + ·) a b)
  | .p26 a, .p26 b => .p26 (List.zipWith (· + ·) a b)
  | .large a, .large b => .large (List.zipWith (· + ·) a b)
  | .large6 a, .large6 b => .large6 (List.zipWith (· + ·) a b)
  | _, _ => .none
def mul : Vec → Vec → Vec
  | .k a, .k b => .k (List.zipWith (· * ·) a b)
  | .f a, .f b => .f (List.zipWith (· * ·) a b)
  | .q a, .q b => .q (List.zipWith (· * ·) a b)
  | .sized a, .sized b => .two a.1 (List.zipWith (· * ·) a.2 (b.2.map (readAt (genL a.1))))
  | .big a, .big b => .big (List.zipWith (· * ·) a b)
  | .six a, .six b => .six (List.zipWith (· * ·) a b)
  | .ten a, .ten b => .ten (List.zipWith (· * ·) a b)
  | .p26 a, .p26 b => .p26 (List.zipWith (· * ·) a b)
  | .large a, .large b => .large (List.zipWith (· * ·) a b)
  | .large6 a, .large6 b => .large6 (List.zipWith (· * ·) a b)
  | _, _ => .none
def neg : Vec → Vec
  | .k a => .k (a.map (- ·))
  | .f a => .f (a.map (- ·))
  | .q a => .q (a.map (- ·))
  | .two n a => .two n (a.map (- ·))
  | .big a => .big (a.map (- ·))
  | .six a => .six (a.map (- ·))
  | .ten a => .ten (a.map (- ·))
  | .p26 a => .p26 (a.map (- ·))
  | .large a => .large (a.map (- ·))
  | .large6 a => .large6 (a.map (- ·))
  | _ => .none
def zero : Ring → ℕ → Vec
  | .Residue, c => .q (List.replicate c 0)
  | .F, c => .f (List.replicate c 0)
  | .Z n, c | .L n, c => .two n.val (List.replicate c 0)
  | .P, c => .big (List.replicate c 0)
  | .Six, c => .six (List.replicate c 0)
  | .Short, c => .ten (List.replicate c 0)
  | .P26, c => .p26 (List.replicate c 0)
  | .Large, c => .large (List.replicate c 0)
  | .Large6, c => .large6 (List.replicate c 0)
  | _, c => .k (List.replicate c 0)
/-- Times a weight. -/
def scale (w : Weights) : Vec → Vec
  | .k l => .k (l.map (w.k * ·))
  | .f l => .f (l.map (inF w.q * ·))
  | .q l => .q (l.map (w.q * ·))
  | .two n l => .two n (l.map (w.l n * ·))
  | .big l => .big (l.map (w.p * ·))
  | .six l => .six (l.map (inSix w.p * ·))
  | .ten l => .ten (l.map (w.s * ·))
  | .p26 l => .p26 (l.map (inP w.s * ·))
  | .large l => .large (l.map (w.g * ·))
  | .large6 l => .large6 (l.map (Large.inSix w.g * ·))
  | _ => .none
end Vec
def bitK (b : Bool) : K := b.toNat
/-- The count bits of a number. -/
def bitsOf (count n : ℕ) : Vec := .k ((List.range count).map fun i => bitK (n.testBit i))
def residuesOf (l : List ℕ) : Vec := .q (l.map fun x => (x : Fq))
/-- Values modulo 2^n, and c elements of the check ring over P or the large prime from six coefficients each. -/
def numbersOf (n : ℕ) (l : List ℕ) : Vec := .two n (l.map fun x => (x : Lam n))
def wholeSix (c : ℕ) (l : List ℕ) : Vec := .six ((List.range c).map fun i => sixFrom (l.drop (6 * i)))
def wholeLarge (c : ℕ) (l : List ℕ) : Vec := .large6 ((List.range c).map fun i => Large.sixFrom (l.drop (6 * i)))
/-- A public vector of count values from its bytes. -/
def decode : Ring → ℕ → Bytes → Option Vec
  | .Bit, c, b => (unpackBits c b).map (bitsOf c)
  | .Residue, c, b => (unpackQ c b).map residuesOf
  | .K, c, b => if b.length = 32 * c then some (.k ((List.range c).map fun i => kOf ((b.drop (32 * i)).take 32))) else none
  | .Z n, c, b => (unpack n.val c b).map (numbersOf n.val)
  | .L n, c, b => (unpack n.val (256 * c) b).map fun l => .two n.val (wholeL n.val c l)
  | .P, c, b => (unpackP c b).map fun l => .big (l.map fun x => (x : Fp))
  | .Six, c, b => (unpackPrimes true c b).map (wholeSix c)
  | .Short, c, b => (unpackS c b).map fun l => .ten (l.map fun x => (x : Fs))
  | .P26, c, b => (unpackS (26 * c) b).map fun l => .p26 (pList c l)
  | .Large, c, b => (Large.unpackP c b).map fun l => .large (l.map fun x => (x : Large.Fp))
  | .Large6, c, b => (Large.unpackP (6 * c) b).map (wholeLarge c)
  | _, c, b => (unpackRing true c b).map fun l => .f ((List.range c).map fun i => fOf ((l.drop (11 * i)).take 11))
/-- The bytes of a vector. A point of a bit or of a value modulo 2^n gives its coefficient of z^0. -/
def encode (m : ℕ) : Ring → Vec → Bytes
  | .Bit, v => pack 1 (v.ks.map fun y => (pr m y).toNat)
  | .Residue, v => pack 23 (v.qs.map ZMod.val)
  | .K, v => v.ks.flatMap kBytes
  | .Z n, v => pack n.val ((v.ls n.val).map (prZ m n.val))
  | .L n, v => pack n.val ((v.ls n.val).flatMap (coordsL n.val))
  | .P, v => pBytes v.ps
  | .Six, v => v.sixes.flatMap sixBytes
  | .Short, v => pack 10 (v.ss.map ZMod.val)
  | .P26, v => pack 10 (v.ts.flatMap pCoeffs)
  | .Large, v => Large.pBytes v.larges
  | .Large6, v => pack 49 (v.large6s.flatMap Large.sixCoeffs)
  | _, v => v.fs.flatMap fBytes

/-- The words hold count lanes in this many planes, with zeros past the last lane. -/
def Planes (m planes count : ℕ) (l : List U64) (x : List K) : Prop :=
  let w := (count + 63) / 64
  l.length = planes * w ∧ (∀ c < planes, ∀ i, count ≤ i → i < 64 * w → bit l (64 * (c * w) + i) = false) ∧
    x = (List.range count).map fun i => ∑ c ∈ Finset.range planes, bitK (bit l (64 * (c * w) + i)) * zeta m ^ c
/-- A vector of the code holds count values of a ring, or nothing. Values modulo 2^n have n bits, and their points h ≥ n bits. -/
def IsVec (m planes : ℕ) (ring : Ring) (count : ℕ) : store.Data → Vec → Prop
  | .None, .none => True
  | .Words l, .k x => ring = .Bit ∧ Planes m planes count l.val x
  | .Residues l, .q x => ring = .Residue ∧ l.val.length = count ∧ Red l.val ∧ l.val.map res = x
  | .K l, .k x => ring = .K ∧ l.val.length = count ∧ elsK l.val = x
  | .F l, .f x => ring = .F ∧ l.val.length = count ∧ RedF l.val ∧ elsF l.val = x
  | .Wide l, .two h x => (∃ n, ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ h ∧ h ≤ 41 ∧ (planes = 1 → h = n.val)) ∧
      l.val.length = planes * count ∧ Under h l.val ∧ pointsZ m h planes count l.val = x
  | .L l, .two h x => (∃ n, ring = .L n ∧ n.val = h ∧ 1 ≤ h ∧ h ≤ 41) ∧ l.val.length = count ∧ (∀ a ∈ l.val, Under h a.val) ∧ l.val.map (elL h) = x
  | .Wide l, .big x => ring = .P ∧ l.val.length = count ∧ RedP l.val ∧ l.val.map resP = x
  | .Six l, .six x => ring = .Six ∧ l.val.length = count ∧ RedSix l.val ∧ elsSix l.val = x
  | .Residues l, .ten x => ring = .Short ∧ l.val.length = count ∧ RedS l.val ∧ l.val.map resS = x
  | .P l, .p26 x => ring = .P26 ∧ l.val.length = count ∧ RedPs l.val ∧ elsP l.val = x
  | .Wide l, .large x => ring = .Large ∧ l.val.length = count ∧ Large.RedP l.val ∧ l.val.map Large.resP = x
  | .Large l, .large6 x => ring = .Large6 ∧ l.val.length = count ∧ Large.RedSix l.val ∧ Large.elsSix l.val = x
  | _, _ => False

/-- The words of residues modulo q or p or of lane numbers, or an empty list if the vector is not there or lies in another ring. -/
def AsResidues (v : Vec) (l : Slice U32) : Prop := match v with
  | .ten x => RedS l.val ∧ l.val.map resS = x
  | .lanes x => nats l.val = x
  | v => Red l.val ∧ l.val.map res = v.qs
/-- The words of a vector modulo 2^n, P or the large prime, or an empty list if it is not there or lies in another ring. -/
def AsWide (m planes count : ℕ) (v : Vec) (ring : Ring) (l : Slice U64) : Prop := match ring, v with
  | .Z _, .two h x => l.val.length = planes * count ∧ Under h l.val ∧ pointsZ m h planes count l.val = x
  | .Large, v => Large.RedP l.val ∧ l.val.map Large.resP = v.larges
  | _, v => RedP l.val ∧ l.val.map resP = v.ps

/-- What a party holds: points and values of wires, public vectors, what was handed in or replied in private, and the stars modulo 2^n
that it has sent, by their two wires. -/
structure Mem where
  (points values publics handed : ℕ → Vec)
  stars : List ((ℕ × ℕ) × Vec)
/-- The words hold the points of a star modulo 2^n. Their higher bits do not count. -/
def IsStar (m : ℕ) (d : (Wire × Wire) × store.Data) (y : (ℕ × ℕ) × Vec) : Prop := (d.1.1.val, d.1.2.val) = y.1 ∧
  ∃ l n count, d.2 = .Wide l ∧ l.val.length = m * count ∧ y.2 = .two n (pointsZ m n m count l.val)
/-- A public list of lane numbers, which the caller gives. -/
def IsPicks (u : Shown) : Prop := u.given = true ∧ u.ring = .Residue
/-- A public vector of the code holds values of its ring, or lane numbers. An audit gives copies of replies in such vectors. -/
def IsPublic (m : ℕ) (u : Shown) (d : store.Data) (v : Vec) : Prop := IsVec m 1 u.ring u.count.val d v ∨
  IsPicks u ∧ ∃ l, d = .Residues l ∧ l.val.length = u.count.val ∧ v = .lanes (nats l.val)
/-- The public vectors of the code are these. -/
def Shows (P : Plan) (l : List store.Data) (x : ℕ → Vec) : Prop := l.length = P.publics.val.length ∧
  ∀ p (h : p < l.length), IsPublic (deg P) (shown P p) l[p] (x p)
/-- The store of the code holds this memory. -/
structure Stands (P : Plan) (s : store.Store) (x : Mem) : Prop where
  points : s.points.val.length = P.nodes.val.length ∧ ∀ w (h : w < s.points.val.length),
    IsVec (deg P) (deg P) (node P w).ring (node P w).count.val s.points.val[w] (x.points w)
  values : s.values.val.length = P.nodes.val.length ∧ ∀ w (h : w < s.values.val.length),
    IsVec (deg P) 1 (node P w).ring (node P w).count.val s.values.val[w] (x.values w)
  publics : Shows P s.publics.val x.publics
  handed : s.handed.val.length = P.steps.val.length ∧ ∀ p (h : p < s.handed.val.length),
    IsVec (deg P) 1 (step P p).ring (step P p).count.val s.handed.val[p] (x.handed p)
  stars : List.Forall₂ (IsStar (deg P)) s.stars.val x.stars
  held : ∀ w < P.nodes.val.length, ∀ h l, x.points w = .two h l → h = heldBits P w
/-- The count coefficients of the star of the lists x and s. -/
def starOf {R : Type} [CommRing R] (count : ℕ) (x s : List R) : List R :=
  (List.range count).map fun i => starAt (s.length / 256) (x.getD · 0) (s.getD · 0) (i / 256) (i % 256)
def starred (ring : Ring) (count : ℕ) (x s : Vec) : Vec := match ring with
  | .Z n => .two n.val (starOf count (x.ls n.val) (s.ls n.val))
  | .Large => .large (starOf count x.larges s.larges)
  | _ => .big (starOf count x.ps s.ps)
/-- The points of a form on count lanes. -/
def evaluate (x : ℕ → Vec) (ring : Ring) (count : ℕ) (f : Form) : Vec :=
  let y := f.products.val.foldl (fun sum p => sum.add ((x p.1.val).mul (x p.2.val))) (f.linear.elim (.zero ring count) fun a => x a.val)
  f.star.elim y fun s => y.add (starred ring count (x s.1.val) (x s.2.val))

/-! ## Plain plans -/
def PlainRing (r : Ring) : Prop := r = .Bit ∨ r = .Residue ∨ r = .K ∨ r = .F
def WideRing (r : Ring) : Prop := (∃ n, (r = .Z n ∨ r = .L n) ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∨ r = .P ∨ r = .Six ∨ r = .Large ∨ r = .Large6
def ShortRing (r : Ring) : Prop := r = .Short ∨ r = .P26
def RingOk (r : Ring) : Prop := PlainRing r ∨ WideRing r ∨ ShortRing r
/-- The rings of places with parts or masks in further slots. -/
def LaneRing (r : Ring) : Prop := r = .Bit ∨ r = .Residue ∨ r = .Short
def CheckRing (r : Ring) : Prop := r = .K ∨ r = .F ∨ (∃ n, r = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∨ r = .Six ∨ r = .P26 ∨ r = .Large6
/-- w is a wire of this ring and count. -/
def IsWire (P : Plan) (w : ℕ) (ring : Ring) (count : ℕ) : Prop := w < P.nodes.val.length ∧ (node P w).ring = ring ∧ (node P w).count.val = count
def IsShown (P : Plan) (p : ℕ) (ring : Ring) (count : ℕ) : Prop :=
  p < P.publics.val.length ∧ (shown P p).ring = ring ∧ (shown P p).count.val = count ∧ ¬ IsPicks (shown P p)
/-- The words, strings or numbers that a wire reads from its region. -/
def pieces (n : Node) : ℕ := match n.ring with
  | .Bit => (n.count.val + 63) / 64
  | .K => 4 * n.count.val
  | .F => 11 * n.count.val
  | .L _ => 256 * n.count.val
  | .Six | .Large6 => 6 * n.count.val
  | .P26 => 26 * n.count.val
  | _ => n.count.val
/-- The unit holds numbers of 2, 4 or 8 bytes, which fit n bits. -/
def Numbered (n : ℕ) (u : program.Unit) : Prop := ∃ b, u = .Number b ∧ b.val = if n ≤ 16 then 2 else if n ≤ 32 then 4 else 8
/-- The units that the pieces of a ring read, and those that give second forms in a ring. -/
def FitsUnit (ring : Ring) (u : program.Unit) : Prop := match ring with
  | .Z n => Numbered n.val u ∨ n.val = 17 ∧ (u = .Up ∨ u = .Small)
  | .L n => Numbered n.val u
  | .P => u = .Prime ∨ u = .Down
  | .Six => u = .Prime
  | .Short | .P26 => u = .Short
  | .Large | .Large6 => u = .Large
  | _ => u = if ring = .Bit ∨ ring = .K then .Word else .String
def SecondUnit (ring : Ring) (u : program.Unit) : Prop :=
  u = .Up ∧ ring = .P ∨ u = .Down ∧ ring = zRing 41 ∨ u = .Small ∧ (ring = .P ∨ ring = .Residue)
/-- An earlier wire of bits that stands in time, and that the parties who know w know. -/
def Feeds (P : Plan) (w a : ℕ) : Prop := a < w ∧ (node P a).ring = .Bit ∧ (node P a).ready.val ≤ (node P w).ready.val ∧
  ∀ j, (node P w).known.val.testBit j → (node P a).known.val.testBit j
def NodeOk (P : Plan) (w : ℕ) : Prop :=
  let n := node P w
  let same (a : Wire) := Feeds P w a.val ∧ (node P a.val).count = n.count
  let pub (p : Public) := IsShown P p.val .Bit n.count.val ∧ (shown P p.val).ready.val ≤ n.ready.val
  RingOk n.ring ∧ 0 < n.count.val ∧ n.count.val < cap ∧ n.slot.val < P.terms.slots.val ∧ match n.op with
  | .Drawn r a => r.val < P.regions.val.length ∧ a.val + pieces n ≤ (region P r.val).len.val ∧ n.ready.val = 0 ∧
      (n.slot = (region P r.val).slot ∨ n.ring = .P) ∧ FitsUnit n.ring (region P r.val).unit
  | .Second r a => r.val < P.regions.val.length ∧ a.val + pieces n ≤ (region P r.val).len.val ∧ n.ready.val = 0 ∧
      n.known.val = 0 ∧ (region P r.val).copy = none ∧ SecondUnit n.ring (region P r.val).unit
  | .Low a => n.ring = .Bit ∧ a.val < w ∧ (∃ k, (node P a.val).ring = .Z k) ∧ (node P a.val).count = n.count ∧
      (node P a.val).ready.val ≤ n.ready.val ∧ n.known.val = 0
  | .Given | .Shown => True
  | .OfSet U => n.ring = .Bit ∧ U.val < 2 ^ P.terms.n.val ∧ n.known.val = 2 ^ P.terms.n.val - 1 - U.val
  | .Xor a b => n.ring = .Bit ∧ same a ∧ same b
  | .Not a => n.ring = .Bit ∧ same a
  | .And a p | .Flip a p => n.ring = .Bit ∧ same a ∧ pub p
  | .Sum l _ => n.ring = .Bit ∧ l.val ≠ [] ∧ ∀ a ∈ l.val, same a
  | .Concat l => n.ring = .Bit ∧ (l.val.map (·.2.2.val)).sum = n.count.val ∧
      ∀ x ∈ l.val, Feeds P w x.1.val ∧ x.2.1.val + x.2.2.val ≤ (node P x.1.val).count.val
  | .Zero => n.ring = .Bit
  | .Pick l p => n.ring = .Bit ∧ n.known.val = 0 ∧ p.val < P.publics.val.length ∧ IsPicks (shown P p.val) ∧ (shown P p.val).count = n.count ∧
      (shown P p.val).ready.val ≤ n.ready.val ∧ (∀ a ∈ l.val, Feeds P w a.val) ∧ (l.val.map fun a => (node P a.val).count.val + 1).sum < cap
/-- s has whole polynomials, and x as many for each 256 lanes of the form. Modulo a prime the form has one run, on up to 32 polynomials. -/
def StarOk (P : Plan) (ring : Ring) (count x s : ℕ) : Prop := ∃ p, IsWire P s ring (256 * p) ∧
  ((∃ n, ring = .Z n) ∧ 256 ∣ count ∧ IsWire P x ring (p * count) ∨
    (ring = .P ∨ ring = .Large) ∧ count ≤ 256 ∧ p ≤ 32 ∧ IsWire P x ring (256 * p))
def FormOk (P : Plan) (f : Form) (ring : Ring) (count : ℕ) : Prop :=
  (∀ s ∈ f.star, StarOk P ring count s.1.val s.2.val) ∧ f.products.val.length < cap ∧ ∀ w ∈ formWires f, IsWire P w ring count
/-- Places modulo 2^n and the two primes send forms, and those in their check rings the points that the check hands in. They lie in slot 0 unless
they are packed, open a claim by slot or stand in a firm plan. -/
def WideStep (P : Plan) (s : Step) : Prop := WideRing s.ring ∧ (s.kind = .Kept ∨ s.kind = .Open) ∧
  (s.form = none ↔ (∃ n, s.ring = .L n) ∨ s.ring = .Six ∨ s.ring = .Large6) ∧ (s.packed = none → s.slot.val = 0 ∨
    ((s.kind = .Open ∧ ∃ n, s.ring = .L n) ∧ ∃ F ∈ P.folds.val, F.by_slot.val ≠ []) ∨ P.firm.isSome) ∧ (∀ a ∈ s.mask, ¬ FromSmall P a.val) ∧
  ∀ n, s.ring = .L n → n.val = checkBits P
/-- A side reads a wire of this ring that holds whole entries. -/
def SideOk (P : Plan) (ring : Ring) (d : Dot) (v : View) : Prop :=
  v.wire.val < P.nodes.val.length ∧ (node P v.wire.val).ring = ring ∧ d.outer.val ∣ (node P v.wire.val).count.val
/-- A dot on bits or modulo p, whose columns fit a group of the check. -/
def DotFits (P : Plan) (ring : Ring) (d : Dot) : Prop := (ring = .Bit ∨ ring = .Short) ∧ DotOk d ∧
  d.cols.val ≤ (if ring = .Bit then 256 else 26) ∧ max d.rows.val d.cols.val * d.inner.val * d.outer.val < cap ∧ SideOk P ring d d.left
def StepOk (P : Plan) (p : ℕ) : Prop :=
  let s := step P p
  let c := s.count.val
  let masked := ∃ a o u, s.mask = some a ∧ s.out = some o ∧ s.public = some u ∧ (node P o.val).op = .Shown ∧ (node P o.val).ready = s.round
  let open' := s.mask = none ∧ s.out = none ∧ s.public.isSome
  (PlainRing s.ring ∨ WideStep P s ∨ ShortRing s.ring ∧ (s.kind = .Kept ∨ s.kind = .Open ∨ ∃ j, s.kind = .Note j)) ∧ 0 < c ∧ c < cap ∧ 1 ≤ s.round.val ∧ s.round.val ≤ rounds P ∧ s.senders.val ≠ 0 ∧
  s.senders.val &&& preparers P = s.senders.val ∧ s.slot.val < P.terms.slots.val ∧
  (∀ d ∈ s.dot, DotFits P s.ring d ∧ c = d.rows.val * d.cols.val * d.outer.val ∧ (∃ f ∈ s.form, f.products.val = [] ∧ f.star = none) ∧
    (s.inner = none → SideOk P s.ring d d.right)) ∧
  (∀ e ∈ s.inner, s.dot.isSome ∧ s.ring = .Short ∧ DotFits P .Short e ∧ SideOk P .Short e e.right) ∧
  (s.parts.val.length < 32 ∧ ∀ a ∈ s.parts.val, s.kind = .Open ∧ s.packed = none ∧ s.form.isSome ∧ LaneRing s.ring ∧
    IsWire P a.val s.ring c ∧ (node P a.val).ready.val < s.round.val) ∧
  (s.also.val.length < 32 ∧ ∀ a ∈ s.also.val, s.kind = .Kept ∧ LaneRing s.ring ∧ IsWire P a.1.val s.ring c ∧ IsWire P a.2.val s.ring c ∧
    (∃ r i, (node P a.1.val).op = .Drawn r i) ∧ (node P a.2.val).op = .Shown ∧ (node P a.2.val).ready = s.round) ∧
  (∀ a ∈ s.mask, IsWire P a.val s.ring c ∧ ((∃ r i, (node P a.val).op = .Drawn r i) ∨ ∃ b, (node P a.val).op = .Low b)) ∧
  (∀ o ∈ s.out, IsWire P o.val s.ring c) ∧
  (∀ u ∈ s.public, IsShown P u.val s.ring c ∧ (shown P u.val).ready = s.round) ∧
  (∀ f ∈ s.form, FormOk P f s.ring c ∧ (s.dot = none → formWires f ≠ []) ∧ ∀ w ∈ reads f ++ dotWires s, (node P w).ready.val < s.round.val) ∧
  (∀ k ∈ s.packed, k = s.slot ∧ 1 < P.terms.slots.val ∧ s.senders.val = preparers P ∧ s.form.isSome ∧
    (s.ring = .Bit ∨ s.ring = .Residue ∨ (∃ n, s.ring = .Z n) ∨ s.ring = .Short) ∧ (s.kind = .Kept ∨ s.kind = .Open)) ∧
  (∀ v ∈ s.voids, ∃ k, s.kind = .Cut k) ∧ match s.kind with
  | .Input j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧ masked
  | .Note j => j.val < 32 ∧ s.senders.val = 2 ^ j.val ∧ s.form = none ∧ (s.ring = .Residue ∨ s.ring = .Short ∨ s.ring = .Bit ∧ P.firm.isSome) ∧ open'
  | .Kept => masked ∧ (s.form = none → s.ring ≠ .Bit)
  | .Open => open' ∧ (s.form = none → s.ring ≠ .Bit)
  | .Loose t => t.val ∈ allTargets P ∧ (s.ring = .K ∨ s.ring = .F) ∧ s.form = none ∧ s.mask.isSome ∧ s.out = none ∧ s.public = none
  | .Sum => s.ring = .Residue ∧ s.form = none ∧ open'
  | .Cut k => s.ring = .Residue ∧ s.form = none ∧ open' ∧ 0 < k.group.val ∧ k.group.val ∣ c ∧ 0 < k.kept.val ∧ k.kept.val ≤ k.bits.val ∧
      k.bits.val ≤ 13 ∧ k.offset.val < 2 ^ 13 ∧ ∃ v ∈ s.voids, IsShown P v.val .Bit (c / k.group.val * (members s.senders.val).card)
/-- The rules on parties, wires and places that Program keeps. The files on draws, the check and the link add theirs. -/
structure Framed (P : Plan) : Prop where
  terms : Valid P.terms
  parties : preparers P ||| P.parties.outsiders.val < 2 ^ P.terms.n.val ∧ preparers P &&& P.parties.outsiders.val = 0 ∧
    2 * P.terms.f.val < (members (preparers P)).card ∧ (1 < P.terms.slots.val → P.firm = none → preparers P = 2 ^ P.terms.n.val - 1)
  lengths : P.nodes.val.length < cap ∧ P.steps.val.length < cap ∧ P.publics.val.length < cap ∧ P.lines.val.length < cap ∧
    P.regions.val.length < cap ∧ rounds P < cap ∧ (P.steps.val.map fun s => s.count.val).sum < cap
  nodes : ∀ w < P.nodes.val.length, NodeOk P w
  steps : ∀ p < P.steps.val.length, StepOk P p
  publics : ∀ p < P.publics.val.length, RingOk (shown P p).ring ∧ (shown P p).count.val < cap
  rounds : ∀ r, 1 ≤ r → r ≤ rounds P → places P r = (List.range P.steps.val.length).filter fun p => (step P p).round.val = r
/-- Such a plan that is not firm: its checks end in Verdict, and its guards prepare. Their number is free here (Guarding.Rule). -/
structure Regular (P : Plan) : Prop extends Framed P where
  batch : if P.run then P.folds.val = [] ∧ P.link = none ∧ P.parties.outsiders.val = 0 ∧ P.checks.val.length < cap
    else P.checks.val = [] ∧ P.folds.val ≠ []
  rings : (∀ c ∈ P.checks.val, (c.folds.val.map (·.ring)).Sublist [.K, .F, .P26]) ∧
    ∃ n : Usize, 1 ≤ n.val ∧ n.val ≤ 41 ∧ (P.folds.val.map (·.ring)).Sublist [.K, .F, .L n, .Six, .P26, .Large6]
  kind : P.firm = none ∧ guards P &&& preparers P = guards P
/-- Such a plan on all sets, with no parts of replies and no claims by slot. It may have guards. -/
structure Plain (P : Plan) : Prop extends Regular P where
  whole : P.covered = false ∧ (∀ s ∈ P.steps.val, s.unseen.val = 0) ∧ (∀ F ∈ P.folds.val, F.by_slot.val = [] ∧ F.alone = false) ∧
    ∀ c ∈ P.checks.val, ∀ F ∈ c.folds.val, F.by_slot.val = [] ∧ F.alone = false
/-- A batch with no dot, pick, part or mask in a further slot. -/
structure Simple (P : Plan) : Prop where
  batch : P.run = false
  steps : ∀ s ∈ P.steps.val, s.dot = none ∧ s.inner = none ∧ s.parts.val = [] ∧ s.also.val = []
  lines : ∀ L ∈ P.lines.val, L.dot = none ∧ L.parts.val = []
  picks : (∀ n ∈ P.nodes.val, ∀ l p, n.op ≠ .Pick l p) ∧ ∀ u ∈ P.publics.val, ¬ IsPicks u
/-- A simple batch with no guards on bits, residues modulo q, K and F alone, also in its lines and regions. It has no given public vector
of residues (IsPicks). -/
structure OnFields (P : Plan) : Prop extends Plain P where
  fields : (∀ n ∈ P.nodes.val, PlainRing n.ring) ∧ (∀ s ∈ P.steps.val, PlainRing s.ring) ∧ (∀ u ∈ P.publics.val, PlainRing u.ring) ∧
    (∀ L ∈ P.lines.val, PlainRing L.ring) ∧ (∀ G ∈ P.regions.val, G.unit = .Word ∨ G.unit = .String) ∧
    (P.folds.val.map (·.ring)).Sublist [.K, .F]
  simple : Simple P
  unguarded : P.seals = none

end Refine.SeedEngine.Batch
