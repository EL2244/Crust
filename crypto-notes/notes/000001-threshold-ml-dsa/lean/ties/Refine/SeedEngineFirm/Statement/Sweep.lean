import Refine.SeedEngine.Statement.Draw
import Refine.SeedEngine.Statement.Lam
import Refine.SeedEngine.Statement.Terms
import Refine.SeedEngineFirm.Statement.Pads
/-! # One pass over the seeds

The new long streams of section 2 of specs/exact-robust.md. A job sums rows of units of one class over the held sets of a family, each times a
weight, and take reads vectors from these sums. Points modulo 2^n come modulo 2^32. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical Finset
open seed_engine.firm.sweep (Logs Table Job Drawn)
open Common (Bytes)
open Fips204.Keccak (absorb)
open Refine.Mldsa (read st cshakeHead)

/-! ## Weights in all rings -/
instance : Mul Weights := ⟨fun a b => ⟨a.k * b.k, a.q * b.q, fun n => a.l n * b.l n, a.p * b.p, a.s * b.s, a.g * b.g⟩⟩
instance : Sub Weights := ⟨fun a b => ⟨a.k - b.k, a.q - b.q, fun n => a.l n - b.l n, a.p - b.p, a.s - b.s, a.g - b.g⟩⟩
instance : Pow Weights ℕ := ⟨fun a d => ⟨a.k ^ d, a.q ^ d, fun n => a.l n ^ d, a.p ^ d, a.s ^ d, a.g ^ d⟩⟩
instance : Inv Weights := ⟨fun a => ⟨Ring.inverse a.k, Ring.inverse a.q, fun n => Ring.inverse (a.l n), Ring.inverse a.p,
  Ring.inverse a.s, Ring.inverse a.g⟩⟩
/-- The product of f over a set. -/
def prodOn (U : Finset ℕ) (f : ℕ → Weights) : Weights :=
  ⟨∏ u ∈ U, (f u).k, ∏ u ∈ U, (f u).q, fun n => ∏ u ∈ U, (f u).l n, ∏ u ∈ U, (f u).p, ∏ u ∈ U, (f u).s, ∏ u ∈ U, (f u).g⟩
/-- The point of holder j, and slot s. -/
def holderAt (m j : ℕ) : Weights := ⟨pointE m j, pointQ j, fun n => pointZ m n j, pointP j, pointS j, Large.pointP j⟩
def slotAt (t : keys.Terms) (s : ℕ) : Weights := ⟨slotE t s, -s, fun n => slotZ t n s, -s, -s, -s⟩
/-- The words hold these weights. The weight modulo P is not held. -/
def IsUnits (m : ℕ) (u : firm.sweep.Units) (w : Weights) : Prop := IsE m u.1 w.k ∧ IsQ u.2.1 w.q ∧ IsS u.2.2.1 w.s ∧
  ((∀ c, m ≤ c → (nats u.2.2.2.1.val)[c]! = 0) ∧ ∀ n, 1 ≤ n → n ≤ 64 → elZ m n u.2.2.2.1 = w.l n) ∧ Large.IsP u.2.2.2.2 w.g
/-- Lane by lane, the sum of the vectors y i times the weights w i. -/
def combine {ι : Type} (ring : Ring) (count : ℕ) (I : Finset ι) (w : ι → Weights) (y : ι → Vec) : Vec :=
  let lanes {R : Type} [CommRing R] (a : ι → R) (x : ι → List R) := (List.range count).map fun l => ∑ i ∈ I, a i * (x i).getD l 0
  match ring with
  | .Residue => .q (lanes (w · |>.q) (y · |>.qs))
  | .F => .f (lanes (inF <| w · |>.q) (y · |>.fs))
  | .Short => .ten (lanes (w · |>.s) (y · |>.ss))
  | .P26 => .p26 (lanes (inP <| w · |>.s) (y · |>.ts))
  | .Z n | .L n => .two n.val (lanes (w · |>.l n.val) (y · |>.ls n.val))
  | .Large => .large (lanes (w · |>.g) (y · |>.larges))
  | .Large6 => .large6 (lanes (Large.inSix <| w · |>.g) (y · |>.large6s))
  | _ => .k (lanes (w · |>.k) (y · |>.ks))

/-! ## Units and rows -/
/-- The class of the units of a ring, the units of a block, and the first block of a class for c = 1. -/
def unitClass : Ring → ℕ
  | .Z _ | .L _ => 3 | .Large | .Large6 => 4 | .Residue | .F => 1 | .Short | .P26 => 2 | _ => 0
def perBlock (c : ℕ) : ℕ := [2, 4, 12, 4, 2][c]!
def classRange : ℕ := 68 * 2 ^ 34
/-- The key of the stream of a seed under a label and a name. -/
def streamKey (label : String) (k : keys.Keys) (nm : Bytes) (i : ℕ) : Bytes :=
  read (prf (keyList k.seeds)[i]! label (bytes k.«name».val ++ le 4 (nats k.sets.val)[i]! ++ nm)) 0 64
/-- Unit u of a class: a word, a residue modulo q or p, a number of four bytes, or a residue modulo the large prime. -/
def unitAt (aes : Cipher) (form : keys.Long) (κ : Bytes) (c u : ℕ) : ℕ := match c with
  | 0 => number (read (longTape aes form κ) (8 * u) 8)
  | 1 => residueAt aes form κ u
  | 2 => shortAt aes form κ u
  | 3 => number (read (longTape aes form κ) (4 * u) 4)
  | _ => largeAt aes form κ u
/-- The units of a row of count values. A wide row holds elements of E or of the Galois ring, or fills a multiple of three. -/
def rowUnits (m : ℕ) (ring : Ring) (count : ℕ) (wide : Bool) : ℕ := match ring with
  | .Bit => if wide then (m * ((count + 7) / 8) + 7) / 8 else (count + 63) / 64
  | .K => 4 * count
  | .Z _ => if wide then m * count else count
  | .L _ => 256 * count
  | .Large6 => 6 * count
  | .F => 11 * count
  | .P26 => if wide then 3 * ((26 * count + 2) / 3) else 26 * count
  | .Short => if wide then 3 * ((count + 2) / 3) else count
  | _ => count
/-- The ring in which values come from streams. -/
def widened : Ring → Ring
  | .Z _ => .Z 32#usize | .L _ => .L 32#usize | ring => ring
/-- The vector that the units x 0, x 1, ... of a row give. -/
def rowOf (m : ℕ) (ring : Ring) (count : ℕ) (wide : Bool) (x : ℕ → ℕ) : Vec :=
  let lanes {R : Type} (f : ℕ → R) := (List.range count).map f
  let bitAt (p : ℕ) := bitK ((x (p / 64)).testBit (p % 64))
  match ring with
  | .Bit => .k (lanes fun l => if wide then ∑ b ∈ range m, bitAt (8 * b * ((count + 7) / 8) + l) * zeta m ^ b else bitAt l)
  | .Residue => .q (lanes fun l => x l)
  | .F => .f (lanes (pieceF x 0))
  | .Short => .ten (lanes fun l => x l)
  | .P26 => .p26 (lanes fun l => pOf ((List.range 26).map fun c => x (26 * l + c)))
  | .Z _ => .two 32 (lanes fun l => if wide then along (zetaL m 32) m fun b => x (b * count + l) else x l)
  | .L _ => .two 32 (lanes fun l => along (genL 32) 256 fun c => x (256 * l + c))
  | .Large => .large (lanes fun l => x l)
  | .Large6 => .large6 (lanes fun l => Large.sixFrom ((List.range 6).map fun c => x (6 * l + c)))
  | _ => .k (lanes fun l => ∑ a ∈ range 256, gen ^ a * bitAt (256 * l + a))
/-- The rings that streams serve. -/
def Served (r : Ring) : Prop := r ≠ .P ∧ r ≠ .Six

/-! ## Tables and jobs -/
/-- The generator of the units of E whose logarithms the tables hold. -/
def generator (m : ℕ) : K := inE m (if m = 8 then 3 else 2)
structure IsLogs (m : ℕ) (L : Logs) : Prop where
  order : L.order.val = 2 ^ m - 1
  exp : ∀ i < 2 ^ m - 1, IsE m L.exp.val[i]! (generator m ^ i)
  log : ∀ a < 2 ^ m, (L.log.val[a]!).val < 2 ^ m - 1 ∧ (a ≠ 0 → generator m ^ (L.log.val[a]!).val = inE m a)
/-- T holds one factor for each of n holders, and gives their product over each set in E, modulo q and modulo p. In E it gives a logarithm, if no factor is zero. -/
structure IsTable (m n : ℕ) (T : Table) (f : ℕ → Weights) : Prop where
  factors : T.half.val = n / 2 ∧ T.factors.val.length = n ∧ ∀ u (h : u < T.factors.val.length), IsUnits m T.factors.val[u] (f u)
  products : ∀ U : U32, U.val < 2 ^ n → firm.sweep.Table.of T U ⦃ a b c => let w := prodOn (members U.val) f
    a.val < 2 * 2 ^ m ∧ ((∀ u ∈ members U.val, (f u).k ≠ 0) → generator m ^ a.val = w.k) ∧ IsQ b w.q ∧ IsS c w.s ⦄
/-- The factors of φ_U at this holder, for slot s. -/
def phiFactor (k : keys.Keys) (s u : ℕ) : Weights :=
  let m := degreeOf k.terms
  (holderAt m k.me.val - holderAt m u) * (slotAt k.terms s - holderAt m u)⁻¹

/-- The members of held set number i in the set of the pass. -/
def meetsAt (k : keys.Keys) (meets i : ℕ) : ℕ := (members ((nats k.sets.val)[i]! &&& meets)).card
/-- The rows of a job: a held set of its family, and the number of a coefficient. -/
def rowsOf (k : keys.Keys) (meets : ℕ) (J : Job) : Finset (ℕ × ℕ) := (range k.sets.val.length ×ˢ range J.lens.val.length).filter fun r =>
  InFamily J.family (nats k.sets.val)[r.1]! ∧ meetsAt k meets r.1 + r.2 < J.lens.val.length
/-- The units of such a row, and zeros after its end. The rows of a seed follow each other. -/
def rowUnit (aes : Cipher) (label : String) (k : keys.Keys) (nm : Bytes) (meets : ℕ) (J : Job) (r : ℕ × ℕ) (u : ℕ) : ℕ :=
  let lens := (nats J.lens.val).drop (meetsAt k meets r.1)
  if u < lens[r.2]! then unitAt aes k.terms.long (streamKey label k nm r.1) J.«class».val (J.«at».val + (lens.take r.2).sum + u) else 0
/-- The rules on a job with the factors f and the step s. -/
structure JobOk (k : keys.Keys) (meets : ℕ) (J : Job) (f : ℕ → Weights) (s : Weights) : Prop where
  sizes : J.«class».val < 5 ∧ (0 < (nats J.lens.val)[0]! ∧ (nats J.lens.val)[0]! < 2 ^ 43) ∧ J.lens.val.length ≤ 32 ∧
    (∀ n ∈ nats J.lens.val, n ≤ (nats J.lens.val)[0]!) ∧ J.«at».val < 2 ^ 55 ∧ ∀ p V, J.family = .Known p V → p.val < 32
  step : IsUnits (degreeOf k.terms) J.step s
  single : J.lens.val.length = 1 ∧ meets = 0 ∨
    J.own = false ∧ J.«class».val < 4 ∧ (J.«class».val = 2 → 3 ∣ J.«at».val ∧ ∀ n ∈ nats J.lens.val, 3 ∣ n)
  own : J.own = true → J.«class».val < 3
  units : J.«class».val = 0 → s.k ≠ 0 ∧ ∀ U ∈ nats k.sets.val, InFamily J.family U → ∀ u ∈ members U, (f u).k ≠ 0
/-- The ring and the lanes of len units of a class, and the words that hold the weighted sum (0) or the plain sum (1). -/
def unitRing : ℕ → Ring
  | 0 => .Bit | 1 => .Residue | 2 => .Short | 3 => .Z 32#usize | _ => .Large
def unitLanes (c len : ℕ) : ℕ := if c = 0 then 64 * len else len
def sumOf (D : Drawn) (c i : ℕ) : store.Data :=
  let words := (D.words.val.map (·.val))[i]!
  if c = 0 then .Words words else if c < 3 then .Residues (D.values.val.map (·.val))[i]! else .Wide words
/-- D holds the sum of the rows x r of len units of class c times the weights w r, and their plain sum if own is set. -/
def HoldsSums {ι : Type} (m c len : ℕ) (own : Bool) (D : Drawn) (I : Finset ι) (w : ι → Weights) (x : ι → ℕ → ℕ) : Prop :=
  let sum (w : ι → Weights) := combine (unitRing c) (unitLanes c len) I w fun r => rowOf m (unitRing c) (unitLanes c len) false (x r)
  D.len.val = len ∧ IsVec m m (unitRing c) (unitLanes c len) (sumOf D c 0) (sum w) ∧
    (own = true → IsVec m 1 (unitRing c) (unitLanes c len) (sumOf D c 1) (sum fun _ => 1))

/-! ## Claims -/
/-- Units, logarithms and tables. -/
def UnitTables : Prop := Words64 → ∀ e m, IsSmall e m → IsUnits m firm.sweep.Units.ONE 1 ∧
  (∀ a b x y, IsUnits m a x → IsUnits m b y → firm.sweep.Units.times a e b ⦃ r => IsUnits m r (x * y) ⦄ ∧
    firm.sweep.Units.minus a b ⦃ r => IsUnits m r (x - y) ⦄ ∧ firm.sweep.Units.inverse a e ⦃ r => IsUnits m r x⁻¹ ⦄) ∧
  (∀ j : Usize, j.val + 1 < 2 ^ m → firm.sweep.Units.holder j ⦃ r => IsUnits m r (holderAt m j.val) ⦄) ∧
  firm.sweep.Logs.new e ⦃ IsLogs m ⦄ ∧ ∀ L, IsLogs m L →
    (∀ (u : Slice firm.sweep.Units) f, u.val.length ≤ 32 → (∀ i (h : i < u.val.length), IsUnits m u.val[i] (f i)) →
      firm.sweep.Table.new L u ⦃ T => IsTable m u.val.length T f ⦄) ∧
    ∀ (k : keys.Keys) (s : Usize), Seeded k → degreeOf k.terms = m → s.val < k.terms.slots.val →
      firm.sweep.Units.slot k s ⦃ r => IsUnits m r (slotAt k.terms s.val) ⦄ ∧
      firm.sweep.Table.phi k L s ⦃ T => IsTable m k.terms.n.val T (phiFactor k s.val) ⦄

/-- Classes and rows. -/
def RowSizes : Prop := Words64 → firm.sweep.RANGE ⦃ r => r.val = classRange ⦄ ∧ nats firm.sweep.EACH.val = [2, 4, 12, 4, 2] ∧
  ∀ ring, firm.sweep.class ring ⦃ a b => a.val = unitClass ring ∧ b.val = perBlock (unitClass ring) ⦄ ∧
    ∀ e m (count : Usize) wide, IsSmall e m → count.val < 2 ^ 48 → firm.sweep.row e ring count wide ⦃ r => r.val = rowUnits m ring count.val wide ⦄

/-- **A pass gives the sums of all jobs.** Row d of a seed has the weight of its set times the step to the power d. -/
def Sweeps : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → ∀ k label (start : Array U64 25#usize) (nm : Array U8 64#usize) (meets : U32)
  (tables : Slice Table) (jobs : Slice Job) (f : ℕ → ℕ → Weights) (s : ℕ → Weights), let m := degreeOf k.terms
  Seeded k → st start = absorb 136 (cshakeHead (text "KMAC") (text label)) → tables.val.length < cap →
  (∀ i (h : i < tables.val.length), IsTable m k.terms.n.val tables.val[i] (f i)) →
  (∀ i (h : i < jobs.val.length), jobs.val[i].table.val < tables.val.length ∧ JobOk k meets.val jobs.val[i] (f jobs.val[i].table.val) (s i)) →
  firm.sweep.sweep k (start, nm) meets tables jobs ⦃ r => r.val.length = jobs.val.length ∧ ∀ i (h : i < jobs.val.length) (h' : i < r.val.length),
    let J := jobs.val[i]
    HoldsSums m J.«class».val (nats J.lens.val)[0]! J.own r.val[i] (rowsOf k meets.val J)
      (fun x => prodOn (members (nats k.sets.val)[x.1]!) (f J.table.val) * s i ^ x.2) (rowUnit aes label k (bytes nm.val) meets.val J) ⦄

/-- **take reads a row from such sums,** times a factor, or from the plain sum. Bits take a factor only in a wide row. -/
def TakesRows : Prop := Words64 → ∀ e m, IsSmall e m → ∀ (ι : Type) (I : Finset ι) (w : ι → Weights) (x : ι → ℕ → ℕ) len own D ring (count a : Usize) wide,
  Served ring → HoldsSums m (unitClass ring) len own D I w x → len < 2 ^ 48 → 0 < count.val → a.val + rowUnits m ring count.val wide ≤ len →
  (∀ n, ring = .L n → wide = false) → let rows (r : ι) := rowOf m ring count.val wide fun u => x r (a.val + u)
  (∀ u y, IsUnits m u y → (ring = .Bit → wide = false → y.k = 1) → firm.sweep.Drawn.take D e (ring, count, wide) a (some u)
    ⦃ d => IsVec m m (widened ring) count.val d (combine (widened ring) count.val I (fun r => y * w r) rows) ⦄) ∧
  (own = true → unitClass ring < 3 → wide = false → firm.sweep.Drawn.take D e (ring, count, wide) a none
    ⦃ d => IsVec m 1 ring count.val d (combine ring count.val I (fun _ => 1) rows) ⦄)

/-- packed joins the points of planes to elements of the check ring modulo 2^32, and typed joins residues to elements of F or over p. -/
def Packs : Prop := Words64 →
  (∀ e m (count : Usize) (x : alloc.vec.Vec U64) each, IsSmall e m → each ≤ 256 → count.val < 2 ^ 40 → x.val.length = m * (count.val * each) →
    firm.sweep.packed e count x ⦃ d => IsVec m 1 (.L 32#usize) count.val d (.two 32 ((List.range count.val).map fun i =>
      ∑ c ∈ range each, genL 32 ^ c * (pointsZ m 32 m (count.val * each) x.val).getD (each * i + c) 0)) ⦄) ∧
  ∀ (x : alloc.vec.Vec U32) count m, (∀ ring, ring = .Residue ∨ ring = .Short → firm.sweep.typed ring x = .ok (.Residues x)) ∧
    (Red x.val → x.val.length = 11 * count → firm.sweep.typed .F x ⦃ d => IsVec m 1 .F count d (wholeF count (nats x.val)) ⦄) ∧
    (RedS x.val → x.val.length = 26 * count → firm.sweep.typed .P26 x ⦃ d => IsVec m 1 .P26 count d (.p26 (pList count (nats x.val))) ⦄)

end Refine.SeedEngineFirm
