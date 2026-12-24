import Refine.SeedEngine.Statement.Sizes
import Refine.SeedEngine.Statement.Long
import Refine.SeedEngine.Statement.Tree
import SeedEngine.Statement.Ties
import Rust.SeedEngineLink.Funs
/-! # The link between bits and residues

Algorithm 3 of specs/seed-engine.md, for the modulus q and, as section 10 adds, for the modulus p. A number m names the modulus, 0 for
q and 1 for p. Weights, slacks, leaves, the claimed product and the tree are those of SeedEngine. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset Function Classical
open seed_engine.program hiding Ring Unit
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Refine.Mldsa (read)

/-! ## Fields of a plan -/
/-- The sums of a modulus, and the bits of N_t and of k_t. -/
def sumCount (m : ℕ) : ℕ := if m = 0 then 9 else 20
def widthN (m : ℕ) : ℕ := if m = 0 then 23 else 10
def widthK (m : ℕ) : ℕ := if m = 0 then 43 else 31
/-- The moduli for which the second coin gives exponents. -/
def moduli (P : Plan) : ℕ := if ∃ t, GapIn P .P26 t then 2 else 1
def dealers (P : Plan) : List Dealer := P.link.elim [] (·.dealers.val)
/-- The place of coin i + 1. -/
def coinPlace (P : Plan) (i : ℕ) : ℕ := P.link.elim 0 fun l => (l.coins.val[i]!).val
def numbersAt (P : Plan) (l : ℕ) : Numbers := P.numbers.val[l]!
/-- The ties of vector i before its side k. -/
def tiedBefore (P : Plan) (i k : ℕ) : ℕ := (((sides P i).take k).map fun w => (node P w).count.val).sum
/-- The mask and the wire of the list of a dealer. -/
def listMask (P : Plan) (d : Dealer) : ℕ := (step P d.list.val).mask.elim 0 (·.val)
def listWire (P : Plan) (d : Dealer) : ℕ := (step P d.list.val).out.elim 0 (·.val)
/-- The wires ν of a dealer, the wires of bits in its numbers, those under its leaves, in order, and the words of its leaves. -/
def nuWires (d : Dealer) : List ℕ := d.sums.val.map (·.nu.val)
def numberWires (P : Plan) (d : Dealer) : List ℕ := (nats d.numbers.val).flatMap fun l => (numbersAt P l).bits.val.map (·.1.val)
def leafWires (P : Plan) (d : Dealer) : List ℕ := numberWires P d ++ d.sums.val.flatMap fun u => [u.nu_bits.val, u.quotients.val]
def leafWords (P : Plan) (d : Dealer) : ℕ := ((leafWires P d).map fun w => ((node P w).count.val + 63) / 64).sum
/-- The public reply of a place. -/
def replyAt (P : Plan) (x : Mem) (p : ℕ) : Vec := (step P p).public.elim .none fun u => x.publics u.val
/-- The step f for each dealer that party me is. -/
def asDealer (P : Plan) (me : ℕ) (f : Mem → Dealer → Mem) (x : Mem) : Mem := ((dealers P).filter (·.owner.val = me)).foldl f x

/-! ## Rules on plans -/
def IsPlace (P : Plan) (p : ℕ) (kind : Kind) (ring : Ring) (count : ℕ) : Prop :=
  p < P.steps.val.length ∧ (step P p).kind = kind ∧ (step P p).ring = ring ∧ (step P p).count.val = count
def IsGiven (P : Plan) (w count : ℕ) : Prop := IsWire P w .K count ∧ (node P w).op = .Given
def NumbersOk (P : Plan) (n : Numbers) : Prop := let m := n.modulus.val
  m ≤ 1 ∧ n.count.val ≤ 2 ^ 20 ∧ n.bits.val.length < cap ∧ (∀ b ∈ n.bits.val, IsWire P b.1.val .Bit n.count.val) ∧
  (n.bits.val.map (·.2.val)).sum < 2 ^ widthN m ∧ match n.factors with
  | .Direct i a => i.val < P.ties.val.length ∧ a.val < modValue m ∧ n.count.val = tied P i.val ∧ m = modOf P i.val
  | .Given s => s.val < P.factors.val.length ∧ n.count = P.factors.val[s.val]! ∧ m = 0
/-- The wires ν, N and k of the sums u, and the place of their note. -/
def SumsOk (P : Plan) (d : Dealer) (u : Sums) : Prop := let m := u.modulus.val
  IsWire P u.nu.val (tieRing m) (sumCount m) ∧ IsPlace P u.gaps.val (.Note d.owner) (tieRing m) (sumCount m) ∧
  IsWire P u.nu_bits.val .Bit (widthN m * sumCount m) ∧ IsWire P u.quotients.val .Bit (widthK m * sumCount m) ∧
  (node P u.nu_bits.val).slot.val = 0 ∧ (node P u.quotients.val).slot.val = 0
/-- A dealer has the sums of the moduli under which it has numbers. -/
structure DealerOk (P : Plan) (d : Dealer) : Prop where
  numbers : d.numbers.val ≠ [] ∧ d.numbers.val.length < cap ∧ (∀ l ∈ d.numbers.val, l.val < P.numbers.val.length) ∧
    ((nats d.numbers.val).map fun l => (numbersAt P l).count.val).sum ≤ 2 ^ 20
  moduli : d.sums.val.map (·.modulus.val) = [0, 1].filter fun m => ∃ l ∈ nats d.numbers.val, (numbersAt P l).modulus.val = m
  sums : ∀ u ∈ d.sums.val, SumsOk P d u
  depth : d.depth.val = Nat.clog 2 (64 * leafWords P d) ∧ d.depth.val ≤ 48
  list : IsPlace P d.list.val (.Input d.owner) .K (d.depth.val * (d.depth.val + 1))
  rows : IsGiven P d.left.val d.depth.val ∧ IsGiven P d.right.val d.depth.val ∧ IsGiven P d.claims.val d.depth.val ∧
    IsGiven P d.last.val P.terms.slots.val
/-- The rules on a plan with a link that Program keeps, where no tree has more than 48 layers. -/
structure LinkOk (P : Plan) : Prop where
  link : P.link.isSome ∧ ∀ i < 2, IsPlace P (coinPlace P i) .Open .K 1
  lengths : (dealers P).length < cap ∧ P.numbers.val.length < cap ∧ P.ties.val.length < cap ∧
    ((dealers P).map (·.numbers.val.length)).sum < cap
  ties : TiesOk P
  numbers : ∀ n ∈ P.numbers.val, NumbersOk P n
  dealers : ∀ d ∈ dealers P, DealerOk P d

/-! ## The state -/
/-- Exponents of the generator x of K. -/
abbrev Expo := ZMod (2 ^ 256 - 1)
/-- The weights of the ties and the given factors, by vector, sum and lane, and after the second coin the digest g and the χ_t, where
those for p follow those for q. -/
structure Linked where
  (weights factors : List (List (List ℕ)))
  coin : Option (Bytes × (ℕ → Expo))
/-- Given factors lie under q. Each vector of weights that is there has the sums of its modulus, with one residue for each tie. -/
def Shaped (P : Plan) (y : Linked) : Prop := (∀ a ∈ y.factors, ∀ b ∈ a, ∀ c ∈ b, c < q) ∧ ∀ i < y.weights.length,
  y.weights[i]!.length = sumCount (modOf P i) ∧ ∀ b ∈ y.weights[i]!, b.length = tied P i ∧ ∀ c ∈ b, c < modValue (modOf P i)
/-- All weights and given factors are there. -/
def Complete (P : Plan) (y : Linked) : Prop :=
  y.weights.length = P.ties.val.length ∧ P.factors.val.length ≤ y.factors.length ∧ ∀ s < P.factors.val.length,
    y.factors[s]!.length = 9 ∧ ∀ b ∈ y.factors[s]!, b.length = (P.factors.val[s]!).val
/-- The factor â of number i of vector l in sum t. -/
def factor (P : Plan) (y : Linked) (l t i : ℕ) : ℕ := match (numbersAt P l).factors with
  | .Direct j a => ((y.weights[j.val]!)[t]!).getD i 0 * a.val % modValue (numbersAt P l).modulus.val
  | .Given s => ((y.factors[s.val]!)[t]!).getD i 0
/-- The weight of bit i in N_t. -/
def weightOfN (m i : ℕ) : ℕ := if m = 0 then gammaWeight (.ofNat 23 i) else 2 ^ (i % 10)
/-- The exponents of the lanes of numbers for the weight 1, of N and of k. -/
def etaBase (P : Plan) (y : Linked) (χ : ℕ → Expo) (l i : ℕ) : Expo := let m := (numbersAt P l).modulus.val
  ∑ t ∈ range (sumCount m), χ (9 * m + t) * factor P y l t i
def etaN (m : ℕ) (χ : ℕ → Expo) (i : ℕ) : Expo := -(weightOfN m i * χ (9 * m + i / widthN m))
def etaK (m : ℕ) (χ : ℕ → Expo) (i : ℕ) : Expo := -(modValue m * 2 ^ (i % widthK m) * χ (9 * m + i / widthK m))
/-- The rows hold f on n lanes. -/
def Rows (v : List (Array k.K 64#usize)) (n : ℕ) (f : ℕ → K) : Prop :=
  v.length = (n + 63) / 64 ∧ ∀ i < n, cell v (i / 64) (i % 64) = f i
/-- The powers that the code keeps after the second coin. -/
structure Expanded (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo) (w : link.Powers) : Prop where
  digest : bytes w.g.val = g
  inverses : w.inverses.val.map (elsK ·.val) =
    (List.range (moduli P)).map fun m => (List.range (sumCount m)).map fun t => gen ^ (-χ (9 * m + t)).val
  tables : w.tables.val.length = moduli P ∧ ∀ m (h : m < w.tables.val.length),
    Tabled w.tables.val[m] ((List.range (sumCount m)).map fun t => gen ^ (χ (9 * m + t)).val) (widthN m)
  fixed : w.fixed.val.length = moduli P ∧ ∀ m (h : m < w.fixed.val.length), ∃ b c, w.fixed.val[m].val = [b, c] ∧
    Rows b.val (widthN m * sumCount m) (fun i => gen ^ (etaN m χ i).val + 1) ∧
    Rows c.val (widthK m * sumCount m) fun i => gen ^ (etaK m χ i).val + 1
  bases : w.bases.val.length = P.numbers.val.length ∧ ∀ l (h : l < w.bases.val.length), w.bases.val[l].val = [] ∨
    Rows w.bases.val[l].val (numbersAt P l).count.val fun i => gen ^ (etaBase P y χ l i).val
def nats3 (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U32))) : List (List (List ℕ)) := v.val.map (·.val.map (nats ·.val))
/-- The state of the code holds y. -/
def IsLinked (P : Plan) (s : link.State) (y : Linked) : Prop :=
  nats3 s.weights = y.weights ∧ nats3 s.factors = y.factors ∧ Shaped P y ∧ match s.powers, y.coin with
  | none, none => True
  | some w, some c => Expanded P y c.1 c.2 w
  | _, _ => False

/-! ## The steps -/
/-- c numbers of w bits, with bit i of number t in lane w t + i. -/
def inLanes (w c : ℕ) (n : ℕ → ℕ) : Vec := .k ((List.range (w * c)).map fun i => bitK ((n (i / w)).testBit (i % w)))
/-- The residues of a vector as numbers, and a vector from numbers. -/
def residues (m : ℕ) (v : Vec) : List ℕ := if m = 0 then v.qs.map ZMod.val else v.ss.map ZMod.val
def residue (m : ℕ) (v : Vec) (t : ℕ) : ℕ := (residues m v).getD t 0
def ofResidues (m : ℕ) (l : List ℕ) : Vec := if m = 0 then .q (l.map (↑)) else .ten (l.map (↑))
/-- The residue ν_t of the sums u, as its dealer knows it. -/
def nuAt (x : Mem) (u : Sums) (t : ℕ) : ℕ := residue u.modulus.val (x.values u.nu.val) t
/-- Step 1: the bits of the larger preimages modulo q, and those of ν_t modulo p. -/
def bitsOfN (x : Mem) (u : Sums) : Vec := let m := u.modulus.val
  inLanes (widthN m) (sumCount m) fun t => if m = 0 then min (nuAt x u t + nuAt x u t / 1023) (2 ^ 23 - 1) else nuAt x u t
def enterN (x : Mem) (d : Dealer) : Mem := d.sums.val.foldl (fun x u => {x with values := update x.values u.nu_bits.val (bitsOfN x u)}) x
/-- The expansion of coin i + 1. -/
def coinTape (P : Plan) (rid : Bytes) (x : Mem) (i : ℕ) : Tape :=
  oracle "seed-engine/coin" (rid ++ le 1 (i + 1) ++ kBytes ((replyAt P x (coinPlace P i)).ks.getD 0 0))
/-- Step 2: the long stream of the weights for each modulus, and the weights among the values l m that BelowQ or BelowP gives on it. -/
def weightTape (P : Plan) (rid : Bytes) (x : Mem) (m : ℕ) : Tape :=
  longTape (fun _ _ _ => 0) .Keccak (read (coinTape P rid x 0) (64 * m) 64)
def allTied (P : Plan) (m i : ℕ) : ℕ := (((List.range i).filter (modOf P · = m)).map (tied P)).sum
def weightsIn (P : Plan) (l : ℕ → List ℕ) : List (List (List ℕ)) := (List.range P.ties.val.length).map fun i => let m := modOf P i
  (List.range (sumCount m)).map fun t => ((l m).drop (sumCount m * allTied P m i + t * tied P i)).take (tied P i)
/-- Number i of vector l, and the sum Z_t of a dealer under the modulus m. -/
def numberAt (P : Plan) (x : Mem) (l i : ℕ) : ℕ :=
  ((numbersAt P l).bits.val.map fun b => if (x.values b.1.val).ks.getD i 0 = 1 then b.2.val else 0).sum
def sumZ (P : Plan) (y : Linked) (x : Mem) (d : Dealer) (m t : ℕ) : ℕ :=
  (((nats d.numbers.val).filter fun l => (numbersAt P l).modulus.val = m).map fun l =>
    ∑ i ∈ range (numbersAt P l).count.val, factor P y l t i * numberAt P x l i).sum
/-- Step 3: the note e_t and the quotient k_t. The number N_t that the bits of step 1 give is ν_t. -/
def noteE (P : Plan) (y : Linked) (x : Mem) (d : Dealer) (u : Sums) (t : ℕ) : ℕ :=
  (((sumZ P y x d u.modulus.val t : ℤ) - nuAt x u t) % modValue u.modulus.val).toNat
def quotientK (P : Plan) (y : Linked) (x : Mem) (d : Dealer) (u : Sums) (t : ℕ) : ℕ :=
  (((sumZ P y x d u.modulus.val t : ℤ) - noteE P y x d u t - nuAt x u t) / modValue u.modulus.val + 1).toNat
def bitsOfK (P : Plan) (y : Linked) (x : Mem) (d : Dealer) (u : Sums) : Vec :=
  inLanes (widthK u.modulus.val) (sumCount u.modulus.val) (quotientK P y x d u)
def noteOf (P : Plan) (y : Linked) (x : Mem) (d : Dealer) (u : Sums) : Vec :=
  ofResidues u.modulus.val ((List.range (sumCount u.modulus.val)).map (noteE P y x d u))
def enterK (P : Plan) (y : Linked) (x : Mem) (d : Dealer) : Mem := d.sums.val.foldl (init := x) fun x u =>
  {x with values := update x.values u.quotients.val (bitsOfK P y x d u), handed := update x.handed u.gaps.val (noteOf P y x d u)}
/-- Step 4: number i of 32 bytes, and χ_t among those that are not refused. -/
def wholeAt (t : Tape) (i : ℕ) : ℕ := number (read t (32 * i) 32)
def Taken (t : Tape) (i : ℕ) : Prop := wholeAt t i ≠ 2 ^ 256 - 1
def chi (t : Tape) (i : ℕ) : Expo := wholeAt t (Nat.nth (Taken t) i)
/-- Step 5: the runs, each a wire with the exponent η of each lane, and the wire, lane and exponent of each leaf. -/
def runs (P : Plan) (y : Linked) (χ : ℕ → Expo) (d : Dealer) : List (ℕ × (ℕ → Expo)) :=
  ((nats d.numbers.val).flatMap fun l => (numbersAt P l).bits.val.map fun b => (b.1.val, fun i => b.2.val * etaBase P y χ l i)) ++
    d.sums.val.flatMap fun u => [(u.nu_bits.val, etaN u.modulus.val χ), (u.quotients.val, etaK u.modulus.val χ)]
def leafCells (P : Plan) (y : Linked) (χ : ℕ → Expo) (d : Dealer) : List (ℕ × ℕ × Expo) :=
  (runs P y χ d).flatMap fun r => (List.range (64 * (((node P r.1).count.val + 63) / 64))).map fun i => (r.1, i, r.2 i)
/-- The leaves. A lane past the end of a wire reads the bit 0, so its leaf is one. -/
def leaves (P : Plan) (y : Linked) (χ : ℕ → Expo) (x : Mem) (d : Dealer) (b : List Bool) : K :=
  ((leafCells P y χ d).map fun c => leaf gen c.2.2 ((x.values c.1).ks.getD c.2.1 0)).getD (indexOf b) 1
/-- Step 6 at the dealer: its list. -/
def enterList (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo) (x : Mem) (d : Dealer) : Mem :=
  {x with values := update x.values (listWire P d) (.k
    (honestList g d.owner.val (leaves P y χ x d) d.depth.val (x.values (listMask P d)).ks (parts d.depth.val)))}
/-- The claim w^y for the notes e, and the notes that the replies show. -/
def claimOf (χ : ℕ → Expo) (d : Dealer) (e : Sums → ℕ → ℕ) : K := gen ^ (d.sums.val.map fun u => let m := u.modulus.val
  claimed (modValue m) (fun t : Fin (sumCount m) => e u t) fun t => χ (9 * m + t)).sum.val
def noteAt (P : Plan) (x : Mem) (u : Sums) : ℕ → ℕ := residue u.modulus.val (replyAt P x u.gaps.val)
/-- Step 6 on points: the parts of a list, and the states from the claim. -/
def partOf (P : Plan) (x : Mem) (d : Dealer) : ℕ → K × K := pair (x.points (listWire P d)).ks
def stage (P : Plan) (g : Bytes) (χ : ℕ → Expo) (x : Mem) (d : Dealer) : ℕ → Stage K :=
  Stage.afterAt first (claimOf χ d (noteAt P x)) (partOf P x d) (linkCoin g d.owner.val (pair (replyAt P x d.list.val).ks))
/-- Step 7: the wires of the first line, and the part of the last row in slot s. -/
def firstLine (P : Plan) (g : Bytes) (χ : ℕ → Expo) (x : Mem) (v : ℕ → Vec) (d : Dealer) : ℕ → Vec :=
  let row (f : ℕ → K) : Vec := .k ((List.range d.depth.val).map fun k => f (ending k))
  update (update (update v d.left.val (row fun i => (partOf P x d i).1)) d.right.val (row fun i => (partOf P x d i).2))
    d.claims.val (row fun i => (stage P g χ x d i).c)
def lastPart (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo) (x : Mem) (d : Dealer) (s : ℕ) : K :=
  let t := stage P g χ x d (parts d.depth.val)
  (if s = 0 then t.c + 1 else 0) + ((leafCells P y χ d).mapIdx fun n c => if (node P c.1).slot.val = s then
    eqAt t.u n * (gen ^ c.2.2.val + 1) * (x.points c.1).ks.getD c.2.1 0 else 0).sum
def rowsOf (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo) (x : Mem) : Mem :=
  {x with points := (dealers P).foldl (init := (dealers P).foldl (firstLine P g χ x) x.points) fun v d =>
    update v d.last.val (.k ((List.range P.terms.slots.val).map (lastPart P y g χ x d)))}
/-- Step 8: the part of Δ_t in slot s under the modulus m, in the ring R of its residues, and the parts of Δ_tie. -/
def gapAt (R : Type) [CommRing R] (P : Plan) (y : Linked) (x : Mem) (m s t : ℕ) : R :=
  (if s = 0 then ((dealers P).map fun d => ((d.sums.val.filter (·.modulus.val = m)).map fun u =>
    (residue m (x.points u.nu.val) t + noteAt P x u t : R)).sum).sum else 0) -
    ∑ i ∈ range P.ties.val.length with modOf P i = m, ∑ k ∈ range (sides P i).length with (node P (sides P i)[k]!).slot.val = s,
      dot ((((y.weights[i]!)[t]!).drop (tiedBefore P i k)).map (↑)) ((residues m (x.points (sides P i)[k]!)).map (↑))
def gapOf (P : Plan) (y : Linked) (x : Mem) (s : ℕ) : F := ∑ t ∈ range 9, inF (gapAt Fq P y x 0 s t) * genF ^ t
def gapOfP (P : Plan) (y : Linked) (x : Mem) (s : ℕ) : P26 := ∑ t ∈ range 20, inP (gapAt Fs P y x 1 s t) * genP ^ t

/-! ## The calls on memory and state -/
/-- The state before the first coin. -/
def Linked.start (P : Plan) : Linked := ⟨[], List.replicate P.factors.val.length [], none⟩
def linkStart (P : Plan) (me : ℕ) (x : Mem) : Mem := asDealer P me enterN x
/-- The state with the weights, if the first 2^56 bytes of each stream hold enough strings under its modulus. -/
def linkWeigh (P : Plan) (rid : Bytes) (y : Linked) (x : Mem) : Option Linked :=
  ((manyBelowQ (weightTape P rid x 0) (9 * allTied P 0 P.ties.val.length) 0).filter (·.2 < 2 ^ 56)).bind fun a =>
    ((manyBelowP (weightTape P rid x 1) (20 * allTied P 1 P.ties.val.length) 0).filter (·.2 < 2 ^ 56)).map fun b =>
      {y with weights := weightsIn P fun m => if m = 0 then a.1 else b.1}
/-- Notes and quotients, or the refusal Order if factors are missing. -/
def linkSums (P : Plan) (me : ℕ) (y : Linked) (x : Mem) : Except Abort Mem :=
  if Complete P y then .ok (asDealer P me (enterK P y) x) else .error .Order
/-- The second coin and the list, if the expansion holds enough numbers that are not refused. -/
def linkProve (P : Plan) (me : ℕ) (rid g : Bytes) (y : Linked) (x : Mem) : Option (Linked × Mem) :=
  let t := coinTape P rid x 1
  if ∃ n, 20 * moduli P - 11 ≤ Nat.count (Taken t) n then
    some ({y with coin := some (g, chi t)}, asDealer P me (enterList P y g (chi t)) x) else none
def linkRows (P : Plan) (y : Linked) (x : Mem) : Linked × Mem := ({y with coin := none}, y.coin.elim x fun c => rowsOf P y c.1 c.2 x)
def linkGap (P : Plan) (y : Linked) (x : Mem) (m slots : ℕ) : Vec :=
  if m = 0 then .f ((List.range slots).map (gapOf P y x)) else .p26 ((List.range slots).map (gapOfP P y x))

/-! ## What each call reads -/
/-- The values of the wires f d are there for each dealer d that party me is. -/
def Own (P : Plan) (me : ℕ) (x : Mem) (f : Dealer → List ℕ) : Prop :=
  ∀ d ∈ dealers P, d.owner.val = me → ∀ w ∈ f d, (x.values w).There
def StartNeeds (P : Plan) (me : ℕ) (x : Mem) : Prop := Own P me x nuWires
def WeighNeeds (P : Plan) (y : Linked) (x : Mem) : Prop := y.weights = [] ∧ y.coin = none ∧ (replyAt P x (coinPlace P 0)).There
def SumsNeeds (P : Plan) (me : ℕ) (x : Mem) : Prop := Own P me x fun d => nuWires d ++ numberWires P d
def ProveNeeds (P : Plan) (me : ℕ) (y : Linked) (x : Mem) : Prop :=
  Complete P y ∧ (replyAt P x (coinPlace P 1)).There ∧ Own P me x fun d => listMask P d :: leafWires P d
def RowsNeeds (P : Plan) (y : Linked) (x : Mem) : Prop := y.coin.isSome ∧ Complete P y ∧ ∀ d ∈ dealers P,
  (replyAt P x d.list.val).There ∧ (∀ u ∈ d.sums.val, (replyAt P x u.gaps.val).There) ∧ ∀ w ∈ listWire P d :: leafWires P d, (x.points w).There
def GapNeeds (P : Plan) (y : Linked) (x : Mem) : Prop := y.weights.length = P.ties.val.length ∧
  (∀ d ∈ dealers P, ∀ u ∈ d.sums.val, (x.points u.nu.val).There ∧ (replyAt P x u.gaps.val).There) ∧
  ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (x.points w).There

/-! ## Claims -/
/-- The common premises. -/
structure Linking (P : Plan) (s : store.Store) (x : Mem) : Prop where
  words : Words64
  framed : Framed P
  link : LinkOk P
  stands : Stands P s x

def LinkStarts : Prop := ∀ P s x (me : Usize) without, Linking P s x → StartNeeds P me.val x →
  link.State.start P me s without ⦃ r s' => IsLinked P r (.start P) ∧ Stands P s' (linkStart P me.val x) ⦄
def LinkWeighs : Prop := ∀ (X : Ext) aes, Aes X aes → ∀ P s x st y y' (rid : Array U8 64#usize), Linking P s x → IsLinked P st y →
  WeighNeeds P y x → linkWeigh P (bytes rid.val) y x = some y' → link.State.weigh st P rid s ⦃ r => IsLinked P r y' ⦄
/-- sums keeps the state, and at a refusal the store. -/
def LinkSums : Prop := ∀ P s x st y (me : Usize), Linking P s x → IsLinked P st y → SumsNeeds P me.val x →
  link.State.sums st P me s ⦃ r st' s' => st' = st ∧ Matches (fun _ => Stands P s') r (linkSums P me.val y x) ∧
    (¬ Complete P y → s' = s) ⦄
/-- The quotient has 43 or 31 bits and makes the slack zero. -/
def LinkSlack : Prop := ∀ P y x, LinkOk P → Shaped P y → ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, ∀ t, let m := u.modulus.val
  quotientK P y x d u t < 2 ^ widthK m ∧ slack (modValue m) (sumZ P y x d m t) (noteE P y x d u t) (nuAt x u t) (quotientK P y x d u t) = 0
def LinkProves : Prop := ∀ P s x st y y' x' (me : Usize) (rid g : Array U8 64#usize), Linking P s x → IsLinked P st y →
  ProveNeeds P me.val y x → linkProve P me.val (bytes rid.val) (bytes g.val) y x = some (y', x') →
  link.State.prove st P me rid g s ⦃ r s' => IsLinked P r y' ∧ Stands P s' x' ⦄
/-- rows returns on all values of the lists and notes. -/
def LinkRows : Prop := ∀ P s x st y, Linking P s x → IsLinked P st y → RowsNeeds P y x →
  link.State.rows st P s ⦃ r s' => IsLinked P r (linkRows P y x).1 ∧ Stands P s' (linkRows P y x).2 ⦄
def LinkGaps : Prop := ∀ P s x st y (m slots : Usize), Linking P s x → IsLinked P st y → GapNeeds P y x → m.val ≤ 1 →
  slots.val ≤ P.terms.slots.val →
  link.State.gap st P s m slots ⦃ r => IsVec (deg P) 1 (gapRing m.val) slots.val r (linkGap P y x m.val slots.val) ⦄

end Refine.SeedEngine.Batch
