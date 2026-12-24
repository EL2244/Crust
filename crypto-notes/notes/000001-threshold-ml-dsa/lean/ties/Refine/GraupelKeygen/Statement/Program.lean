import Refine.GraupelKeygen.Statement.Layout
import MoulinUnaided.Statement.Programs
/-! # The program of rounds 4 to 17

Section 4 of specs/graupel-keygen.md. A value of the program is a linear form in the places of the layout. It is written as a
function of a holder's shares of the places. The factors of a form read opened values, which V lists in the order of their
opening. The first are the products that the engine opened. Each later vector of openings is a line. -/
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Wire Layout
open _root_.MoulinUnaided.Box (root unity cubeRoot)
open Polynomial (X C cyclotomic)

abbrev Val := (ℕ → Fp) → Fp
def cell (a : ℕ) : Val := fun σ => σ a
def unit : Val := cell one

/-! ## Lines -/
/-- The line tie f c lets the masks f to f + c - 1 of the long row carry their values. -/
inductive Line
  | links | trits | thin (s : ℕ) | tie (first count : ℕ) | lock (j : ℕ) | pairs (c : ℕ) | cubes | range (r : ℕ) | mirror
  | points | squares | norm | good | masked | ends (r : ℕ)
  deriving DecidableEq
/-- The lines of each round. -/
def rounds : ℕ → List Line
  | 4 => [.links, .trits, .thin 0, .tie 122880 15360, .tie 138240 4800] ++ (List.range 5).map .lock ++ (List.range 6).map .pairs
  | 5 => [.cubes, .thin 1] ++ ((List.range 5).map fun j => .tie (143040 + 15360 * j) 15360) ++ [.range 0]
  | 6 => [.thin 2, .tie 219840 2816, .mirror, .range 1]
  | 7 => [.tie 0 61440, .points, .tie 222656 128, .squares, .range 2]
  | 8 => [.tie 61440 61440, .norm, .range 3]
  | 9 => [.range 4]
  | 10 => [.good]
  | 11 => [.masked]
  | 17 => [.tie 222784 2]
  | n => if 12 ≤ n ∧ n ≤ 16 then [.ends (n - 12)] else []
def order : List Line := (List.range' 4 14).flatMap rounds
/-- The products that round r of one comparison takes. -/
def joins (r : ℕ) : ℕ := [21, 10, 5, 2, 1].getD r 0
namespace Line
def len : Line → ℕ
  | links => 256971 | trits | cubes => 5632 | thin _ | norm => 61440 | tie _ c => c | lock _ => 60928 | pairs _ => 22
  | range r => 6 * joins r | mirror => 2816 | points => 121856 | squares => 127 | good => 6 | masked => 2 | ends r => 4 * joins r
/-- The number of the line's first value among all opened values. -/
def start (l : Line) : ℕ := shown.length + ((order.takeWhile (· ≠ l)).map len).sum
/-- The lines that square their values. They take the free values from number 163,464 on, in turn. -/
def Squares : Line → Bool | pairs _ | range _ | points | squares | norm | ends _ => true | _ => false
def blind (l : Line) : ℕ := 163464 + (((order.takeWhile (· ≠ l)).filter Squares).map len).sum
/-- The place of the mask of value i, if it has one. -/
def mask : Line → ℕ → Option ℕ
  | links, i => stack (i / 3 + 1) (i % 3)
  | trits, i => twin (153728 + i) 0
  | thin s, i => twin (159360 + 61440 * s + i) 1
  | tie f _, i => longMask (f + i)
  | lock j, i => twin (30464 * j + i / 2) (i % 2)
  | mirror, i => twin (152320 + i / 2) (i % 2)
  | cubes, _ | good, _ | masked, _ => none
  | l, i => free (l.blind + i)
end Line

/-! ## Maps to points -/
/-- Component j of the small ring multiplies Z to this power, for a root Z of the 77th cyclotomic polynomial. -/
def exponent (j : ℕ) : ℕ := (11 * 3 ^ (j / 10) + 7 * 2 ^ (j % 10)) % 77
def rootOf (n : ℕ) : Fp := 7 ^ ((Moulin.P - 1) / n)
/-- Column j holds Z ^ e j modulo the polynomial. -/
def reduced {n : ℕ} (e : ℕ → ℕ) : Matrix (Fin 60) (Fin n) Fp := fun d j => (Polynomial.modByMonic (X ^ e j) (cyclotomic 77 Fp)).coeff d
/-- The powers below n of 119 points. -/
def powers (n : ℕ) : Matrix (Fin 119) (Fin n) Fp := fun k d => (rootOf 120 ^ k.val) ^ d.val
def toPoints : Matrix (Fin 119) (Fin 60) Fp := powers 60 * reduced (n := 60) exponent
def fromPoints : Matrix (Fin 60) (Fin 119) Fp := (reduced (n := 60) exponent)⁻¹ * reduced (n := 119) id * (powers 119)⁻¹
def toParts : Matrix (Fin 4) (Fin 4) Fp := fun r a => rootOf 5 ^ (2 ^ (r.val + a.val) % 5)
def fromParts : Matrix (Fin 4) (Fin 4) Fp := toParts⁻¹
def entry {m n : ℕ} (M : Matrix (Fin m) (Fin n) Fp) (i j : ℕ) : Fp := if h : i < m ∧ j < n then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
section
variable (x : ℕ → Val)
/-- The transform of each run of 256 values, and its inverse. -/
def ntt (i : ℕ) : Val := ∑ j ∈ range 256, psi ^ ((2 * (i % 256) + 1) * j) • x (256 * (i / 256) + j)
def intt (i : ℕ) : Val := ∑ j ∈ range 256, ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * j + 1) * (i % 256))) • x (256 * (i / 256) + j)
/-- An element of the small ring at the points: slot t at point k has the number 256 k + t. -/
def smallPoints (i : ℕ) : Val := ∑ j ∈ range 60, entry toPoints (i / 256) j • ntt x (256 * j + i % 256)
def fromSmall : ℕ → Val := intt fun i => ∑ k ∈ range 119, entry fromPoints (i / 256) k • x (256 * k + i % 256)
/-- An element of the main ring at the points: slot t of part r at point k has the number 1,024 k + 256 r + t. -/
def mainPoints (i : ℕ) : Val := ∑ j ∈ range 60, entry toPoints (i / 1024) j •
  ∑ a ∈ range 4, entry toParts (i / 256 % 4) a • ntt x (15360 * a + 256 * j + i % 256)
def fromMain : ℕ → Val := intt fun i => ∑ r ∈ range 4, entry fromParts (i / 15360) r •
  ∑ k ∈ range 119, entry fromPoints (i / 256 % 60) k • x (1024 * k + 256 * r + i % 256)
end

/-! ## Gadgets -/
variable (V : ℕ → Fp)
/-- The opened value i of a line, and the opened square of a source. -/
def told (l : Line) (i : ℕ) : Fp := V (l.start + i)
def sq (a : ℕ) : Fp := V (shown.idxOf (prod a a))
def bit (a : ℕ) : Val := (2 : Fp)⁻¹ • (unit + (root (sq V a))⁻¹ • cell a)
/-- The square of value i of a line, from its opening under a mask whose square the engine gave. -/
def square (l : Line) (i : ℕ) : Val := let m := free (l.blind + i); let d := told V l i
  d ^ 2 • unit + (2 * d) • cell m + cell (prod m m)
/-- The product of two bits, from the square of their sum. -/
def both (l : Line) (i : ℕ) (x y : Val) : Val := (2 : Fp)⁻¹ • (square V l i - x - y)
/-- The product of the values 2 i and 2 i + 1 of a line, which opened under twin t. -/
def times (l : Line) (t i : ℕ) : Val := let d := told V l (2 * i); let e := told V l (2 * i + 1)
  (d * e) • unit + d • cell (twin t 1) + e • cell (twin t 0) + cell (prod (twin t 0) (twin t 1))

/-! ## The keys -/
/-- Half the sum of two signs, on the free values from first on. -/
def half (first n k : ℕ) : Val := bit V (free (first + k)) + bit V (free (first + n + k)) - unit
/-- sk after s steps. A step keeps a value with chance 1/2: u becomes (u + u e)/2 for a sign e. -/
def sk : ℕ → ℕ → Val
  | 0, k => half V 0 61440 k
  | s + 1, k => let t := 159360 + 61440 * s + k
    (2 : Fp)⁻¹ • sk s k + (2 : Fp)⁻¹ • (root (sq V (twin t 0)))⁻¹ •
      (told V (.thin s) k • cell (twin t 0) + cell (prod (twin t 0) (twin t 1)))
def okey (k : ℕ) : Val := half V 122880 15360 k
def lockKey (k : ℕ) : Val := half V 153600 4800 k
/-- Lock key j in the small ring: value 16 c + i stands at X ^ i of component c. -/
def spread (j i : ℕ) : Val := if i % 256 < 16 then lockKey V (960 * j + 16 * (i / 256) + i % 256) else 0
def lockOk (j : ℕ) : ℕ → Val := fromSmall fun i => times V (.lock j) (30464 * j + i) i
def skSquare : ℕ → Val := fromMain (square V .points)
def cube (i : ℕ) : Val := let t := 153728 + i
  told V .trits i • cell (twin t 1) + cell (prod (twin t 0) (twin t 1))
def trit (i : ℕ) : Val := let a := twin (153728 + i) 1; let c := (cubeRoot (told V .cubes i))⁻¹
  (unity - unity ^ 2)⁻¹ • (c • cell a - c ^ 2 • cell (prod a a))
def signing (i : ℕ) : Val := trit V i + (3 : Fp) • trit V (2816 + i)
/-- The vector a: the coefficients of the sum of s_b s_b*, with the weight 36 on the polynomials of s₂. -/
def gram : ℕ → Val := intt fun k => ∑ b ∈ range 11, (if b < 5 then 1 else 36 : Fp) •
  let i := 128 * b + if k < 128 then k else 255 - k; times V .mirror (152320 + i) i

/-! ## The two tests -/
/-- Bit j of candidate c, and the product of its bits 2 i + 1 and 2 i. -/
def bitOf (c j : ℕ) : Val := bit V (free (163200 + 44 * c + j))
def pair (c i : ℕ) : Val := both V (.pairs c) i (bitOf V c (2 * i + 1)) (bitOf V c (2 * i))
/-- The bits "below" and "equal" of each digit in base 4 of candidate c against the number k, high digit first. -/
def digits (c k : ℕ) : List (Val × Val) := (List.range 22).reverse.map fun i =>
  let u := bitOf V c (2 * i + 1); let v := bitOf V c (2 * i); let w := pair V c i
  let is (d : ℕ) := [unit - u - v + w, v - w, u - w, w].getD d 0
  (∑ d ∈ range (k / 4 ^ i % 4), is d, is (k / 4 ^ i % 4))
/-- One round joins neighbours, on the products from number i of the line on. The last "equal" is never read. -/
def join (l : Line) : ℕ → List (Val × Val) → List (Val × Val)
  | i, x :: y :: rest => (x.1 + both V l i x.2 y.1, if rest = [] then 0 else both V l (i + 1) x.2 y.2) :: join l (i + 2) rest
  | _, rest => rest
/-- Comparison number c on the lines l, after r rounds. -/
def segments (l : ℕ → Line) (c : ℕ) (first : List (Val × Val)) : ℕ → List (Val × Val)
  | 0 => first
  | r + 1 => join V (l r) (joins r * c) (segments l c first r)
/-- The sum of the two factors of product u of a round. -/
def factors (x : List (Val × Val)) (u : ℕ) : Val := let y := x.getD (2 * (u / 2) + 1) 0
  (x.getD (2 * (u / 2)) 0).2 + if u % 2 = 0 then y.1 else y.2
def less (x : List (Val × Val)) : Val := (x.headD 0).1
def ranges (c : ℕ) : ℕ → List (Val × Val) := segments V .range c (digits V c Moulin.P)
/-- The candidates below P. Test x takes candidate number x of them as its mask. -/
def goods : List ℕ := (List.range 6).filter fun c => told V .good c = 1
def chosen (x : ℕ) : ℕ := (goods V).getD x 0
def cap (x : ℕ) : ℕ := if x = 0 then 225000000 else 82261899999
def tested (x : ℕ) : Val := if x = 0 then ∑ i ∈ range 61440, square V .norm i
  else (171500 : Fp) • gram V 0 + ∑ i ∈ range 127, square V .squares i
/-- The comparisons 2 x and 2 x + 1 place the mask of test x against the ends of an interval. -/
def ends (e : ℕ) : ℕ → List (Val × Val) := let o := told V .masked (e / 2)
  segments V .ends e (digits V (chosen V (e / 2)) (if e % 2 = 0 then o.val + 1 else (o - cap (e / 2)).val))
def passes (x : ℕ) : Val :=
  less (ends V (2 * x) 5) - less (ends V (2 * x + 1) 5) + if (told V .masked x).val < cap x then unit else 0

/-! ## Openings, tests and outputs -/
/-- The value that mask k of the long row carries: sk, sk², ok, the g_j, the g_j ok, s, a and the two bits. -/
def secret (k : ℕ) : Val :=
  if k < 61440 then sk V 3 k else if k < 122880 then skSquare V (k - 61440) else if k < 138240 then okey V (k - 122880)
  else if k < 143040 then lockKey V (k - 138240)
  else if k < 219840 then lockOk V ((k - 143040) / 15360) ((k - 143040) % 15360)
  else if k < 222656 then signing V (k - 219840) else if k < 222784 then gram V (k - 222656) else passes V (k - 222784)
def value : Line → ℕ → Val
  | .links, i => cell (stack 0 (i % 3))
  | .trits, i => cell (prod (twin (153728 + i) 1) (twin (153728 + i) 1))
  | .thin r, i => sk V r i
  | .tie f _, i => secret V (f + i)
  | .lock j, i => smallPoints (if i % 2 = 0 then spread V j else okey V) (i / 2)
  | .pairs c, i => bitOf V c (2 * i + 1) + bitOf V c (2 * i)
  | .cubes, i => cube V i
  | .range r, i => factors (ranges V (i / joins r) r) (i % joins r)
  | .mirror, i => ntt (signing V) (256 * (i / 2 / 128) + if i % 2 = 0 then i / 2 % 128 else 255 - i / 2 % 128)
  | .points, i => mainPoints (sk V 3) i
  | .squares, i => gram V (i + 1)
  | .norm, i => skSquare V i
  | .good, c => less (ranges V c 5)
  | .masked, x => tested V x + ∑ j ∈ range 44, (2 : Fp) ^ j • bitOf V (chosen V x) j
  | .ends r, i => factors (ends V (i / joins r) r) (i % joins r)
/-- What the lines open: each value less its mask. -/
def forms (ls : List Line) : List Val := ls.flatMap fun l => (List.range l.len).map fun i => value V l i - (l.mask i).elim 0 cell
def Squares : Prop := ∀ a, Source a → IsSquare (sq V a) ∧ sq V a ≠ 0
/-- The tests on the values that round n opened. -/
def test (n : ℕ) : Except Abort Unit :=
  if n = 5 then check .OpenedValue (∀ i < 5632, (∃ y, y ^ 3 = told V .cubes i) ∧ told V .cubes i ≠ 0)
  else if n = 10 then do
    check .OpenedValue (∀ c < 6, told V .good c = 0 ∨ told V .good c = 1)
    check .FewCandidates (2 ≤ (goods V).length)
  else pure ()
/-- The line and the number at which the tie of mask k of the long row opens. -/
def carrier (k : ℕ) : Option (Line × ℕ) := order.findSome? fun
  | .tie f c => if f ≤ k ∧ k < f + c then some (.tie f c, k - f) else none
  | _ => none
/-- The rows at the holder of the shares σ. The opened links move each product of the long row to the key of its first place. -/
def kept (σ : ℕ → Fp) : Kept :=
  ({ key := fun _ => coords.symm fun l => σ (stack 0 l), mask := fun _ k => σ (longMask k)
     tie := fun _ k => (carrier k).elim 0 fun y => told V y.1 y.2
     mac := fun _ k => coords.symm fun l => σ (prod (stack (k / 3) l) (longMask k)) +
       (if k.val < 3 then 0 else told V .links (3 * (k / 3 - 1) + l)) * σ (longMask k) },
   { key := fun r => coords.symm fun l => σ (stack (small r) l), mask := fun r k => σ (stack (small r) (3 + k)), tie := 0
     mac := fun r k => coords.symm fun l => σ (prod (stack (small r) l) (stack (small r) (3 + k))) })

/-! ## The run -/
variable {ω : Type} (read : List (Val × Fp) → ω)
/-- The rounds from n on at the holder of the shares σ, where y lists the values that have come. -/
def walk (σ : ℕ → Fp) : (f n : ℕ) → List Fp → Steps (Kept × ω)
  | 0, _, y => .done (.ok (kept (y.getD · 0) σ, read ((shown.map cell ++ forms (y.getD · 0) order).zip y)))
  | f + 1, n, y => .round ((forms (y.getD · 0) (rounds n)).map (· σ)) fun z =>
      match test ((y ++ z).getD · 0) n with
      | .ok _ => walk σ f (n + 1) (y ++ z)
      | .error e => .done (.error e)
/-- A party holds shares of all places, and the least party holds the constant. The coordinator holds nothing. -/
def shares : Option (List Fp × List Fp × Bool) → ℕ → Fp
  | some (x, y, least), w => if w < one then (x ++ y).getD w 0 else if w = one then least.toNat else 0
  | none, _ => 0
def run : Run ω := fun mine o =>
  if Squares (o.getD · 0) then walk read (shares mine) 14 4 o else .done (.error .OpenedValue)

/-! ## The claims -/
/-- Each mask of an opening lies in a ciphertext, serves no other opening, and is no source of a sign. -/
def Once : Prop := ∀ l ∈ order, ∀ i < l.len, ∀ m ∈ l.mask i, m < 16384 * 95 ∧ ¬ Source m ∧
  ∀ l' ∈ order, ∀ i' < l'.len, l'.mask i' = some m → l' = l ∧ i' = i
/-- The counts of each round. No ordered pair stands twice, a ciphertext stands in at most three places of pairs, and at most
2 ^ 21 values are opened. -/
def Counts : Prop := shown.length = 347784 ∧ pairs.length = 108 ∧ pairs.Nodup ∧
  (∀ k, (pairs.countP fun p => p.1 = k) + (pairs.countP fun p => p.2 = k) ≤ 3) ∧
  (List.range' 4 14).map (fun n => ((rounds n).map Line.len).sum) =
    [648975, 143998, 67132, 183581, 122892, 6, 6, 2, 84, 40, 20, 8, 4, 2] ∧ shown.length + (order.map Line.len).sum ≤ 2 ^ 21
/-- The maps to points multiply. The values of two elements at the points, multiplied and mapped back, give the product modulo
the polynomial. The map to the fifth roots is inverted. -/
def Multiplies : Prop := fromParts * toParts = 1 ∧ ∀ u v : Fin 60 → Fp,
  let of (w : Fin 60 → Fp) : Polynomial Fp := ∑ j, C (w j) * X ^ exponent j
  cyclotomic 77 Fp ∣ of (fromPoints.mulVec (toPoints.mulVec u * toPoints.mulVec v)) - of u * of v
/-- Some replies of the right lengths lead through all rounds. -/
def Ends {β : Type} : Steps β → Prop
  | .done b => b.isOk
  | .round x next => ∃ y, y.length = x.length ∧ Ends (next y)
def Reaches : Prop := ∀ (ω : Type) (read : List (Val × Fp) → ω) mine, Ends (run read mine (List.replicate shown.length 1))

variable [graupel_keygen.Ext]
/-- The final check's combination of what was opened, under the weights of any stream: the weight of each place, and the
weighted sum of the values less the constant part. It may follow calls that wipe the shares. -/
def Weighs (p : program.Program) (seen : List (Val × Fp)) : Prop :=
  Wide → ∀ f p', Relation.ReflTransGen (fun a b => program.Program.shed a = .ok b) p p' →
    program.Program.weigh p' (moulin_core.hash.opened 136#usize f) ⦃ r =>
      let sum := ∑ i, filled P seen.length f i • seen[i]
      Holding r.1.val ((List.range one).map fun w => sum.1 (Pi.single w 1)) ∧ Word r.2 (sum.2 - sum.1 (Pi.single one 1)) ⦄
/-- The placement returns the layout. On it, the code's program follows the run on any returned values, for any engine that
reads the final check's combination from what Weighs gives. -/
def Meet : Prop := graupel_keygen.layout.placement ⦃ pl => LaidOut pl.layout ∧
  ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) (σ : Seat) (read : List (Val × Fp) → ω) (B : Box I pl.layout En σ),
    (∀ p seen, p.layout = pl.layout → Weighs p seen → B.Weighed p (read seen)) → Runs pl B (run read) ⦄
end Refine.GraupelKeygen.Program
