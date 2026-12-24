import Refine.GraupelKeygen.Statement.Table
import Refine.GraupelReshare.Statement.Calls
import Refine.MoulinUnaided.Statement.Signing
/-! # The calls that leave the crate, the public values of a run, the forms and the tests

The 5,390 forms are the two bits of round 23 and the 5,388 values that the parties open on the long row after it. A party sends its share of each form,
and the MAC check weighs the same forms. The tests K1 to K5 are written with the functions of Graupel.Keygen.Checks. -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Finset Common _root_.Moulin Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ Q inverseMod roundedQuotient)
open _root_.Graupel.Keygen.Checks (prime primeQ digit joined lenSq OnPoly Bits padded)
open Refine.GraupelFhe (coefficient ofFirst)
open Common.Projection (ternary)

/-! ## The calls -/
/-- Weights on the secrets before a and on Γ, and a constant. -/
structure Pulled (p : ℕ) where (secrets : Fin At.a → ZMod p) (gamma : Fin 128 → ZMod p) (constant : ZMod p)
/-- Both halves of a row at one prime, if it holds this prime. -/
abbrev Halves := Option (List ℕ × List ℕ)
/-- ML-KEM, the hashes, and the calls into graupel-fhe and the core. The parties count from 1. -/
structure Outside where
  (pub : Bytes → Bytes) (valid : Bytes → Prop) (enc : Bytes → Bytes → Option (Bytes × Bytes)) (dec : Bytes → Bytes → Option Bytes)
  committee : ℕ → ℕ → List Bytes → Bytes
  pairHalf : (secret : Bytes) → (a b : ℕ) → (committee low high : Bytes) → Bytes
  matrix : Rho → Mat
  half : (seed kind : Bytes) → (number p : ℕ) → ℕ → ZMod p
  point : (pad : Bool) → (key sid : Bytes) → (src dst : ℕ) → (digest : Bytes) → ℕ → ZQ
  projection : (sid : Bytes) → (coin : List Fp) → ℕ → Stream
  claim : (sid : Bytes) → (coin : List Fp) → (c p : ℕ) → ℕ → ZMod p
  forms : (sid : Bytes) → (coin : List Fp) → ℕ → Fp
  (keyId : Bytes → Bytes) (storedKey : (key sid : Bytes) → (low high : ℕ) → Bytes)
  (record : (share keys : Bytes) → Bytes) (coinKey : (hk handle record : Bytes) → Bytes)
  lockRow : Shape → (ok g gok : List ℤ) → (c₁ : List ℕ) → List ℕ
  mainRow : (sk sk2 ok s γ : List ℤ) → Shape → (c₁ : List ℕ) → (e : List ℤ) → List ℕ
  pull : (p : ℕ) → (η : Fin 61440 → ZMod p) → List Halves → (α : Fin 55 → ZMod p) → Pulled p
  /-- The table's hash and the noise bounds of its trial block, if the table loads. -/
  load : Bytes → Except graupel.Abort (Bytes × Bytes)
variable (U : Outside)

/-! ## Vectors on bytes -/
def write (fs : List Form) (vs : List (List ℕ)) : Bytes := (List.zipWith (fun (f : Form) v => MoulinUnaided.Wire.pack f.bits v) fs vs).flatten
def read (fs : List Form) (y : Bytes) : List (List ℕ) := List.zipWith Form.read fs (cut (fs.map Form.len) y)
/-- One form for each limb of each row. -/
def limbForms : List Form := shapes.flatMap fun s => s.primes.map (.mod · s.count)
/-- n values at each prime of Q. -/
def formsQ (n : ℕ) : List Form := List.ofFn fun l : Fin 6 => .mod (primeQ l) n
/-- The value modulo Q with the residues r, and the residues of n values. -/
def ofLimbs (r : ℕ → ℕ) : ZQ :=
  ∑ l : Fin 6, (Q / primeQ l * inverseMod (Q / primeQ l) (primeQ l) * r l : ℕ)
def limbsQ (n : ℕ) (x : ℕ → ZQ) : List (List ℕ) := List.ofFn fun l : Fin 6 => upTo n fun k => (x k).val % primeQ l

/-! ## Rows and t -/
section Rows
variable (seed : Bytes) (ξ γ : ℕ → ℤ) (s : Shape) (e : ℕ → ℤ)
def part (a n : ℕ) : List ℤ := upTo n fun k => ξ (a + k)
/-- The half c₁ of a row at one prime, and limb after limb. -/
def half (p : ℕ) : List ℕ := upTo s.count fun k => (U.half seed (ascii (label s.kind)) s.number p k).val
def uniform : List ℕ := s.primes.flatMap (half U seed s)
/-- A row under ok modulo Q: e - c₁ ok, and on the signing-key row s₁ round(Q/q) more. -/
def smallRow : RQ :=
  ofFirst 15360 (fun k => e k) + (if s.kind = .SigningKey then (roundedQuotient q : ZQ) • ofFirst 1280 fun k => ξ (At.s + k) else 0) -
    ofFirst 15360 (fun k => ofLimbs fun l => (uniform U seed s).getD (15360 * l + k) 0) * ofFirst 15360 fun k => ξ (At.ok + k)
/-- The limbs of φ_r on the values ξ in the places of the secrets and γ for Γ, plus the error e. -/
def formRow : List (List ℕ) :=
  let c₁ := uniform U seed s
  let limbs (v : List ℕ) (more : ℕ → ℤ) := s.primes.zipIdx.map fun (p, i) => upTo s.count fun k =>
    ((v.getD (s.count * i + k) 0 + more k : ℤ) : ZMod p).val
  match s.kind with
  | .SigningKey | .Zero => limbsQ 15360 (coefficient (smallRow U seed ξ s e))
  | .Lock => limbs (U.lockRow s (part ξ At.ok 15360) (part ξ (At.g + 960 * (s.number / 4)) 960)
      (part ξ (At.gok + 15360 * (s.number / 4)) 15360) c₁) e
  | _ => limbs (U.mainRow (part ξ 0 61440) (part ξ At.sk2 61440) (part ξ At.ok 15360) (part ξ At.s 2816) (upTo 128 γ) s c₁
      (upTo s.count e)) 0
/-- [A | I] on the values in the places of s. -/
def tPart (ρ : Rho) : Vec 6 Fq := image (U.matrix ρ) (fun i => ξ (At.s + i), fun i => ξ (At.s + 1280 + i))
/-- All limbs of all rows, with the error e r on row r, and then t. -/
def formAll (ρ : Rho) (e : ℕ → ℕ → ℤ) : List (List ℕ) :=
  (shapes.zipIdx.flatMap fun (s, r) => formRow U seed ξ γ s (e r)) ++ [List.ofFn fun i => (tPart U ξ ρ i).val]
end Rows

/-! ## Public values -/
/-- sid, the coins in a row, the values that round 23 returned, the limbs of the table, t, and the summed projections. -/
structure Public where
  (sid : Bytes) (omega came : List Fp) (limbs : List (List ℕ)) (t : Vec 6 Fq) (shown : Fin 55 → Fin 512 → ℤ)
namespace Public
variable (v : Public)
def coin (k : ℕ) : List Fp := (v.omega.drop (12 * k)).take 12
/-- ρ from the first ten values of ω₁, and the table's seed from all twelve. -/
def rho : Rho := Rust.fix 32 (le 32 (Nat.ofDigits P (((v.coin 0).take 10).map ZMod.val)))
def seed : Bytes := le 32 (Nat.ofDigits P ((v.coin 0).map ZMod.val))
def table : Bytes := v.seed ++ write limbForms v.limbs
/-- The opened o, its part of Γ, and what the mask at place i adds to become the value there. -/
def opened (k : ℕ) : ℤ := (v.came.getD k 0).valMinAbs
def gamma (k : ℕ) : ℤ := (weight k * v.opened (At.a + k) + 2 ^ 23) / 2 ^ 24
def shift (i : ℕ) : Fp := if i < At.m then 0 else -v.came.getD i 0 + if At.gamma ≤ i then (v.gamma (i - At.gamma) : Fp) else 0
/-- The matrix Π under ω₂. The two bits x and y of an entry give x (1 - 2 y). -/
def bits : Bits := fun k i => ![0, 2, 1, 3] (.ofNat 4 ((U.projection v.sid (v.coin 1) k (i / 4)).val / 4 ^ (i.val % 4)))
def entry (k i : ℕ) : ℤ := ternary (v.bits U (.ofNat 512 k) (.ofNat 61440 i))

/-! ## The claims under ω₃ -/
def drawn (c p : ℕ) : ℕ → ZMod p := U.claim v.sid (v.coin 2) c p
/-- The halves of row r at the prime p. -/
def halves (p r : ℕ) : Halves := let s := shape r
  if p ∈ s.primes then some (v.limbs.getD (∑ i ∈ range r, (shape i).primes.length + s.primes.idxOf p) [], half U v.seed s p) else none
/-- A claim on rows draws a weight α for each group that holds its prime, in turn, and then β. -/
def alpha (c : ℕ) (l : Fin 34) (b : Fin 55) : ZMod (prime l) :=
  if l ∈ holds b then v.drawn U c _ #{i | i < b ∧ l ∈ holds i} else 0
def beta (c : ℕ) (l : Fin 34) (r : Fin 512) : ZMod (prime l) := v.drawn U c _ (#{i | l ∈ holds i} + r)
/-- The weights of claim c on the long row, and its total. -/
def weigh (c : ℕ) : (k : Target) → (ℕ → ZMod k.p) × ZMod k.p
  | .rows l =>
    let α := v.alpha U c l; let β := v.beta U c l
    let η (i : ℕ) : ZMod (prime l) := ∑ r, β r * v.entry U r i
    let x := U.pull (prime l) (fun i => η i) (upTo 72 (v.halves U (prime l))) α
    (fun i => if h : i < At.a then x.secrets ⟨i, h⟩ else if i < At.bits then -(α 54 * η (i - At.a) * weight (i - At.a))
      else if i < At.m then 0 else if i < At.m + 55 * 512 then α (.ofNat 55 ((i - At.m) / 512)) * β (.ofNat 512 (i - At.m))
      else if i < At.m2 then α 54 * β (.ofNat 512 (i - At.m)) * 2 ^ 16 else if i < At.gamma then 0
      else x.gamma (.ofNat 128 (i - At.gamma)) + α 54 * η (i - At.gamma) * 2 ^ 24,
     ∑ b, α b * ∑ r, β r * v.shown b r - x.constant)
  | .key =>
    let β := v.drawn U c q
    (fun i => if At.s ≤ i ∧ i < At.a then ∑ r : Fin 1536, β r * tPart U (Pi.single i 1) v.rho r else 0, ∑ r : Fin 1536, β r * v.t r)
  | .shares _ => (fun i => if At.ok ≤ i ∧ i < At.g then v.drawn U c _ (i - At.ok) else 0, 0)

/-- Digit j of the centred weight of claim c at place i. -/
def digitAt (c j i : ℕ) : ℤ := digit ((v.weigh U c (target c)).1 i).valMinAbs j

/-! ## The forms -/
/-- The factor of form f at place i: two bits, Π m + m2, Π u + m3 for u = Γ - ⌊w⌉ a - (116,906, 0, …), and the digit sums. -/
def factor (f i : ℕ) : Fp :=
  let one (j : ℕ) : Fp := if i = j then 1 else 0
  if f < 2 then one (At.bits + f)
  else if f < 514 then one (At.m2 + (f - 2)) + if At.m ≤ i ∧ i < At.m2 then (v.entry U (f - 2) (i - At.m) : Fp) else 0
  else if f < 1026 then one (At.m3 + (f - 514)) + if At.gamma ≤ i then (v.entry U (f - 514) (i - At.gamma) : Fp)
    else if At.a ≤ i ∧ i < At.bits then (-rounded (i - At.a) * v.entry U (f - 514) (i - At.a) : ℤ) else 0
  else let x := ofDigit (f - 1026)
    one (At.n + (f - 1026)) + (v.digitAt U x.1 x.2 i : Fp)
/-- Form f on the values z, where one is the holder's share of 1. -/
def form (z : ℕ → Fp) (one : Fp) (f : ℕ) : Fp := ∑ i ∈ range At.long, v.factor U f i * z i -
  if 514 ≤ f ∧ f < 1026 then one * 116906 * v.entry U (f - 514) 0 else 0

/-! ## The tests, for T uploaders among N parties -/
variable (T N : ℕ)
def K1 : Prop := ∀ b, 128 * lenSq (v.shown b) ≤ 88 * T * boundSq b
/-- K2 and K3 read 512 opened values from place a of the forms x on. -/
def Short (x : List Fp) (a bound : ℕ) : Prop := 128 * lenSq (fun r : Fin 512 => (x.getD (a + r) 0).valMinAbs) ≤ 88 * T * bound
/-- The digit sums of claim c, joined. -/
def joinedAt (J : List Fp) (c : ℕ) : ℤ := joined fun j : Fin (target c).digits => J.getD (firstDigit c + j) 0
def K4 (J : List Fp) : Prop := (∀ x ∈ J, x.valMinAbs ^ 2 ≤ 183 * 2 ^ 70 * T) ∧
  ∀ c < 188, (joinedAt J c : ZMod (target c).p) = (v.weigh U c (target c)).2
/-- What a party lists for claim k at prime l of Q, on its point x. -/
def listed (x : ℕ → ZQ) (l : Fin 6) (k : ℕ) : ZMod (primeQ l) :=
  ∑ j ∈ range 15360, v.drawn U (188 + 10 * l + k) (primeQ l) j * (x j).val + (x (15360 + 10 * l + k)).val
/-- y i l k is the value that party i lists for this claim. -/
def K5 (J : List Fp) (y : ℕ → (l : Fin 6) → ℕ → ZMod (primeQ l)) : Prop := ∀ (l : Fin 6) (k : ℕ), k < 10 → let c : ℕ := 188 + 10 * l + k
  OnPoly T (Icc 1 N) ((joinedAt J c : ZMod (primeQ l)) - ∑ j ∈ range 15360, v.drawn U c (primeQ l) j * v.opened (At.ok + j)) fun i => y i l k
end Public
end Refine.GraupelKeygen
