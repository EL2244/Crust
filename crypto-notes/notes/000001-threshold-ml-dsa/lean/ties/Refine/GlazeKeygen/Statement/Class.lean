import Refine.GlazeDealer.Statement.Groups
import Refine.Glaze.Statement.Parts.Listed
import Refine.Pingo.Statement.Keys
/-! # The class and the description (section 2 of specs/glaze-keygen.md) -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Rust Classical
open Common (Bytes)
open glaze (params.Row params.Derived)
open Refine.Glaze (IsListed setOf)
open Refine.Pingo (P Crypto take done need orElse within hashed slice)
open List (range)

/-- The variances of Table 3a in thousandths: the noises of groups of 1 to N - T parties, then the piece. -/
def alphas : ℕ × ℕ → List ℕ
  | (5, 7) => [11530, 6393, 3703]
  | (6, 9) => [38700, 11950, 21370, 4836]
  | (7, 10) => [20090, 15130, 19520, 5026]
  | (8, 12) => [48300, 23830, 69040, 27440, 6701]
  | (9, 13) => [30420, 28650, 60750, 28860, 6746]
  | (11, 15) => [22730, 34700, 56030, 30060, 6828]
  | (13, 19) => [56250, 73440, 300400, 244000, 184300, 65510, 10170]
  | (14, 20) => [47940, 80720, 276500, 253500, 183300, 65950, 10210]
  | (17, 25) => [87200, 144800, 927600, 986800, 1347000, 917800, 433200, 115500, 13630]
  | _ => []
/-- The weights for T, N and the size of a signer set, in units of 2^-30. -/
def weights : ℕ × ℕ × ℕ → List ℤ
  | (5, 7, 5) => [207922318, 250002440, 62496381]
  | (6, 9, 6) => [75005745, 158985089, 50352327, 75292054, 5444654, 9994898]
  | (7, 10, 7) => [145659411, 128936683, 32236800, 84212100, 5242346, 6849321]
  | (8, 12, 8) => [70047954, 93450661, 27729439, 27192111, 2170083, 3338856, 60564134, 2243477, 698263, 2801661]
  | (9, 13, 9) => [111796789, 79135119, 19784244, 31360952, 2234835, 2721671, 58175130, 1959837, 504157, 1573592]
  | (11, 15, 11) => [150507807, 66738862, 12740103, 34534023, 2039428, 1723617, 56417775, 1590306, 314647, 645856]
  | (13, 19, 13) => [76083968, 38850446, 9712326, 7959045, 641200, 729532, 8623048, 391903, 108921, 293912, 10297636, 279666, 39809, 23357, 114135,
      26565019, 400905, 33714, 8913, 9651, 73036]
  | (13, 19, 14) => [70649398, 36075414, 11099883, 7390542, 1118103, 664804, 8007116, 951849, 141567, 233278, 9562090, 975259, 71230, 25214, 80046,
      24667518, 2241135, 83762, 13591, 8750, 45182]
  | (13, 19, 16) => [61818224, 31565987, 12626209, 6466724, 1710125, 735966, 7006227, 1655983, 364979, 194569, 1855148, 337290, 59618, 49494, 745587,
      88632, 13182, 21722]
  | (13, 19, 19) => [52057451, 13290812, 955664, 294141, 77884, 31302]
  | (14, 20, 14) => [89474167, 35645963, 8073775, 8704174, 654664, 654758, 8338078, 355638, 89838, 210693, 10387729, 263921, 34986, 17982, 76626,
      26453733, 371953, 29268, 7037, 6477, 43009]
  | (17, 25, 17) => [57561244, 23108990, 5777482, 3018547, 257603, 283487, 2495066, 128397, 36941, 93096, 1648337, 56102, 8913, 5209, 23026, 2218324,
      50210, 5220, 1501, 1544, 10235, 4362687, 63219, 4417, 792, 368, 603, 5475, 15332025, 128861, 5843, 697, 189, 136, 325, 3847]
  | (17, 25, 18) => [54363397, 21825157, 6419372, 2850850, 396678, 264861, 2356452, 252745, 45051, 78565, 1556763, 141443, 13661, 5537, 17787,
      2095083, 167872, 9929, 2037, 1449, 7252, 4120316, 298566, 10705, 1352, 442, 504, 3547, 14480246, 966322, 19187, 1516, 291, 143, 244, 2264]
  | (17, 25, 19) => [51502165, 20676464, 6892341, 2700805, 504967, 264797, 2232428, 350164, 64542, 69138, 1474828, 208489, 26393, 6528, 14272,
      1984816, 260469, 26032, 3176, 1496, 5343, 3903457, 483997, 40443, 2758, 610, 461, 2400, 1626722, 117876, 4227, 534, 174, 199, 1400]
  | (17, 25, 21) => [46597197, 18707277, 7483063, 2443586, 655546, 292350, 2019816, 487115, 117682, 65452, 1334368, 303206, 61993, 13616, 10899,
      391674, 73069, 12100, 2567, 3357, 131024, 18522, 2345, 580, 1268, 54603, 4961, 479, 194, 624]
  | (17, 25, 25) => [39141646, 7857163, 373288, 95698, 16692, 4900, 1639, 683]
  | _ => []

/-- The listed rows, each with its numbers, and the listed sets. No sets stand for all sets of the listed sizes. -/
structure Class where
  first : params.Row
  rows : List (params.Row × params.Derived)
  sets : List ℕ
namespace Class
variable (c : Class)
def T : ℕ := c.first.t.val
def N : ℕ := c.first.n.val
def m : ℕ := c.N - c.T + 1
abbrev par : Fips204.Params := Mldsa.par (setOf c.first.format)
def polys : ℕ := c.par.l + c.par.k
def D : ℕ := (Finset.Icc 1 c.m).lcm id
def Recentred : Prop := 13 ≤ c.T
/-- The numerators over 2^16 of v rho^2 / parts on both parts, for v in thousandths, rounded to the nearest. -/
def variance (v parts : ℕ) : ℕ × ℕ :=
  let num (w : ℤ) := (2 * v * w.toNat ^ 2 * 2 ^ 16 + 10 ^ 9 * parts) / (2 * (10 ^ 9 * parts))
  (num (ints c.first.widths.val)[0]!, num (ints c.first.widths.val)[1]!)
/-- V_s for a group of s < m parties, and V_piece for s = m. -/
def level (s : ℕ) : ℕ × ℕ := c.variance (alphas (c.T, c.N))[s - 1]! 1
def own : ℕ × ℕ := c.variance 100000 c.m
def sizes : List ℕ := (range (c.N + 1)).filter fun s => ∃ x ∈ c.rows, x.1.signers.val = s
/-- beta(s, a) for a signer set of this size. The pairs (s, a) stand by rising s and then rising a. -/
def beta (size s a : ℕ) : ℤ :=
  let pairs := (List.range' 1 (c.m - 1)).flatMap fun s => ((range s).filter (s - 1 - (c.N - size) ≤ ·)).map (s, ·)
  (weights (c.T, c.N, size)).getD (pairs.idxOf (s, a)) 0
def digest : Bytes := hashed "glaze/key-class" (c.rows.flatMap (fun x => Glaze.Centred.record x.1 x.2) ++
  (((List.range' 1 c.m).map c.level ++ [if c.Recentred then c.own else (0, 0)]).flatMap fun v => le 8 v.1 ++ le 8 v.2) ++
  c.sizes.flatMap fun s => Glaze.Listed.signed 4 (weights (c.T, c.N, s))) 64
def numbers : List ℕ := c.rows.map (·.1.number.val)
/-- The part of a description before the keys. -/
def head (level : ℕ) : Bytes :=
  [1, level, c.rows.length].flatMap (le 1) ++ c.numbers.flatMap (le 1) ++ le 4 c.sets.length ++ c.sets.flatMap (le 4) ++ c.digest
/-- The polynomials of u_0 in an opening and in a record. -/
def centred : ℕ := if c.Recentred then c.polys else 0
end Class

/-- The row with this number. -/
def rowOf (n : ℕ) : Option (params.Row × params.Derived) :=
  if h : ∃ x : params.Row × params.Derived, IsListed x.1 ∧ x.1.number.val = n ∧ glaze.params.derive x.1 = .ok x.2 then some h.choose else none
/-- The class of a list that passes CheckList for its first row, which has N > T. -/
def classOf (rows sets : List ℕ) : Option Class := do
  let x ← rows.mapM rowOf
  let first ← x.head?
  guard (Glaze.Listed.CheckList first.1 rows sets ∧ first.1.t.val < first.1.n.val)
  pure ⟨first.1, x, sets⟩

/-- What a description fixes. -/
structure Setup where
  c : Class
  level : ℕ
  (desc keys : Bytes)
namespace Setup
variable (s : Setup)
def did : Bytes := hashed "glaze/key-description" s.desc 64
def both (j : ℕ) : Bytes := slice s.keys 4160 j
def identity (j : ℕ) : Bytes := (s.both j).take 2592
def kem (j : ℕ) : Bytes := (s.both j).drop 2592
end Setup
variable (C : Crypto)
/-- (G0). -/
def setup (desc : Bytes) : P Setup := do
  let s ← within desc do
    let start := (← take 3).map (·.val)
    let rows ← take start[2]!
    let count := number (← take 4)
    let sets ← take (4 * count)
    let c ← orElse .Refused (classOf (rows.map (·.val)) ((range count).map fun x => number (slice sets 4 x)))
    need (start[1]! = 192 ∨ start[1]! = 228) .Refused
    let _ ← take 64
    pure (⟨c, start[1]!, desc, ← take (4160 * c.N)⟩ : Setup)
  need (desc = s.c.head s.level ++ s.keys ∧
    ∀ j < s.c.N, C.valid (s.kem j) ∧ ∀ l < j, s.kem j ≠ s.kem l ∧ s.identity j ≠ s.identity l) .Refused
  pure s
/-- The keys of a lasting seed. A seed of zeros gives none. -/
def enrolled (seed : Bytes) : Bytes := if seed = .replicate 64 0 then [] else
  C.identity (hashed "glaze/enrol-identity" seed 32) ++ C.kemKey (hashed "glaze/enrol-kem" seed 64)
/-- The description of a list, a level and keys. -/
def described (rows sets : List ℕ) (level : ℕ) (keys : List Bytes) : P Bytes := do
  need (∀ k ∈ keys, k.length = 4160) .Malformed
  let c ← orElse .Refused (classOf rows sets)
  (·.desc) <$> setup C (c.head level ++ keys.flatten)

end Refine.GlazeKeygen
