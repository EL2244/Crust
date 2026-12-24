import SeedEngine.Specified.Statement.Oracle

/-! # The engine as specified: values from strings of bytes

The premises on reading (`Program.Fair`, `Suffices`, `Keying.Near` and `Streaming.Timed`) are met by the samplers of `specs/seed-engine.md`. From an answer of `H'` or
a pad, a party reads strings in turn and refuses those that are too large (BelowQ, BelowP and the exponents of the link). From a long
stream each value has a string of its own and 32 spares. A sampler may also take a string under a multiple of the modulus and reduce it. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common Setting

/-- A rule for one value: read `bytes` bytes, low end first, keep the low `bits` bits, and take the number if it lies under `m`. -/
structure Rule where
  (bytes bits m : ℕ)

namespace Rule
/-- The sizes fit. -/
def Ok (d : Rule) : Prop := 0 < d.bytes ∧ d.bits ≤ 8 * d.bytes ∧ 0 < d.m ∧ d.m ≤ 2 ^ d.bits
/-- The chance of a refusal. -/
def refusal (d : Rule) : ℝ := 1 - d.m / 2 ^ d.bits
/-- The number in the first string of `w`. -/
def string (d : Rule) (w : List (Fin 256)) : ℕ := Nat.ofDigits 256 ((w.take d.bytes).map Fin.val) % 2 ^ d.bits
/-- BelowQ, BelowP, an element of `K`, and an exponent of the link. -/
def belowQ : Rule := ⟨3, 23, q⟩
@[inherit_doc belowQ] def belowP : Rule := ⟨2, 10, 1021⟩
@[inherit_doc belowQ] def element : Rule := ⟨32, 256, 2 ^ 256⟩
@[inherit_doc belowQ] def exponent : Rule := ⟨32, 256, 2 ^ 256 - 1⟩
end Rule

/-- Reads one value for each rule in turn, with at most `n` strings in all. A refused string serves nothing. -/
def readOn : ℕ → List Rule → List (Fin 256) → Option (List ℕ)
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | n + 1, d :: ds, w =>
    if w.length < d.bytes then none
    else if d.string w < d.m then (d.string w :: ·) <$> readOn n ds (w.drop d.bytes) else readOn n (d :: ds) (w.drop d.bytes)

/-- One mark for each string that `readOn` tests, which is true if it refuses the string. -/
def refusals : ℕ → List Rule → List (Fin 256) → List Bool
  | _, [], _ => []
  | 0, _ :: _, _ => []
  | n + 1, d :: ds, w =>
    if w.length < d.bytes then []
    else if d.string w < d.m then false :: refusals n ds (w.drop d.bytes) else true :: refusals n (d :: ds) (w.drop d.bytes)

/-- How a stream is cut into strings of bytes, such as the pages under each key, and the rules for each part in order. -/
structure Course (Tail : Type) where
  parts : ℕ
  length : Fin parts → ℕ
  cut : Tail ≃ ((k : Fin parts) → Fin (length k) → Fin 256)
  rules : Fin parts → List Rule

namespace Course
variable {Tail V : Type} (c : Course Tail)
/-- The values of part `k`, if its bytes suffice. -/
def values (t : Tail) (k : Fin c.parts) : Option (List ℕ) := readOn (c.length k) (c.rules k) (List.ofFn (c.cut t k))
/-- The refused strings of part `k`. -/
def refused (t : Tail) (k : Fin c.parts) : List Bool := refusals (c.length k) (c.rules k) (List.ofFn (c.cut t k))
/-- Some part runs out. -/
def Short (t : Tail) : Prop := ∃ k, c.values t k = none
/-- The lists of values that the rules allow. -/
def Allowed (v : Fin c.parts → List ℕ) : Prop := ∀ k, List.Forall₂ (fun (d : Rule) x => x < d.m) (c.rules k) (v k)
/-- The tuple that `e` makes from the values, or the given one if a part runs out. -/
def read (e : (Fin c.parts → List ℕ) → V) (a : V × Tail) : V := if c.Short a.2 then a.1 else e fun k => (c.values a.2 k).getD []
/-- The sizes fit, and `e` with a *rest* `e'` is one to one from the allowed lists onto all pairs of a tuple and a rest. The rest holds what `e` drops,
such as the quotient of a number that it reduces. Entries that a program does not use come from further rules. -/
def Fits (e : (Fin c.parts → List ℕ) → V) : Prop := (∀ k, ∀ d ∈ c.rules k, d.Ok) ∧
  ∃ (Rest : Type) (_ : Finite Rest) (_ : Nonempty Rest) (e' : (Fin c.parts → List ℕ) → Rest),
    Set.BijOn (fun v => (e v, e' v)) {v | c.Allowed v} Set.univ
end Course

/-- The program reads its coins and expansions by courses from the list `J`. -/
def Follows {G : Setting} {ι : Type} (J : ι → Course G.Tail) (P : G.Program) : Prop :=
  (∀ r, ∃ i e, (J i).Fits e ∧ P.coins r = (J i).read e) ∧ ∀ b, ∃ i e, (J i).Fits e ∧ P.expand b = (J i).read e

/-- The first of `n + 1` strings that lies under `k m`, reduced modulo `m`, or zero. The specification has `k = 1`. -/
def spared (k m : ℕ) [NeZero m] {b n : ℕ} (x : Fin (n + 1) → Fin (2 ^ b)) : ZMod m :=
  (((List.ofFn x).find? (·.val < k * m)).map fun y => (y.val : ZMod m)).getD 0

/-- The strings that do not lie under `M`, also those after the first that does. -/
def refusedAt (M : ℕ) {b n : ℕ} (x : Fin n → Fin (2 ^ b)) : Finset (Fin n) := {j | M ≤ (x j).val}

/-- **Refusals keep values uniform.** -/
def Even : Prop := ∀ (Tail V : Type) [Fintype Tail] [Nonempty Tail] [Fintype V] [Nonempty V] (c : Course Tail)
  (e : (Fin c.parts → List ℕ) → V), c.Fits e → (unif (V × Tail)).map (c.read e) = unif V

/-- **With no tuple to fall back on,** the values lie within the chance of running out of uniform. This serves pads, covers and MACs. -/
def Nearly : Prop := ∀ (Tail V : Type) [Fintype Tail] [Nonempty Tail] [Fintype V] [Nonempty V] (c : Course Tail)
  (e : (Fin c.parts → List ℕ) → V) (v : V), c.Fits e →
  statDist ((unif Tail).map fun t => c.read e (v, t)) (unif V) ≤ #{t | c.Short t} / Fintype.card Tail

/-- **A stream runs out rarely.** Let each part have at most `n` rules, each of at most `b` bytes and with a chance of refusal of at most `ρ`, and
room for `s` more strings. Then more than `s` of `n + s` strings must be refused. -/
def RunsOut : Prop := ∀ (Tail : Type) [Fintype Tail] (c : Course Tail) (n b s : ℕ) (ρ : ℝ),
  (∀ k, (c.rules k).length ≤ n ∧ b * (n + s) ≤ c.length k ∧ ∀ d ∈ c.rules k, d.Ok ∧ d.bytes ≤ b ∧ d.refusal ≤ ρ) → 0 ≤ ρ →
  (#{t | c.Short t} : ℝ) ≤ c.parts * ((n + s).choose (s + 1) * ρ ^ (s + 1)) * Fintype.card Tail

/-- **Programs that read in this way meet both premises.** The share of short streams counts each course once. -/
def Followed : Prop := ∀ (G : Setting) (X : G.Profile) (ι : Type) [Fintype ι] (J : ι → Course G.Tail) (ε : ℝ),
  (∀ i, (#{t | (J i).Short t} : ℝ) ≤ ε * Fintype.card G.Tail) → (∀ x y, X.parse x = some y → Follows J y.prog) →
  (∀ x y, X.parse x = some y → y.prog.Fair) ∧ Suffices X (Fintype.card ι * ε)

/-- **Spare strings.** The value lies within the chance that all strings are refused of uniform. -/
def Spared : Prop := ∀ (k m b n : ℕ) [NeZero m], 1 ≤ k → k * m ≤ 2 ^ b →
  statDist ((unif (Fin (n + 1) → Fin (2 ^ b))).map (spared k m)) (unif (ZMod m)) ≤ (1 - k * m / 2 ^ b) ^ (n + 1)

/-- **Many values.** A stream holds `n i + 1` strings for value `i`, and a rest that nobody reads. Bits and elements of `K` have one string and cost nothing. -/
def SparedAll : Prop := ∀ (ι Raw Rest V : Type) [Fintype ι] [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] (k m b n : ι → ℕ)
  [∀ i, NeZero (m i)], (∀ i, 1 ≤ k i ∧ k i * m i ≤ 2 ^ b i) →
  ∀ (cut : Raw ≃ ((i : ι) → Fin (n i + 1) → Fin (2 ^ b i)) × Rest) (e : ((i : ι) → ZMod (m i)) ≃ V),
  statDist ((unif Raw).map fun t => e fun i => spared (k i) (m i) ((cut t).1 i)) (unif V) ≤
    ∑ i, (1 - (k i * m i : ℝ) / 2 ^ b i) ^ (n i + 1)

/-- **Refused strings tell nothing of the values,** up to the chance of running out. -/
def NearlyTimed : Prop := ∀ (Tail V : Type) [Fintype Tail] [Nonempty Tail] [Fintype V] [Nonempty V] (c : Course Tail)
  (e : (Fin c.parts → List ℕ) → V) (v : V), c.Fits e →
  leak (fun t => c.read e (v, t)) c.refused ≤ #{t | c.Short t} / Fintype.card Tail

/-- **The same with spare strings,** for one value and for many, with the bounds of `Spared` and `SparedAll`. -/
def SparedTimed : Prop :=
  (∀ (k m b n : ℕ) [NeZero m], 1 ≤ k → k * m ≤ 2 ^ b →
    leak (T := Fin (n + 1) → Fin (2 ^ b)) (spared k m) (refusedAt (k * m)) ≤ (1 - k * m / 2 ^ b) ^ (n + 1)) ∧
  ∀ (ι Raw Rest V : Type) [Fintype ι] [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] (k m b n : ι → ℕ)
    [∀ i, NeZero (m i)], (∀ i, 1 ≤ k i ∧ k i * m i ≤ 2 ^ b i) →
    ∀ (cut : Raw ≃ ((i : ι) → Fin (n i + 1) → Fin (2 ^ b i)) × Rest) (e : ((i : ι) → ZMod (m i)) ≃ V),
    leak (fun t => e fun i => spared (k i) (m i) ((cut t).1 i)) (fun t i => refusedAt (k i * m i) ((cut t).1 i)) ≤
      ∑ i, (1 - (k i * m i : ℝ) / 2 ^ b i) ^ (n i + 1)

/-- **Any code of what time shows tells no more.** So these lists may be written in the one type `Streaming.Shown`. -/
def Coded : Prop := ∀ (T V W W' : Type) [Fintype T] [Nonempty T] [Fintype V] [Nonempty V] (f : T → V) (h : T → W) (w : W → W'),
  leak f (w ∘ h) ≤ leak f h

/-- **Figures.** The four rules fit and refuse with chance under `2⁻⁸`. With room for `n + 64` more strings, `n` such rules run out with chance under
`2⁻⁴⁵⁰`, so `2¹²⁸` courses of two parts leave a share under `2⁻²⁶⁰`. With 32 spares a value costs under `2⁻³²⁰` modulo `q` and `2⁻²⁷⁷` modulo 1021. -/
def StringFigures : Prop :=
  (∀ d ∈ [Rule.belowQ, .belowP, .element, .exponent], d.Ok ∧ d.refusal < 1 / 2 ^ 8) ∧
  (∀ n : ℕ, ((n + (n + 64)).choose (n + 64 + 1) : ℝ) * (1 / 2 ^ 8) ^ (n + 64 + 1) < 1 / 2 ^ 450) ∧
  (2 : ℝ) ^ 128 * (2 * (1 / 2 ^ 450)) < 1 / 2 ^ 260 ∧
  (1 - (q : ℝ) / 2 ^ 23) ^ 33 < 1 / 2 ^ 320 ∧ (1 - (1021 : ℝ) / 2 ^ 10) ^ 33 < 1 / 2 ^ 277

end SeedEngine.Specified
