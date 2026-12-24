import Glaze.Game.Proof.Line.Tools
/-! # The round on whole numbers, and the parts of the proof -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Spec
open Finset hiding image
open Cost Cost.Val
open Cost.Leak (expNeg ladder)
open Cost.Nilas (lib)
open Data (code)
open scoped ENNReal RealInnerProductSpace

abbrev Ints (n : ℕ) := Fin n → ℤ
/-- An integer at `P` places lies within `d` of the real. -/
def Within (d : ℝ) (b : ℤ) (x : ℝ) : Prop := |b / 2 ^ P - x| ≤ d
/-- The vector that integers at `P` places hold. -/
def real (V : Ints 257) : Vec 257 := WithLp.toLp 2 fun i => V i / 2 ^ P
/-- From `P` places to 640. -/
def short (b : ℤ) : ℤ := b / 2 ^ (P - 640)
/-- Integers at `P` places, below `2^12`. -/
abbrev ints {n : ℕ} : Rep (Ints n) := table (int (P + 16))

/-! ## Normal values -/
def normalBy : PMF ℤ := do let c ← ladder (4 ^ 512) 1 254; evenBy (c * 2 ^ (P - 512)) (P - 512)
def longTest (t : Fin 257) (G : Ints 258) : Prop :=
  (257 - t.val : ℤ) * (10 * 2 ^ 29 - 22) ^ 2 * 4 ^ 1280 ≤ 4 * (10 * 2 ^ 29) ^ 2 * ∑ k : Fin 258, if t.val + k < 257 then (G k / 2 ^ (P - 1280)) ^ 2 else 0
def longBy (t : Fin 257) : PMF (Ints 258) := retry 200 (each 258 fun _ => normalBy) (fun G => pure (decide (longTest t G))) 0
def Normal (b : ℤ) (x : ℝ) : Prop := Within (2⁻¹ ^ P) b x ∧ |x| ≤ 64
def NormalNear : Prop := Shadows normalBy (gaussianReal 0 1) Normal (2⁻¹ ^ 500)
def VectorNear : Prop := Shadows (each 257 fun _ => normalBy) (stdGaussian (Vec 257)) (fun G g => ∀ i, Normal (G i) (g i)) (2⁻¹ ^ 490)
def LongNear : Prop := ∀ t, Shadows (longBy t) (long t) (fun G g => (∀ k, Normal (G k) (g k)) ∧ 0.49 ≤ ‖placed t g‖) (2⁻¹ ^ 250)
def NormalCode : Prop := Cost.Made (2 ^ 22) fun k => ∀ v, Plays v normalBy (int (P + 16)) k 600000000
def LongCode : Prop := Cost.Made (2 ^ 22 + 2 ^ 14) fun k => ∀ t : Fin 257, Plays (num t) (longBy t) ints k 33000000000000

/-! ## Words -/
def cosAt (i : ℕ) : ℤ := fix 1024 (cos (2 * π / 2 ^ (i + 1)))
def sinAt (i : ℕ) : ℤ := fix 1024 (sin (2 * π / 2 ^ (i + 1)))
/-- The bits of the angle, one by one. -/
def turnBy (x y : ℤ) : ℕ → (ℤ × ℤ) × ℕ
  | 0 => ((x, y), 0)
  | i + 1 => let s := turnBy x y i; let q := (s.1.2 * cosAt i - s.1.1 * sinAt i) / 2 ^ 1024
    if 0 ≤ q then (((s.1.1 * cosAt i + s.1.2 * sinAt i) / 2 ^ 1024, q), 2 * s.2 + 1) else (s.1, 2 * s.2)
def wordBy (X Y : ℤ) : Words := let x := X / 2 ^ (P - 1024); let y := Y / 2 ^ (P - 1024)
  (Fin.ofNat _ (expNeg ((x ^ 2 + y ^ 2) / 2 ^ 1409).toNat / 2 ^ 576), Fin.ofNat _ (turnBy x y 64).2)
def wordsBy (Y : Ints 258) (j : Fin 129) : Words := wordBy (Y ⟨2 * j, by omega⟩) (Y ⟨2 * j + 1, by omega⟩)
/-- No integer lies near. -/
def Apart (x : ℝ) : Prop := ∀ n : ℤ, 2⁻¹ ^ 450 ≤ |x - n|
def Robust (y : Normals) : Prop := ∀ j, Apart (2 ^ 64 * (reals y j).1) ∧ Apart (2 ^ 64 * (reals y j).2)
def WordsNear : Prop := ∀ Y y, Robust y → (∀ k, Within (2⁻¹ ^ 800) (Y k) (y k)) → wordsBy Y = words y
def RobustRare : Prop := MeasurableSet {y | Robust y} ∧ ∀ t, long t {y | ¬ Robust y} ≤ 2⁻¹ ^ 438
abbrev pairs : Rep (Fin 129 → Words) := table (both (sized 66) (sized 66))
def WordsCode : Prop := Cost.Made (2 ^ 19) fun k => ∀ E (Y : Ints 258) w, table (int (P + 24)) Y w → Ev E w (wordsBy Y) pairs k (2 ^ 36)

/-! ## The chain of reflections -/
def len (V : Ints 257) : ℤ := (∑ i, V i ^ 2).sqrt
def unitBy (V : Ints 257) : Ints 257 := fun i => V i * 2 ^ P / max 1 (len V)
def towardBy (Z : Ints 257) (u s : ℤ) (G : Ints 257) : Ints 257 :=
  let z := unitBy Z; let d := (∑ i, z i * G i) / 2 ^ P; let p := unitBy fun i => G i - d * z i / 2 ^ P
  fun i => (u * z i + s * p i) / 2 ^ P
def placedBy (t : Fin 257) (G : Ints 258) : Ints 257 := fun i => if t ≤ i then G ⟨i - t, by omega⟩ else 0
def onwardBy (Z : Ints 257) (t : Fin 257) : Ints 257 := fun i => if t ≤ i then Z i else 0
/-- The squares from place `t` on. -/
def squares (a : Ints 257) (t : ℕ) : ℤ := ∑ i : Fin 257, if t ≤ i.val then a i ^ 2 else 0
def aimedBy (a Z : Ints 257) (t : Fin 257) (G : Ints 258) : Ints 258 := if squares a t = 0 then G else
  let g := placedBy t G
  let y := towardBy (onwardBy Z t) ((a t).sign * (a t ^ 2 * 4 ^ P / squares a t).sqrt) (squares a (t + 1) * 4 ^ P / squares a t).sqrt g
  fun k => if h : t.val + k < 257 then len g * y ⟨t + k, h⟩ / 2 ^ P else G k
def clip (x : ℤ) : ℤ := max (-2 ^ (P + 1)) (min x (2 ^ (P + 1)))
def reflectBy (V Z : Ints 257) : Ints 257 :=
  let q := 2 * (∑ i, V i * Z i) * 2 ^ P / max 1 (∑ i, V i ^ 2); fun i => clip (Z i - q * V i / 2 ^ P)
def peeledBy (a Z : Ints 257) (G : Fin 257 → Ints 258) : ℕ → Ints 257
  | 0 => Z
  | n + 1 => let t := Fin.ofNat 257 n; let Z' := peeledBy a Z G n; let Y := aimedBy a Z' t (G t); let y := placedBy t Y
    reflectBy (fun i => y i + if i = t then Spec.sign (fun _ => wordsBy Y) t * len y else 0) Z'
def extendedBy (a Z : Ints 257) (G : Fin 257 → Ints 258) : Rotation.spec.Word := fun t => wordsBy (aimedBy a (peeledBy a Z G t) t (G t))
/-- The first vector, of the norm of `a/2^12`, at the cosine `u` to `k`. -/
def startBy (k a : Ints 257) (u : ℤ) (G : Ints 257) : Ints 257 :=
  let y := towardBy (fun i => k i * 2 ^ P) u (4 ^ P - u ^ 2).sqrt G; fun i => clip ((squares a 0 * 4 ^ P).sqrt * y i / 2 ^ (P + 12))
/-- `g` lies well off the line of `z`. -/
def Off (z g : Vec 257) : Prop := 2⁻¹ ^ 240 ≤ ‖g - ⟪direction z, g⟫ • direction z‖
/-- Integers over `2^12`. -/
def scaled (a : Ints 257) : Vec 257 := WithLp.toLp 2 fun i => a i / 2 ^ 12
def StartNear : Prop := ∀ (k a : Ints 257) (κ : Vec 257) (r u : ℝ) U G g, 0 < r → (∀ i, κ i = k i / r) → κ ≠ 0 → ∑ i, a i ^ 2 ≤ 4101 ^ 2 →
  Within (2⁻¹ ^ P) U u → |u| ≤ 1 - 2⁻¹ ^ 10 → (∀ i, Normal (G i) (g i)) → Off κ g →
  ‖real (startBy k a U G) - ‖scaled a‖ • toward κ u g‖ ≤ 2 ^ 400 * 2⁻¹ ^ P ∧ ‖‖scaled a‖ • toward κ u g‖ = ‖scaled a‖
/-- What the reals must meet. -/
def Steady (a z : Vec 257) (g : Fin 257 → Normals) : Prop := ∀ t : Fin 257, Robust (allAimed a z g t) ∧
  (t ≠ Fin.last 256 → onward (peeled a z g t) t ≠ 0 → Off (onward (peeled a z g t) t) (placed t (g t)))
def ChainNear : Prop := ∀ (a Z : Ints 257) z G g, ∑ i, a i ^ 2 ≤ 4101 ^ 2 → ‖z‖ = ‖scaled a‖ → ‖real Z - z‖ ≤ 2 ^ 400 * 2⁻¹ ^ P →
  (∀ t, (∀ k, Normal (G t k) (g t k)) ∧ 0.49 ≤ ‖placed t (g t)‖) → Steady (scaled a) z g →
  Stays (extended (scaled a) z g) ∨ Stays (extendedBy a Z G) → extendedBy a Z G = extended (scaled a) z g
abbrev small {n : ℕ} : Rep (Ints n) := table (int 32)
def StartCode : Prop := Cost.Made (2 ^ 14) fun m => ∀ E (k a : Ints 257) u G w, both (both small small) (both (int (P + 16)) ints) ((k, a), u, G) w →
  u.natAbs ≤ 2 ^ P → Ev E w (startBy k a u G) ints m (2 ^ 47)
def ChainCode : Prop := Cost.Made (2 ^ 20) fun m => ∀ E (a Z : Ints 257) G w, both (both small ints) (table ints) ((a, Z), G) w →
  Ev (α := Fin 257 → Fin 129 → Words) E w (extendedBy a Z G) (table pairs) m (2 ^ 54)

/-! ## Shifts and cosine -/
section
variable (ρ : Row) (c : Chal) (σ : ℤ) (t : ℕ) (x : Entry)
/-- What the relation asks of an entry before the toss. -/
def Small : Prop := x.Fits ∧ Short x.κ ∧ ∑ i, x.a i ^ 2 ≤ 4101 ^ 2 ∧ 0 ≤ x.room ρ c
def keyOf : Ints 257 := Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint x.κ) c) (x.room ρ c).sqrt
/-- The tilt times both norms, at 640 places. -/
def slope : ℕ := (t * ((∑ i, keyOf ρ c x i ^ 2) * (∑ i, x.a i ^ 2) * 4 ^ 640).sqrt * fix 640 (1 / ρ.scale) / 2 ^ 652).toNat
def coefAt (k : ℕ) : ℕ := (fix 640 ((∫ y, (4 * y) ^ k ∂Qty.bare) / k.factorial)).toNat
/-- The mean of `exp (l y)` by its series. -/
def massBy (l : ℕ) : ℕ := (List.range 512).foldr (fun k s => coefAt k + s * (l / 4) / 2 ^ 640) 0
/-- The slope times the excess, at 640 places. -/
def rise (l : ℕ) (y : (ZMod 32 × ZMod 32) × ℤ) : ℤ := let s := shell (x.j + y.1.1) (x.j' + y.1.2); let u := short y.2
  l * (highEnd s * max u 0 - lowEnd s * max (-u) 0) / 2 ^ 650
/-- `(1 - u²)^127`. -/
def cap (u : ℤ) : ℕ := power127 (2 ^ 640 - (short u ^ 2 / 2 ^ 640).toNat)
def shapeBy (l : ℕ) : PMF ((ZMod 32 × ZMod 32) × ℤ) :=
  let E := massBy l * (fix 640 (2 ^ 19 * exp (-96) / Qty.dens)).toNat / 2 ^ 640
  retry (3 * 2 ^ 26) ((Common.unif _).bind fun j => (evenBy (-2 ^ P) (P + 1)).map (j, ·))
    (fun y => chance (cap y.2 * expNeg (96 * 2 ^ 640 - rise x l y).toNat / 2 ^ 640) E) (0, 0)
/-- The part of the bound that reads no draw. -/
def margin : ℝ := 0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2
def turnedBy : PMF (Option (Twist .spec)) := do
  let l := slope ρ c t x
  let y ← shapeBy x l; let g₀ ← each 257 fun _ => normalBy; let g ← each 257 longBy
  let w : Twist .spec := ⟨extendedBy x.a (startBy (fun i => -σ * keyOf ρ c x i) x.a y.2 g₀) g, ← Common.unif _, y.1.1, y.1.2⟩
  if Stays w.word then keepBy (rise x l y + t * fix 640 (margin ρ σ) - t * utmost ρ c σ x w * fix 700 unit / 2 ^ 60) w else pure none
end
/-- The row, side, tilt and entry of one cheater. -/
structure Cheats (ρ : Row) (c : Chal) (σ : ℤ) (t : ℕ) (x : Entry) : Prop where
  (row : ρ ∈ rows) (fit : Fit c) (side : σ = 1 ∨ σ = -1) (tilt : t ≤ tilt ρ) (small : Small ρ c x)
def MassNear : Prop := ∀ ρ c σ t x, Cheats ρ c σ t x → ∃ m : ℝ, 1 / 2 ≤ m ∧ m ≤ 2 ^ 140 ∧ turnedMass ρ c σ t x = .ofReal (exp (t * margin ρ σ) * m) ∧
  |massBy (slope ρ c t x) / 2 ^ 640 - m| ≤ 2⁻¹ ^ 300 ∧ slope ρ c t x ≤ 2 ^ 642
def ShapeNear : Prop := ∀ ρ c σ t x, Cheats ρ c σ t x → let l := slope ρ c t x
  Shadows (shapeBy x l) (shape.tilted fun y => t * bound ρ c σ x y) (fun b y => b.1 = y.1 ∧ Within (2⁻¹ ^ P) b.2 y.2 ∧ |y.2| ≤ 1 - 2⁻¹ ^ 10 ∧
    |(rise x l b + t * fix 640 (margin ρ σ) : ℤ) / 2 ^ 640 - t * bound ρ c σ x y| ≤ 2⁻¹ ^ 560) (2⁻¹ ^ 250)
/-- The tilt raises no chance by more than `2^140`. -/
def TiltBounded : Prop := ∀ ρ c σ t x, Cheats ρ c σ t x → (shape.tilted fun y => t * bound ρ c σ x y) ≤ (2 ^ 140 : ℝ≥0∞) • shape
/-- The reals rarely miss what the chain asks. -/
def SteadyRare : Prop := ∀ ρ c σ t x, Cheats ρ c σ t x →
  ((shape.tilted fun y => t * bound ρ c σ x y).prod ((stdGaussian (Vec 257)).prod (Measure.pi long)))
    {p | ¬ (Off (padded ρ c σ x) p.2.1 ∧ Steady (dir x) (‖dir x‖ • toward (padded ρ c σ x) p.1.2 p.2.1) p.2.2)} ≤ 2⁻¹ ^ 230
def TurnedNear : Prop := ∀ ρ c σ t x, Cheats ρ c σ t x → Common.excess (turned ρ c σ t x) (turnedBy ρ c σ t x) ≤ 2⁻¹ ^ 229
abbrev shifts : Rep (ZMod 32 × ZMod 32) := both (sized 7) (sized 7)
/-- An entry in range, and a challenge. -/
def entry : Rep Entry := fun x w => both (both small small) shifts ((x.κ, x.a), x.j, x.j') w
abbrev chal : Rep Chal := small
def twist : Rep (Twist .spec) := fun x w => both (both (table pairs) (table (table (sized 28)))) shifts
  ((x.word, x.coins), x.shift, x.shift') w
def MassCode : Prop := Cost.Made (2 ^ 20) fun m => ∀ E (l : ℕ) w, sized 644 l w → l ≤ 2 ^ 642 → Ev E w (massBy l) (sized 800) m (2 ^ 30)
def SlopeCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 14) fun m => ∀ E c (t : ℕ) x w, Fit c → Small ρ c x → t ≤ 100 → both (both chal (sized 8)) entry ((c, t), x) w →
  Ev E w (keyOf ρ c x, slope ρ c t x) (both small (sized 720)) m (2 ^ 32)
def ShapeCode : Prop := Cost.Made (2 ^ 21) fun m => ∀ x (l : ℕ) w, l ≤ 2 ^ 642 → both entry (sized 644) (x, l) w →
  Plays w (shapeBy x l) (fun y u => both shifts (int (P + 16)) y u ∧ y.2.natAbs ≤ 2 ^ P) m 12000000000000000
def RiseCode : Prop := Cost.Made (2 ^ 14) fun m => ∀ E x (l : ℕ) y w, l ≤ 2 ^ 642 → y.2.natAbs ≤ 2 ^ P →
  both (both entry (sized 644)) (both shifts (int (P + 16))) ((x, l), y) w → Ev E w (rise x l y) (int 660) m (2 ^ 22)

/-! ## The programs of the specification -/
def VectorCode : Prop := Cost.Made (2 ^ 13) fun m => ∀ E (ω : Fin 129 → Words) (t : Fin 257) w, pairs ω w →
  Ev E (.pair w (num t)) (vector t ω) (table (int 48)) m (2 ^ 32)
def StaysCode : Prop := Cost.Made (2 ^ 14) fun m => ∀ E (ω : Fin 257 → Fin 129 → Words) w, table pairs ω w → Ev E w (Stays ω) (sized 2) m (2 ^ 42)
def SignCode : Prop := Cost.Made (2 ^ 13) fun m => ∀ E (ω : Fin 129 → Words) (t : Fin 257) w, pairs ω w →
  Ev E (.pair w (num t)) (Spec.sign (fun _ => ω) t) (int 6) m (2 ^ 26)
def KeptCode : Prop := Cost.Made (2 ^ 14) fun m => ∀ E (ω : Fin 129 → Words) (t : Fin 257) w, pairs ω w →
  Ev E (.pair w (num t)) ((257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t ω i ^ 2) (sized 2) m (2 ^ 33)
/-- On (challenge, entry, twist): the test of range, and the least and the largest score. -/
def ScoreCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 16) fun m => ∀ E c x (ω : Twist .spec) w, Fit c → Small ρ c x → both (both chal entry) twist ((c, x), ω) w →
  Ev E w (x.InRange ρ ω c, utmost ρ c 1 x ω, utmost ρ c (-1) x ω) (both (sized 2) (both (int 2400) (int 2400))) m (2 ^ 46)
def TurnedCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 24) fun m => ∀ c (σ : ℤ) (t : ℕ) x w, Cheats ρ c σ t x →
  both (both chal (both (int 6) (sized 8))) entry ((c, σ, t), x) w → Plays w (turnedBy ρ c σ t x) (maybe twist) m 45000000000000000

/-! ## A plain twist -/
def keptBy (t : Fin 257) : PMF (Fin 129 → Words) :=
  retry 200 (each 129 fun _ => retry 8 (Common.unif Words) (fun x => pure (decide (2 ^ 28 ≤ x.1.val))) 0)
    (fun w => pure (decide ((257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, vector t w i ^ 2))) 0
def twistBy : PMF (Twist .spec) := do pure ⟨← each 257 keptBy, ← Common.unif _, ← Common.unif _, ← Common.unif _⟩
def TwistNear : Prop := Common.excess Rotation.spec.twist twistBy ≤ 2⁻¹ ^ 240
def TwistCode : Prop := Cost.Made (2 ^ 16) fun m => ∀ v, Plays v twistBy twist m (2 ^ 50)

/-! ## Scores -/
section
variable (ρ : Row)
def ditherBy (θ : ℤ) : PMF ℤ := let u := (θ - 2 ^ 611) * fix 640 (1 / unit) / 2 ^ 640
  retry (2 ^ 13) (evenBy (u / 2 ^ 640 - 2 ^ 30) 31)
    (fun n => coin ((n * 2 ^ 640 - u) ^ 2 * fix 700 (unit ^ 2 / (2 * (2⁻¹ ^ 28 + unit ^ 2 / 12))) / 2 ^ 1340)) 0
def leaningBy (s : ℤ) : PMF (Option ℤ) := do
  let g ← normalBy; let θ := (2 * s - 1) * fix 640 (ρ.B ^ 2 / 2) + fix 640 ρ.B * short g / 2 ^ 640
  let n ← ditherBy θ; keepBy (|s| * fix 640 0.0012 - s * (n * fix 700 unit / 2 ^ 60 - θ)) n
/-- The radius, at 640 places, lies beyond the ends. -/
def Beyond (r : ℤ) : Prop := r < fix 640 (endAt 0) ∨ fix 640 (endAt 63) ≤ r
/-- The density of the radius over its largest value. -/
def height (r : ℤ) : ℕ := Cost.Leak.squared 8 (min (r.toNat * expNeg (r ^ 2 / 2 ^ 649).toNat / 2 ^ 640 * (fix 640 (exp (1 / 2) / 16)).toNat / 2 ^ 640) (2 ^ 640))
def radiusBy (far : Bool) : PMF ℤ := retry (3 * 2 ^ 22) (evenBy 0 646) (fun r => if far ∧ ¬ Beyond r then pure false else chance (height r)
  (fix 640 (2 ^ 10 * (if far then 2⁻¹ ^ 77 else 1) * (∫ r in Set.Ioi 0, chiDensity 257 r) / (16 * exp (-1 / 2)) ^ 256)).toNat) 0
/-- One coordinate of a uniform direction, at `P` places. -/
def cosBy : PMF ℤ := retry (2 ^ 12) (evenBy (-2 ^ P) (P + 1)) (fun u => chance (cap u) (2 ^ 640)) 0
def freeBy (far : Bool) : PMF (ℤ × Bool) := do
  let r ← radiusBy far; let u ← cosBy
  (·, decide (Beyond r)) <$> ditherBy (-(r * fix 640 ρ.B * short u / 2 ^ 1280) - fix 640 (ρ.B ^ 2 / 2))
def outsideBy (h : ℕ) : PMF (Option ℤ) := do
  let i ← interval 0 (h - 1)
  let n ← each h fun j => freeBy ρ (decide ((j : ℤ) = i))
  pure (if ∀ j : Fin h, (j : ℤ) < i → ¬ (n j).2 then some (∑ j, (n j).1) else none)
def scoresBy (h : ℕ) (j : Fin 3) : PMF (Option ℤ) :=
  if j = 2 then outsideBy ρ h else (allBy h fun _ => leaningBy ρ (if j = 0 then tilt ρ else -tilt ρ)).map (Option.map (∑ i, · i))
end
def DitherNear : Prop := ∀ (θ' : ℤ) (θ : ℝ), |θ| ≤ 2 ^ 10 → |θ' / 2 ^ 640 - θ| ≤ 2⁻¹ ^ 560 → Common.excess (dithered θ) (ditherBy θ') ≤ 2⁻¹ ^ 250
def LeaningNear : Prop := ∀ ρ ∈ rows, ∀ s : ℤ, |s| ≤ 100 → Common.excess (leaning ρ s) (leaningBy ρ s) ≤ 2⁻¹ ^ 248
def RadiusNear : Prop := ∀ far, Shadows (radiusBy far) (if far then (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] else chiLaw 257)
  (fun b r => |b / 2 ^ 640 - r| ≤ 2⁻¹ ^ 640 ∧ |r| ≤ 64 ∧ (Beyond b ↔ r ∉ Set.Ico (endAt 0) (endAt 63))) (2⁻¹ ^ 250)
def CosNear : Prop := Shadows cosBy (projLaw 256 1) (fun b u => Within (2⁻¹ ^ P) b u ∧ |u| ≤ 1) (2⁻¹ ^ 250)
def FreeNear : Prop := ∀ ρ ∈ rows, ∀ far, Common.excess
  (freeScore ρ (if far then (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] else chiLaw 257)) (freeBy ρ far) ≤ 2⁻¹ ^ 248
def ScoresNear : Prop := ∀ ρ ∈ rows, ∀ h ≤ 7, ∀ j, Common.excess (proposal ρ h j).scores (scoresBy ρ h j) ≤ 2⁻¹ ^ 240
def DitherCode : Prop := Cost.Made (2 ^ 14) fun m => ∀ (θ : ℤ) w, int 680 θ w → Plays w (ditherBy θ) (int 90) m (2 ^ 39)
def LeaningCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 22 + 2 ^ 15) fun m => ∀ (s : ℤ) w, |s| ≤ 100 → int 12 s w → Plays w (leaningBy ρ s) (maybe (int 90)) m (2 ^ 40)
def FreeCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 16) fun m => ∀ far : Bool, Plays (code far) (freeBy ρ far) (both (int 90) (sized 2)) m (2 ^ 50)
def ScoresCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 22 + 2 ^ 18) fun m => ∀ h ≤ 7, ∀ j : Fin 3,
  Plays (.pair (num h) (num j)) (scoresBy ρ h j) (maybe (int 96)) m (2 ^ 53)

/-! ## The point and the part -/
section
variable (ρ : Row)
def side (j : Fin 3) : ℤ := if j = 1 then -1 else 1
def lift (j : Fin 3) : ℕ := if j = 2 then 0 else tilt ρ
/-- The logarithm of the mass of a point in units, short of a constant. -/
def level (j : Fin 3) (y : ℤ × Fin 128) : ℤ := side j * lift ρ j * point y - y.1 * (3 * 2 ^ 37)
def pointBy (j : Fin 3) : PMF (ℤ × Fin 128) :=
  let first : ℤ := ![-32, (ρ.chain : ℤ), 0] j; let best : ℤ × Fin 128 := ![((-1 : ℤ), (127 : Fin 128)), ((ρ.chain : ℤ), 0), (0, 0)] j
  retry (2 ^ 20) ((evenBy first 5).bind fun K => (Common.unif _).map (K, ·))
    (fun y => if j = 2 ∧ ρ.chain ≤ y.1 then pure false else coin ((level ρ j best - level ρ j y) * fix 700 unit / 2 ^ 60)) best
/-- The part of a mass that reads the row and the number of honest signers alone, at 4096 places. -/
def share (h : ℕ) (j : Fin 3) : ℕ := let Q := proposal ρ h j
  min (2 ^ 4096) ⌊2 ^ 4096 * (((∑' y, pointMass Q.I (Q.σ * Q.t) y) * Q.scoresMass).toReal *
    exp (-(Q.σ * Q.t * (Q.edge ρ * unit))) * exp (Q.t * margin ρ Q.σ) ^ (ρ.T - h))⌋₊
/-- Picks a part, where `m` is the product of the cheaters' means. -/
def partBy (h m : ℕ) : PMF (Fin 3) :=
  let a := share ρ h 0 * m; let b := share ρ h 1 * m; let d := share ρ h 2 * 2 ^ (640 * (ρ.T - h))
  (Common.unif (Fin (a + b + d - 1 + 1))).map fun r => if r.val < a then 0 else if r.val < a + b then 1 else 2
variable {ρ} (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) (h : ℕ)
def means : ℕ := ∏ l, if l ∈ C then (e l).elim 1 fun x => massBy (slope ρ c (tilt ρ) x) else 1
def drawBy (j : Fin 3) : OptionT PMF (Drawn ρ) := do
  let y ← OptionT.lift (pointBy ρ j)
  let n ← OptionT.mk (scoresBy ρ h j)
  let ω ← OptionT.mk (allBy ρ.N fun l => if l ∈ C then (e l).elim (pure none) (turnedBy ρ c (side j) (lift ρ j)) else some <$> twistBy)
  let v := point y + n
  let gap := side j * (v - (proposal ρ h j).edge ρ) + if side j = 1 then most C e ω c else -least C e ω c
  if Provable C e ω c ∧ 0 ≤ gap then OptionT.mk (keepBy (lift ρ j * gap * fix 700 unit / 2 ^ 60) (ω, v)) else OptionT.mk (pure none)
/-- **The round.** -/
def roundBy : PMF (Option (Drawn ρ)) :=
  if ∀ l ∈ C, ∃ x ∈ e l, Small ρ c x then do (drawBy C e c h (← partBy ρ h (means C e c))).run else pure none
end
/-- The inputs that can occur. -/
structure Occurs {ρ : Row} (C : Finset (Party ρ)) (c : Chal) (h : ℕ) : Prop where
  (row : ρ ∈ rows) (one : 1 ≤ h) (most : h ≤ ρ.m) (sum : h + #C = ρ.T) (fit : Fit c)
def PointNear : Prop := ∀ ρ ∈ rows, ∀ h j, let Q := proposal ρ h j; Common.excess (weighted (pointMass Q.I (Q.σ * Q.t))) (pointBy ρ j) ≤ 2⁻¹ ^ 250
def PartNear : Prop := ∀ ρ (C : Finset (Party ρ)) e c h, Occurs C c h → (∀ l ∈ C, ∃ x ∈ e l, Small ρ c x) →
  Common.excess (weighted fun j => (proposal ρ h j).mass C e c) (partBy ρ h (means C e c)) ≤ 2⁻¹ ^ 250
def RoundNear : Prop := ∀ ρ (C : Finset (Party ρ)) e c h, Occurs C c h → Common.excess (oneRound C e c h) (roundBy C e c h) ≤ 2⁻¹ ^ 220
def PointCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 16) fun m => ∀ j : Fin 3, Plays (num j) ((pointBy ρ j).map point) (int 60) m (2 ^ 46)
def PartCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 18) fun m => ∀ h ≤ 7, ∀ (k : ℕ) w, sized 16001 k w → Plays (.pair (num h) w) (partBy ρ h k) (sized 3) m (2 ^ 30)
def RoundCode : Prop := ∀ ρ ∈ rows, Cost.Made (2 ^ 25 - 2 ^ 10) fun m => ∀ (C : Finset (Party ρ)) e c h, Occurs C c h →
  Plays (input C e c h) (roundBy C e c h) (fun x w => w = code x) m (2 ^ 60 - 2 ^ 20 + 2 ^ 18 * (input C e c h).size)

end Glaze.Game.Line
