import Cost.Statement.Leak
import Cost.Proof.Short.Cas
import Cost.Proof.Short.Sampler
import ShortLived.Proof.Draw.Near
/-! # The leak machine on whole numbers: the algorithm -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Cost.Short (cas rev hat unhat)
open ShortLived.Draw (norm2)
variable {n : ℕ}

/-! ## Draws from computed weights, at 640 binary places -/
/-- The terms of the series at `y/2^640`: the last term and the sums of the even and the odd ones. -/
def series (y : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (2 ^ 640, 2 ^ 640, 0)
  | i + 1 => let s := series y i; let t := s.1 * y / 2 ^ 640 / (i + 1); (t, if i % 2 = 0 then s.2.1 else s.2.1 + t, if i % 2 = 0 then s.2.2 + t else s.2.2)
def squared : ℕ → ℕ → ℕ | 0, e => e | i + 1, e => let f := squared i e; f * f / 2 ^ 640
/-- About `2^640 exp(-x/2^640)`, for `x ≤ 2^650`. -/
def expNeg (x : ℕ) : ℕ := let s := series (min x (2 ^ 650) / 2 ^ 16) 64; squared 16 (min (s.2.1 - s.2.2) (2 ^ 640))
/-- The weights of the Gaussian with variance `a/d` at `-T, .., T`. -/
def base (a d T : ℕ) : List ℕ := (List.range (2 * T + 1)).map fun i => expNeg ((i - T + (T - i)) ^ 2 * d * 2 ^ 639 / a)
/-- The weights of a list, with the last one kept and each earlier one times a further factor `F/2^640`. It also gives the next factor. -/
def tilted (F : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 2 ^ 640)
  | w :: l => let r := tilted F l; (w * r.2 / 2 ^ 640 :: r.1, r.2 * F / 2 ^ 640)
/-- The place at which the running sum passes `r`. -/
def place : List ℕ → ℕ → ℕ | [], _ => 0 | w :: l, r => if r < w then 0 else place l (r - w) + 1
def pick (l : List ℕ) : PMF ℕ := (unif (Fin (l.sum - 1 + 1))).map fun r : Fin (l.sum - 1 + 1) => place l r.val
/-- The weights `l` of a Gaussian with variance `a/d`, moved to the centre `u/2^512` with `0 ≤ u < 2^512`. -/
def moved (a d : ℕ) (l : List ℕ) (u : ℕ) : List ℕ := (tilted (expNeg (u * d * 2 ^ 128 / a)) l).1
/-- A draw from the Gaussian with variance `a/d` around `x/2^512`, from its weights `l` on `-T, .., T`. -/
def drawAt (a d T : ℕ) (l : List ℕ) (x : ℤ) : PMF ℤ := (pick (moved a d l (x % 2 ^ 512).toNat)).map fun i : ℕ => (i : ℤ) - T + x / 2 ^ 512
/-- The sums of the weights along each class modulo 9, up to each place. -/
def running (l : List ℕ) : List ℕ := l.foldl (fun s w => s ++ [w + s.getD (s.length - 9) 0 * (if 9 ≤ s.length then 1 else 0)]) []
/-- The first place whose mark passes `r`. -/
def firstAbove (l : List ℕ) (r : ℕ) : ℕ := l.findIdx (r < ·)
/-- The marks of the distribution function of `rest`: each running sum over the whole sum of its class. -/
def marks (l : List ℕ) : List ℕ := let s := running l
  (List.range l.length).map fun i => s.getD i 0 * 2 ^ 640 / max 1 (s.getD (l.length - 1 - (l.length - 1 - i) % 9) 0)
/-- A draw from `rest`. -/
def restAt' (a d T : ℕ) (l : List ℕ) (x : ℤ) : PMF ℤ := (unif (Fin (2 ^ 640))).map fun r : Fin (2 ^ 640) =>
  (firstAbove (marks (moved a d l (x % 2 ^ 512).toNat)) r.val : ℤ) + 4 - T + x / 2 ^ 512
/-- The window for the variance `a/d`. -/
def window (a d : ℕ) : ℕ := 28 * (Nat.sqrt (a / d) + 1) + 2
def centred (T : ℕ) (l : List ℕ) : PMF ℤ := (pick l).map fun i : ℕ => (i : ℤ) - T
/-- The weights of the steps of a ladder, of width 24. -/
def rung : List ℕ := base 576 1 (window 576 1)
def climb (p : PMF ℤ) : ℕ → PMF ℤ | 0 => p | j + 1 => do let x ← climb p j; let y ← centred (window 576 1) rung; pure (4 * x + y)
/-- The variance at the foot of a ladder of `J` steps that ends at the variance `a/d`. -/
def foot (a d J : ℕ) : ℕ × ℕ := (5 * a - 192 * (16 ^ J - 1) * d, 5 * 16 ^ J * d)
/-- A draw from the Gaussian with variance `a/d` around 0, by a ladder of `J` steps. -/
def ladder (a d J : ℕ) : PMF ℤ := let f := foot a d J; let T := window f.1 f.2; climb (centred T (base f.1 f.2 T)) J
/-- Cells of the grid with 512 places, for the variances `a₁/d₁` and `a₂/d₂`. -/
def cellsBy (a₁ d₁ a₂ d₂ : ℕ) : PMF Pair := indep₂ (fun _ => ladder (a₁ * 4 ^ 512) d₁ 254) fun _ => ladder (a₂ * 4 ^ 512) d₂ 254

/-! ## The walk in the basis of the roots, at 768 binary places -/
def casInt (t : Fin 512) : ℤ := ⌊2 ^ 768 * cas t⌋
def entry (k j : Fin 256) : ℤ := casInt ⟨k * (2 * j + 1) % 512, Nat.mod_lt _ (by decide)⟩
def forth (z : Fin 256 → ℤ) (j : Fin 256) : ℤ := ∑ k, z k * entry k j
def home (z : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ j, z j * entry k j
/-- One polynomial of a vector, and a vector from its polynomials. -/
def poly (x : Vec n ℤ) (i : Fin n) : Fin 256 → ℤ := fun k => x (finProdFinEquiv (i, k))
def flat (f : Fin n → Fin 256 → ℤ) : Vec n ℤ := fun i => f i.divNat i.modNat
def clip (x : ℤ) : ℤ := max (-2 ^ 848) (min x (2 ^ 848))
/-- One part of the state: the copy in the basis, and the precision at each root. -/
abbrev Part (n : ℕ) := Vec n ℤ × (Fin 256 → ℕ)
/-- What a call gives at each root: twice the real and the imaginary part of `c(ζ)`, and `|c(ζ)|²`. -/
def re (c : Fin 256 → ℤ) (j : Fin 256) : ℤ := forth c j + forth c (rev j)
def im (c : Fin 256 → ℤ) (j : Fin 256) : ℤ := forth c j - forth c (rev j)
def load (c : Fin 256 → ℤ) (j : Fin 256) : ℕ := ((re c j ^ 2 + im c j ^ 2) / 2 ^ 770).toNat
section
variable (c : Fin 256 → ℤ) (w : ℕ) (s : Part n) (g : Vec n ℤ)
/-- The precision at root `j`, at least `2^741`. In `root` and `next`, `w/25` is the variance of the noise. -/
def held (j : Fin 256) : ℕ := max (s.2 j) (2 ^ 741)
def root (j : Fin 256) : ℕ := Nat.sqrt ((w * 2 ^ 768 / 25 - load c j * 2 ^ 768 / held s j) * 2 ^ 768)
def quot (i : Fin n) (j : Fin 256) : ℤ := poly s.1 i j * 2 ^ 768 / held s j
def noise (i : Fin n) (j : Fin 256) : ℤ := forth (poly g i) j / 2 ^ 516
/-- The centre of the hint, at 512 places. -/
def centre : Vec n ℤ := flat fun i k => home (fun j =>
  (re c j * quot s i j + im c j * quot s i (rev j)) / 2 ^ 769 + root c w s j * noise g i j / 2 ^ 768) k / 2 ^ 1028
def next : Part n := (flat fun i j => clip (poly s.1 i j -
  (load c j * quot s i j + root c w s j * ((re c j * noise g i j - im c j * noise g i (rev j)) / 2 ^ 769)) * 25 / (max w 1 * 2 ^ 768 : ℕ)),
  fun j => s.2 j - load c j * 25 / max w 1)
end
abbrev Mem := Part 5 × Part 6
/-- 25 times the variance that one nonce of the row keeps. -/
def kept (T : ℕ) : ℕ × ℕ := (4096 * norm2 (Rows.entry T).y1 - 100, 4096 * norm2 (Rows.entry T).y2 - 100)
def after (x : Ask) (s : Mem) (g : Pair) : Mem := (next x.c (x.k * (kept x.T).1) s.1 g.1, next x.c (x.k * (kept x.T).2) s.2 g.2)
def centres (x : Ask) (s : Mem) (g : Pair) : Pair := (centre x.c (x.k * (kept x.T).1) s.1 g.1, centre x.c (x.k * (kept x.T).2) s.2 g.2)
/-- Independent draws around the entries of `u`. -/
def aroundBy (a₁ d₁ a₂ d₂ : ℕ) (u : Pair) : PMF Pair :=
  indep₂ (fun i => drawAt a₁ d₁ (window a₁ d₁) (base a₁ d₁ (window a₁ d₁)) (u.1 i)) fun i => drawAt a₂ d₂ (window a₂ d₂) (base a₂ d₂ (window a₂ d₂)) (u.2 i)
/-- **A hint.** -/
def hintBy (x : Ask) (s : Mem) : PMF (Option Pair × Mem) := do
  let g ← cellsBy 1 1 1 1; let z ← aroundBy (4 * max x.k 1) 1 (4 * max x.k 1) 1 (centres x s g); pure (some z, after x s g)
/-- The fraction of `x/2^512`, times `2^512`. -/
def frac (x : ℤ) : ℤ := x - 2 ^ 512 * ((x + 2 ^ 511) / 2 ^ 512)
/-- The first state of a part with the variance `a/d` left of `4096 m/25`. -/
def opened (a d m : ℕ) (j g : Vec n ℤ) : Part n :=
  (flat fun i r => clip (forth (fun k => poly j i k * 2 ^ 512 - frac (poly g i k)) r * d / (a * 2 ^ 516 : ℕ)),
    fun _ => 2 ^ 768 * (4096 * m * d - 25 * a) / (4096 * m * a))
/-- The square of the second width that is left, as a fraction. -/
def left (large : Bool) : ℕ × ℕ := if large then (36, 1) else (225, 4)
def begun (large : Bool) (j g : Pair) : Mem := (opened 625 1 50 j.1 g.1, opened (left large).1 (left large).2 10 j.2 g.2)
/-- **The start.** -/
def startBy (large : Bool) : PMF (Pair × Mem) := do
  let a := (left large).1; let d := (left large).2
  let g ← cellsBy 625 1 a d
  let ν ← indep₂ (fun i => restAt' 625 1 (window 625 1) (base 625 1 (window 625 1)) (-frac (g.1 i)))
    fun i => restAt' a d (window a d) (base a d (window a d)) (-frac (g.2 i))
  let j ← aroundBy (4096 * 50 - 25 * 625) 25 (4096 * 10 * d - 25 * a) (25 * d) (fun i => frac (g.1 i), fun i => frac (g.2 i))
  pure (ν + j, begun large j g)
/-- The solver. -/
def solver (large : Bool) (D : Hinted Prop) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let x ← sample (startBy large)
  beside hintBy (D a.2 (b + image a.2 x.1)) x.2

/-! ## The simulator's Gaussians -/
/-- A draw from the Gaussian of width `64/5 √m`, for `10 ≤ m ≤ 2^30`. -/
def gaussBy (m : ℕ) : PMF ℤ := ladder (4096 * m) 25 ((m.size - 1) / 4)
def gaussPair (m₁ m₂ : ℕ) : PMF Pair := indep₂ (fun _ => gaussBy m₁) fun _ => gaussBy m₂

/-! ## The grid -/
/-- The vector that a state holds. -/
def stored (s : Mem) : Copy := WithLp.toLp 2 (Sum.elim (fun i => unhat (fun j => (poly s.1.1 i.divNat j : ℝ) / 2 ^ 768) i.modNat)
  fun i => unhat (fun j => (poly s.2.1 i.divNat j : ℝ) / 2 ^ 768) i.modNat)
/-- The state after the draws `l` and the calls `xs`, the newest first. -/
def replay (large : Bool) : List Pair → List Ask → Mem
  | g :: l, x :: xs => after x (replay large l xs) g
  | l, _ => begun large (l.getD 0 0) (l.getD 1 0)
/-- The grid that stores what the program stores, wherever this is right to 531 places. Its draws are exact. -/
def grid (large : Bool) : Grid := ⟨512, fun _ _ => cutTo 512,
  fun l xs _ V => if ∀ i, |stored (replay large l xs) i - V i| ≤ 1 / 2 ^ 531 then stored (replay large l xs) else V, id⟩
end Cost.Leak
