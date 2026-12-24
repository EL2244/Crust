import Mathlib
/-! # The check of a table, in fixed point: the envelopes of the tails -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Nat (add mul sub div succ shiftRight shiftLeft ble beq land pow)

/-- Evaluates `x` before it is used. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun n _ => k (succ n)) x
def forceL {α : Type} (l : List ℕ) : (List ℕ → α) → α := l.rec (fun k => k []) fun a _ ih k => force a fun a => ih fun l => k (a :: l)
/-- The scales of ratios and of masses. -/
def S : ℕ := 18446744073709551616
def S1 : ℕ := 79228162514264337593543950336
def sumL (l : List ℕ) : ℕ → ℕ := l.rec (fun s => s) fun a _ ih s => force (add s a) ih
def maxN (a b : ℕ) : ℕ := cond (ble a b) b a
def minN (a b : ℕ) : ℕ := cond (ble a b) a b
def newton (n k : ℕ) : ℕ → ℕ := k.rec (fun x => x) fun _ ih x => force (div (add x (div n x)) 2) ih
def sqrtHi (n : ℕ) : ℕ := force n fun n => force (newton n 12 (2 ^ (n.log2 / 2 + 1)) + 1) fun x => cond (ble n (x * x)) x (n + 1)
def sqrtLo (n : ℕ) : ℕ := force n fun n => force (newton n 12 (2 ^ (n.log2 / 2 + 1)) - 1) fun x => cond (ble (x * x) n) x 0
def binom (g r : ℕ) : ℕ := g.descFactorial r / r.factorial

/-! ## Sums of products, by one product of packed lists -/
def pairs (w : ℕ) (l : List ℕ) : List ℕ × (ℕ → List ℕ) :=
  l.rec ([], fun a => [a]) fun c _ ih => (ih.2 c, fun a => force (add a (shiftLeft c w)) fun x => x :: ih.1)
/-- The number with the entries as digits of `w` bits, the first one lowest, for lists of up to `2^n` entries. -/
def pack (n : ℕ) : ℕ → List ℕ → ℕ := n.rec (fun _ l => l.headD 0) fun _ ih w l => force (mul 2 w) fun w' => ih w' (pairs w l).1
def mask : ℕ := 6277101735386680763835789423207666416102355444464034512895
def digit (P i : ℕ) : ℕ := land (shiftRight P (mul 192 i)) mask
def digits (n : ℕ) : ℕ → List ℕ := n.rec (fun _ => []) fun _ ih P => force (land P mask) fun d => force (shiftRight P 192) fun P' => d :: ih P'
/-- Digit `n` is `∑ⱼ a (n + j) b j`. -/
def corr (a b : List ℕ) : ℕ := shiftRight (mul (pack 12 192 a) (pack 12 192 b.reverse)) (192 * (b.length - 1))

/-! ## Exponentials -/
/-- Horner's rule for `s e^(a/d)`, from the value `x` at the order `n`, with `u` added at each step. -/
def expRun (s a d u n : ℕ) : ℕ → ℕ := n.rec (fun x => x) fun k ih x => force (add (add s u) (div (mul x a) (mul d (succ k)))) ih
def expLo (s a d : ℕ) : ℕ := expRun s a d 0 24 0
def expHi (s a d : ℕ) : ℕ := expRun s a d 1 24 (2 * s)
def negLo (s a d : ℕ) : ℕ := s * s / expHi s a d
def negHi (s a d : ℕ) : ℕ := s * s / expLo s a d + 1
/-- `n` terms of `e, e d, e d² q, ⋯` on the scale `2^w`, with `u` added at each step. -/
def chain (w u q n : ℕ) : ℕ → ℕ → List ℕ := n.rec (fun _ _ => []) fun _ ih e d =>
  force (add (shiftRight (mul e d) w) u) fun e' => force (add (shiftRight (mul d q) w) u) fun d' => e :: ih e' d'
/-- `n` terms of `e, e d, e d², ⋯` on the scale `S`. -/
def geo (u d n : ℕ) : ℕ → List ℕ := n.rec (fun _ => []) fun _ ih e => force (add (shiftRight (mul e d) 64) u) fun e' => e :: ih e'

/-! ## Masses of cells, for `λ = a/d` -/
/-- A term of the series of `2³²⁰ λ^(2 i) ∫ τ^(2 i) e^(-λ τ²) dτ / (2 i)!` over `|τ| ≤ 1/2`. -/
def coefTerm (a d i l : ℕ) : ℕ := 2 ^ 320 * a ^ (2 * i + l) / (d ^ (2 * i + l) * (l.factorial * 4 ^ (i + l) * (2 * i + 2 * l + 1) * (2 * i).factorial))
def coef (a d i : ℕ) : ℕ := coefTerm a d i 0 + coefTerm a d i 2 + coefTerm a d i 4 - (coefTerm a d i 1 + coefTerm a d i 3 + coefTerm a d i 5 + 3)
def hornerN (t : ℕ) (l : List ℕ) : ℕ := l.rec 0 fun b _ ih => add b (mul t ih)
def lowFrom (β l : List ℕ) : ℕ → List ℕ := l.rec (fun _ => []) fun e _ ih k => force (mul k k) fun t =>
  force (shiftRight (mul e (hornerN t β)) 320) fun x => force (add k 2) fun k' => x :: ih k'
/-- Lower bounds on `S1 ∫_k^(k+1) e^(-λ x²) dx`. -/
def lowMass (a d K : ℕ) : List ℕ := forceL ((List.range 9).map (coef a d)) fun β => force (negLo S1 (2 * a) d) fun q =>
  force (negLo S1 a (4 * d)) fun e => lowFrom β (chain 96 0 q K e q) 1
/-- An upper bound on `S1 √(π/λ)`. -/
def total (a d : ℕ) : ℕ := sqrtHi (S1 ^ 2 * 314159265358979323847 * d / (10 ^ 20 * a) + 1)
def padded (tab : List ℕ) (K : ℕ) : List ℕ := List.replicate K (tab.getD 0 0) ++ tab ++ List.replicate K 0
/-- The sums of entries times masses from the point `-10` on, the sum of all masses and its upper bound. -/
def smoothed {α : Type} (tab : List ℕ) (a d K : ℕ) (k : ℕ → ℕ → ℕ → α) : α :=
  forceL (lowMass a d K) fun μ => force (2 * sumL μ 0) fun Z => force (total a d) fun τ =>
    force (corr (padded tab K).tail (μ.reverse ++ μ)) fun C => k C Z τ
/-- Bounds on `S1 p`. -/
def rate (m : ℕ) (tab : List ℕ) : ℕ × ℕ := smoothed tab 1 (2 * m ^ 2) (10 * m) fun C Z τ => force (digit C (10 * m)) fun c =>
  (c * S1 / (2 ^ 63 * τ), (c + 2 ^ 63 * (τ - Z)) * S1 / (2 ^ 63 * τ) + 1)
def variationN : List ℕ → ℕ
  | a :: c :: l => (a - c) + (c - a) + variationN (c :: l)
  | _ => 0

/-- What the check reads of a row, with bounds on `S1 p` and on the total variation of the table. -/
structure Base where (V bnd m : ℕ) (tab : List ℕ) (plo phi var : ℕ)
variable (b : Base)

/-! ## Envelopes -/
/-- A lower and an upper bound on a ratio, and the term for the fourth derivative. -/
structure Edge where (lo hi err : ℕ)
def ratios (miss dlo dhi e0 : ℕ) (l : List ℕ) : List ℕ → List ℕ → List Edge := l.rec (fun _ _ => []) fun c _ ih gs hs =>
  gs.casesOn [] fun g gs => hs.casesOn [] fun h hs => force (div (mul (mul g c) S1) dlo) fun lo =>
    force (succ (div (mul (mul h (add c miss)) S1) dhi)) fun hi => force (succ (shiftRight (mul h e0) 64)) fun e => ⟨lo, hi, e⟩ :: ih gs hs
/-- Bounds on the deviation on the `t` last of `n` parts of a cell, from `n` times the values of the two chords. -/
def parts (n up dn h1 h2 l1 l2 : ℕ) (rest : List ℕ) (t : ℕ) : ℕ → ℕ → List ℕ := t.rec (fun _ _ => rest) fun _ ih hi lo =>
  force (sub (add hi h2) h1) fun hi' => force (sub (add lo l2) l1) fun lo' =>
    force (maxN (sub (add (div (maxN hi hi') n) up) S) (sub (add S dn) (div (minN lo lo') n))) fun u => u :: ih hi' lo'
def cellsOf (n : ℕ) (l : List Edge) : Edge → Edge → Edge → List ℕ := l.rec (fun _ _ _ => []) fun w _ ih x y z =>
  force (add (div (maxN (sub (add (mul 2 y.hi) w.err) (add x.lo z.lo)) (sub (add (mul 2 z.hi) w.err) (add y.lo w.lo))) 8) 2) fun up =>
  force (add (div (maxN (sub (add (add x.hi z.hi) w.err) (mul 2 y.lo)) (sub (add (add y.hi w.hi) w.err) (mul 2 z.lo))) 8) 1) fun dn =>
  force (mul y.hi n) fun hi => force (mul y.lo n) fun lo => parts n up dn y.hi z.hi y.lo z.lo (ih y z w) n hi lo
def cellsFrom (n : ℕ) : List Edge → List ℕ
  | x :: y :: z :: l => cellsOf n l x y z
  | _ => []
/-- Bounds on `S e^(B u + B² r/(2 g))` at the points `u = i/Φ - 10`. -/
def growLo (g r Φ : ℕ) : List ℕ := force (expLo S b.bnd (10 ^ 4 * Φ)) fun d =>
  force (negLo S (2 * 10 ^ 5 * g * b.bnd - b.bnd ^ 2 * r) (2 * 10 ^ 8 * g)) (geo 0 d (20 * Φ + 1))
def growHi (g r Φ : ℕ) : List ℕ := force (expHi S b.bnd (10 ^ 4 * Φ)) fun d =>
  force (negHi S (2 * 10 ^ 5 * g * b.bnd - b.bnd ^ 2 * r) (2 * 10 ^ 8 * g)) (geo 1 d (20 * Φ + 1))
/-- Bounds on the smoothed deviation for `r < g`, on `n` parts of each cell from the second cell on. -/
def smoothParts (g r n : ℕ) : List ℕ := force (2 * b.m ^ 2 * (g - r)) fun d => force (sqrtLo (49 * b.m ^ 2 * (g - r) / g) + 1) fun K =>
  smoothed b.tab g d K fun C Z τ =>
    force (2 ^ 63 * (τ - Z)) fun miss => force (2 ^ 63 * τ * b.phi) fun dlo => force (2 ^ 63 * τ * b.plo) fun dhi =>
    force (S * S1 * 5 * (2 ^ 63 * (g - r) ^ 2 + 70000 * b.var * g ^ 2) / (b.plo * 10 ^ 5 * 2 ^ 63 * (g - r) ^ 2 * b.m ^ 4 * 24) + 1) fun e0 =>
    cellsFrom n (ratios miss dlo dhi e0 (digits (20 * b.m + 1) C) (growLo b g r b.m) (growHi b g r b.m))
def rawFrom (dlo dhi : ℕ) (l : List ℕ) : List ℕ → List ℕ → List ℕ := l.rec (fun _ _ => []) fun a _ ih gs hs =>
  gs.casesOn [] fun g gs => hs.casesOn [] fun h hs =>
    force (maxN (sub (succ (div (mul (mul a h) S1) dhi)) S) (sub S (div (mul (mul a g) S1) dlo))) fun u => u :: ih gs hs
/-- Bounds on the deviation with no smoothing, on `n` parts of each cell from `-10` on. -/
def rawParts (n : ℕ) : List ℕ := force (2 ^ 63 * b.phi) fun dlo => force (2 ^ 63 * b.plo) fun dhi => force (b.m * n) fun Φ =>
  rawFrom dlo dhi (b.tab.tail.flatMap (List.replicate n)) (growLo b 1 1 Φ) (growHi b 1 1 Φ).tail
/-- The running maximum of two lists, with room for the envelopes of the rule and cut at `S`. -/
def running (l : List ℕ) : List ℕ → ℕ → List ℕ := l.rec (fun _ _ => []) fun a _ ih l' G =>
  l'.casesOn [] fun c l' => force (maxN G (minN S (add (maxN a c) 16777216))) fun G' => G' :: ih l' G'
def powers (C r d : ℕ) (l : List ℕ) : List ℕ := l.rec [] fun G _ ih => force (succ (div (mul C (pow G r)) d)) fun P => P :: ih
def upMass (w : ℕ) (l : List ℕ) : List ℕ := l.rec [] fun e _ ih => force (succ (shiftRight (mul w e) 64)) fun x => x :: ih
/-- Upper bounds, on the scale `S²`, on `C E G(k/80 + √(r/g) |ξ|)^p` at the cuts `k`, where `U` bounds the deviation on parts of length `1/Φ` and has the
part below `-B r/g` at the place `c`. The value `S³` stands for a failed check. -/
def term (g r p C Φ c : ℕ) (U : List ℕ) (ks : List ℕ) : List ℕ :=
  force (sqrtLo (72 * Φ ^ 2 * r / g) + 1) fun K => force (S ^ (p - 1)) fun d => force (C * S + 1) fun cap =>
  forceL U fun U => force ((ks.headD 0 * Φ + 79) / 80 + 1) fun i0 =>
  forceL (powers C p d ((running (U.drop c) (U.take (c + 1)).reverse 0).drop i0)) fun P => force P.length fun n =>
  force (2 * Φ ^ 2 * r) fun e => force (g * (2 * e - g)) fun a => force (negHi S a (e ^ 2)) fun q => force (negHi S a (8 * e ^ 2)) fun e0 =>
  force (sqrtHi (S ^ 2 * 4 * g * 10 ^ 8 / (e * 314159265) + 1)) fun w => forceL (upMass w (chain 64 1 q K e0 q)) fun μ =>
  force (corr (P ++ List.replicate K cap) μ) fun T => force (cap * μ.getLastD 0 * K) fun far =>
  cond (ble (cap * sumL μ 0) mask && ble (n + K) 4096 && ble (Φ ^ 2 * r) (K ^ 2 * g)) (ks.map fun k => force ((k * Φ + 79) / 80 + 1) fun i =>
    cond (ble i0 i && ble (i - i0) n) (digit T (i - i0) + far) (S ^ 3)) (ks.map fun _ => S ^ 3)
/-- The term of `T₁` for `r` of `g` summands. -/
def level (g r n : ℕ) (ks : List ℕ) : List ℕ := force (b.m * n) fun Φ => force (b.bnd * r * Φ / (10 ^ 4 * g)) fun s =>
  cond (beq r g) (force (10 * Φ - s - 1) fun c => term g r r 1 Φ c (rawParts b n) ks)
    (force (binom g r) fun C => force (10 * Φ - s - 1 - n) fun c => term g r r C Φ c (smoothParts b g r n) ks)
def addL (l : List ℕ) : List ℕ → List ℕ := l.rec (fun _ => []) fun a _ ih l' => l'.casesOn [] fun c l' => force (add a c) fun x => x :: ih l'
/-- `S² T₁` at the cuts, from the terms for 1 to `r` summands. -/
def levels (g n1 n2 n3 : ℕ) (ks : List ℕ) (r : ℕ) : List ℕ := r.rec (ks.map fun _ => 0) fun r ih => force (succ r) fun r' =>
  forceL (level b g r' (cond (beq r' 1) n1 (cond (beq r' g) n3 n2)) ks) fun t => forceL ih fun u => addL t u
end RoomLocal.Tables.Proof
