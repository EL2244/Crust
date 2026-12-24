import RoomLocal.Tables.Proof.Check
/-! # The check of a table, in fixed point: the main term and the whole bound -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Nat (add mul sub div succ shiftRight shiftLeft ble beq land pow)
variable (b : Base)

def forceInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  x.rec (fun n => force n fun n => k (.ofNat n)) fun n => force n fun n => k (.negSucc n)
/-- The sign and 16 times the size of a place `10⁴ (e + B)`, with two scaled values of the recurrence, each as a difference. -/
structure Lane where (neg : Bool) (a p0 n0 p1 n1 : ℕ)
/-- One step in each lane, with the sums of the older values. -/
def stepL {α : Type} (c : ℕ) (l : List Lane) : ℕ → ℕ → (List Lane → ℕ → ℕ → α) → α := l.rec (fun s t k => k [] s t) fun u _ ih s t k =>
  u.rec fun neg a p0 n0 p1 n1 => force (div (add (mul a (cond neg n1 p1)) (mul c n0)) 2560000) fun p2 =>
    force (div (add (mul a (cond neg p1 n1)) (mul c p0)) 2560000) fun n2 => force (add s p0) fun s' => force (add t n0) fun t' =>
      ih s' t' fun l' => k (⟨neg, a, p1, n1, p2, n2⟩ :: l')
/-- Bounds on `2²⁰⁰ R̂_k²` for `k = k₀ + 1, ⋯`. The moment of order `k₀` has the centre `c` and the radius `ρ`, the values in the lanes have the radii `e` and `e'`,
and `den` holds `A² k₀!` for a lower bound `A` on the moment of order 0. -/
def runL (bnd cnt n : ℕ) : ℕ → List Lane → ℤ → ℕ → ℕ → ℕ → ℕ → List ℕ := n.rec (fun _ _ _ _ _ _ _ => []) fun _ ih k l c ρ e e' den =>
  force (succ k) fun k' => force (mul 10000 k') fun w => stepL w l 0 0 fun l' s t =>
    forceInt ((bnd * c + 10000 * ((s : ℤ) - t)) / 160000) fun c' => force ((bnd * ρ + 10000 * (cnt * e)) / 160000 + 2) fun ρ' =>
    force ((16 * 100500 * e' + w * e) / 2560000 + 2) fun e'' => force (den * k') fun den' =>
    force ((c'.natAbs + ρ') ^ 2 * 2 ^ (8 * k' + 200) / den' + 1) fun u => u :: ih k' l' c' ρ' e' e'' den'
def lanesFrom (bnd step : ℕ) (t : List ℕ) : ℕ → ℕ → List ℕ → List Lane := t.rec (fun _ _ _ => []) fun c _ ih j a ws =>
  ws.casesOn [] fun w ws => force (succ j) fun j' => cond (beq a c) (ih j' c ws)
    (force ((c - a) * w) fun p0 => force ((a - c) * w) fun n0 => force (step * j + bnd) fun x => force ((x - 100000) + (100000 - x)) fun y =>
      force (y * p0 / 160000) fun p1 => force (y * n0 / 160000) fun n1 => force (16 * y) fun y' =>
      cond (ble 100000 x) ⟨false, y', p0, n0, p1, n1⟩ ⟨true, y', p0, n0, n1, p1⟩ :: ih j' c ws)
def gapL (l : List ℕ) : List ℕ → ℕ → ℕ := l.rec (fun _ s => s) fun a _ ih l' s => l'.casesOn s fun c l' => force (maxN s (sub c a)) (ih l')
/-- Bounds on `2²⁰⁰ R̂_k²` for `k = 1, .., J`, with weights on the scale `2^w`. -/
def squares (w J : ℕ) : List ℕ := force (2 ^ w) fun s => force (2 * b.m ^ 2) fun d =>
  force (s * s / expRun s 1 d 1 72 (2 * s)) fun d0 => force (s * s / expRun s 2 d 1 72 (2 * s)) fun q0 =>
  force (s * s / expRun s 1 d 0 72 0 + 1) fun d1 => force (s * s / expRun s 2 d 0 72 0 + 1) fun q1 =>
  forceL (chain w 0 q0 (10 * b.m + 1) s d0) fun lo => forceL (chain w 1 q1 (10 * b.m + 1) s d1) fun hi => force (2 ^ 63 * gapL lo hi 0) fun e =>
  force (250662827463100050241 * b.plo * 2 ^ 63 * s / (10 ^ 20 * S1)) fun A =>
  force (250662827463100050243 * b.phi * 2 ^ 63 * s / (10 ^ 20 * S1) + 1) fun A' =>
  runL b.bnd (20 * b.m + 1) J 0 (lanesFrom b.bnd (10000 / b.m) b.tab.tail 0 (b.tab.headD 0) (lo.reverse ++ lo.tail)) A (A' - A) e
    (100500 * e / 160000 + 2) (A * A)
/-- An upper bound on `∑ᵢ (a/d)^(i + 1) lᵢ + (a/d)^(n + 1) x`, for a list of `n` entries. -/
def hornerUp (a d x : ℕ) (l : List ℕ) : ℕ := l.rec (succ (div (mul x a) d)) fun u _ ih => succ (div (mul (add u ih) a) d)
def W : ℕ := 1267650600228229401496703205376
/-- Bounds on `2¹⁰⁰ 𝖫` and `2¹⁰⁰ 𝖫_D / 2` from the terms for 1 to `r` summands. -/
def mains {α : Type} (sq : List ℕ) (chi g r : ℕ) : (ℕ → ℕ → α) → α := r.rec (fun k => k 0 0) fun r ih k => force (succ r) fun r' =>
  force (sqrtHi (hornerUp ((b.V - 3050000) * r') (b.V * g) chi sq)) fun N => force (binom g r') fun C => force (W ^ r) fun d =>
    ih fun L D => force (L + (C * N ^ r' / d + 1)) fun L' => force (D + (C * ((N + 2 ^ 47) ^ r' - N ^ r') / d + 1)) fun D' => k L' D'
/-- Each pair `(g, L)` of the list has `𝖫' ≤ L / 2¹⁰⁰ ≤ 1` for `g` honest signers. -/
def mainOk (w J n : ℕ) (Ls : List (ℕ × ℕ)) : Bool := forceL (squares b w J) fun sq =>
  force (b.m * n) fun Φ => force (b.bnd * Φ / 10 ^ 4) fun s => force ((term 1 1 2 1 Φ (10 * Φ - s - 1) (rawParts b n) [0]).headD 0 * 2 ^ 72) fun chi =>
  decide (0 < n ∧ n ≤ 100 ∧ b.bnd * Φ % 10 ^ 4 ≠ 0) && Ls.all fun x => mains b sq chi x.1 x.1 fun L D => ble (L + 2 * D + x.1 * 2 ^ 46 + 2 ^ 47 + 1) x.2 && ble x.2 W
/-- An upper bound on `S R⁺`. -/
def topL (dhi : ℕ) (l : List ℕ) : List ℕ → ℕ → ℕ := l.rec (fun _ s => s) fun a _ ih hs s =>
  hs.casesOn s fun h hs => force (maxN s (succ (div (mul (mul a h) S1) dhi))) (ih hs)
def top : ℕ := force (2 ^ 63 * b.plo) fun dhi => topL dhi b.tab (growHi b 1 1 b.m) 0 + 2 ^ 24
/-- The sizes that the proof reads, and the bounds of the base. -/
def baseOk (R : ℕ) : Bool := (b.m = 10 ∨ b.m = 20) ∧ 0 < b.bnd ∧ b.bnd ≤ 500 ∧ 3050000 < b.V ∧ b.V ≤ 200 * 3050000 ∧
  b.tab.length = 20 * b.m + 2 ∧ b.tab.all (· ≤ 2 ^ 63) ∧ b.tab.getD (20 * b.m + 1) 0 = 0 ∧ b.plo ≤ (rate b.m b.tab).1 ∧ (rate b.m b.tab).2 ≤ b.phi ∧
  4 * S1 ≤ 5 * b.plo ∧ 20 * b.phi ≤ 19 * S1 ∧ variationN b.tab ≤ b.var ∧ 2 * b.var ≤ 5 * 2 ^ 63 ∧ top b ≤ R ∧ S ≤ R ∧ R ≤ 2 * S
/-- An upper bound on `2⁵¹² Q(√g k/80)`. -/
def tailAt (g k : ℕ) : ℕ := force (negHi S (g * k ^ 2) (12800 * 256)) fun u => force (u ^ 256 * 2 ^ 512 / S ^ 256 + 1) fun e =>
  e * 32 * 2 ^ 32 / (maxN 1 (sqrtLo (g * 2 ^ 64)) * k) + 1
/-- An upper bound on `S Ψ(1 + d/S)`. -/
def psi (α d : ℕ) : ℕ := ((S + d) ^ α - (S ^ α + α * d * S ^ (α - 1))) / S ^ (α - 1) + 1
/-- The sum over the pieces of the tail, on the scale `2⁵¹² S`, from the cut `k` on. -/
def pieces (α g far : ℕ) (ks : List ℕ) : List ℕ → ℕ → ℕ := ks.rec (fun _ k => 2 * tailAt g k * far) fun k' _ ih ds k =>
  ds.casesOn 0 fun d ds => tailAt g k * minN far (psi α d) + ih ds k'
/-- A test of sizes and a bound on `2¹²⁸ Ξ(g)` at the order `α`, from `𝖫' ≤ L / 2¹⁰⁰` and `R⁺ ≤ R / S`, with cuts at `√g k/80`. -/
def tailRun {β : Type} (R α g n1 n2 n3 k : ℕ) (ks : List ℕ) (L : ℕ) (next : Bool → ℕ → β) : β :=
  forceL ((levels b g n1 n2 n3 (k :: ks) g).map fun t => force (t / S + 1) fun t => t + (S + t) / 2 ^ 50 + 1) fun ds =>
  force (ds.headD S) fun d => force (R ^ g / S ^ (g - 1) + 1) fun u => force ((u + u / 2 ^ 50 + 1) ^ α / S ^ (α - 1) + 1 + α * S) fun far =>
  next (decide (2 ≤ g ∧ g ≤ 32 ∧ 2 ≤ α ∧ α ≤ 256 ∧ 0 < n1 ∧ 0 < n2 ∧ 0 < n3 ∧ n3 ≤ 100 ∧ b.bnd * (b.m * n3) % 10 ^ 4 ≠ 0 ∧ 40 ≤ k ∧ (k :: ks).IsChain (· < ·) ∧
    (∀ x ∈ k :: ks, g * x ^ 2 ≤ 12800 * 256) ∧ d ≤ S))
  (α ^ 2 * ((S + d + d * d / S + 1) ^ α / S ^ (α - 1) + 1) * L ^ 2 / (2 * 2 ^ 136) + 1 +
    (4 * g * pieces α g far ks ds.tail k * (2 ^ 100 + 1) / 2 ^ 548 + 1))
def tailOk (R α g n1 n2 n3 k : ℕ) (ks : List ℕ) (L x : ℕ) : Bool := tailRun b R α g n1 n2 n3 k ks L fun ok v => ok && ble v x
end RoomLocal.Tables.Proof
