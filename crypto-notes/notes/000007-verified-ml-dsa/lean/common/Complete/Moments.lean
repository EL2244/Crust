import Complete.Signs
/-! Moments of sums with independent signs, and polynomials that are checked on intervals. -/
namespace MlDsa.Complete
open Skel Skel.Dist Orc
open Problems.PF (E_one)

/-- The value of a polynomial, with the constant term first. -/
def valueAt : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * valueAt cs x
def plus : List Int → List Int → List Int
  | [], r => r
  | p, [] => p
  | a :: p, b :: r => (a + b) :: plus p r
theorem valueAt_plus : ∀ p r x, valueAt (plus p r) x = valueAt p x + valueAt r x
  | [], _, _ => by simp [plus, valueAt]
  | _ :: _, [], _ => by simp [plus, valueAt]
  | a :: p, b :: r, x => by rw [plus, valueAt, valueAt, valueAt, valueAt_plus p r]; grind
theorem valueAt_scale (a x : Int) : ∀ p : List Int, valueAt (p.map (a * ·)) x = a * valueAt p x
  | [] => by simp [valueAt]
  | b :: p => by rw [List.map_cons, valueAt, valueAt, valueAt_scale a x p]; grind
/-- p(a + t). -/
def shifted (a : Int) : List Int → List Int
  | [] => []
  | c :: cs => let r := shifted a cs; plus (c :: r) (r.map (a * ·))
theorem valueAt_shifted (a t : Int) : ∀ p, valueAt (shifted a p) t = valueAt p (a + t)
  | [] => rfl
  | c :: cs => by rw [shifted, valueAt_plus, valueAt_scale, valueAt, valueAt, valueAt_shifted a t cs]; grind
/-- A lower bound on [0, h]. -/
def lowest (h : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + min 0 (h * lowest h cs)
theorem lowest_le {h t : Int} (h0 : 0 ≤ t) (h1 : t ≤ h) : ∀ p, lowest h p ≤ valueAt p t
  | [] => Int.le_refl _
  | c :: cs => by
    have a := Int.mul_le_mul_of_nonneg_left (lowest_le h0 h1 cs) h0
    rw [lowest, valueAt]
    by_cases s : 0 ≤ lowest h cs
    · have := Int.mul_nonneg h0 s; omega
    · have := Int.mul_le_mul_of_nonpos_right h1 (show lowest h cs ≤ 0 by omega); omega
/-- p is not negative on [a, b], by halving the interval at most d times. -/
def cover (p : List Int) : Nat → Int → Int → Bool
  | 0, a, b => 0 ≤ lowest (b - a) (shifted a p)
  | d + 1, a, b => 0 ≤ lowest (b - a) (shifted a p) || (cover p d a ((a + b) / 2) && cover p d ((a + b) / 2) b)
theorem cover_ok {p : List Int} {x : Int} : ∀ {d a b}, cover p d a b = true → a ≤ x → x ≤ b → 0 ≤ valueAt p x := by
  have one : ∀ a b : Int, decide (0 ≤ lowest (b - a) (shifted a p)) = true → a ≤ x → x ≤ b → 0 ≤ valueAt p x := fun a b h u v => by
    have := lowest_le (h := b - a) (t := x - a) (by omega) (by omega) (shifted a p)
    rw [valueAt_shifted, show a + (x - a) = x by omega] at this
    exact Int.le_trans (of_decide_eq_true h) this
  intro d
  induction d with
  | zero => exact one _ _
  | succ d ih =>
    intro a b h u v
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact one a b h u v
    · have h := Bool.and_eq_true_iff.1 h
      exact if c : x ≤ (a + b) / 2 then ih h.1 u c else ih h.2 (by omega) v

theorem abs_square (x : Int) : (x.natAbs : Int) ^ 2 = x ^ 2 := by
  rcases Int.natAbs_eq x with h | h <;> generalize x.natAbs = y at h <;> subst h <;> grind
theorem square_nonneg (x : Int) : 0 ≤ x ^ 2 := abs_square x ▸ Int.pow_nonneg (Int.natCast_nonneg _)
/-- The sum of the k-th powers. -/
def pows (k : Nat) (xs : List Int) : Int := (xs.map (· ^ k)).sum
theorem sixth_dot (a b c d : Int) (xs : List Int) (n : Nat) (h : xs.length ≤ n) (y : Int) :
    (iid coin n).E (fun l => ((a + b * (y + dot (l.getD · false) xs) ^ 2 + c * (y + dot (l.getD · false) xs) ^ 4 +
        d * (y + dot (l.getD · false) xs) ^ 6 : Int) : Rat)) =
      ((a + b * (y ^ 2 + pows 2 xs) + c * (y ^ 4 + 6 * y ^ 2 * pows 2 xs + (3 * pows 2 xs ^ 2 - 2 * pows 4 xs)) +
        d * (y ^ 6 + 15 * y ^ 4 * pows 2 xs + 15 * y ^ 2 * (3 * pows 2 xs ^ 2 - 2 * pows 4 xs) +
          (15 * pows 2 xs ^ 3 - 30 * pows 2 xs * pows 4 xs + 16 * pows 6 xs)) : Int) : Rat) := by
  induction xs generalizing n y with
  | nil =>
    simp only [dot, pows, Int.add_zero, List.map_nil, List.sum_nil]
    exact (E_one (iid_mass coin_mass n) _).trans (congrArg _ (by grind))
  | cons x xs ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    have k := fun z => ih n (by simpa using h) z
    simp only [iid_cons, E_coin, dot, List.getD_cons_zero, List.getD_cons_succ, ← Int.add_assoc, Bool.false_eq_true, if_false, if_true]
    rw [k, k, ← Rat.intCast_add, show pows 2 (x :: xs) = x ^ 2 + pows 2 xs from rfl, show pows 4 (x :: xs) = x ^ 4 + pows 4 xs from rfl,
      show pows 6 (x :: xs) = x ^ 6 + pows 6 xs from rfl]
    have half : ∀ u v : Int, u = 2 * v → (u : Rat) / 2 = v := fun u v e => by rw [e, Rat.intCast_mul]; simp; grind
    exact half _ _ (by grind)
theorem pows_facts {B : Nat} {xs : List Int} (h : ∀ x ∈ xs, x.natAbs ≤ B) (σ : Nat → Bool) :
    0 ≤ pows 2 xs ∧ pows 2 xs ≤ xs.length * B ^ 2 ∧ 0 ≤ pows 4 xs ∧ pows 4 xs ≤ B ^ 2 * pows 2 xs ∧ pows 6 xs ≤ B ^ 2 * pows 4 xs ∧
      pows 2 xs ^ 2 ≤ xs.length * pows 4 xs ∧ (dot σ xs).natAbs ≤ xs.length * B := by
  induction xs generalizing σ with
  | nil => simp [pows, dot]
  | cons x xs ih =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) fun t => σ (t + 1)
    have hx := h x List.mem_cons_self
    have s0 := square_nonneg x
    have s1 : x ^ 2 ≤ (B : Int) ^ 2 := by
      rw [show x ^ 2 = ((x.natAbs ^ 2 : Nat) : Int) by rw [Int.natCast_pow, abs_square], ← Int.natCast_pow]
      exact Int.ofNat_le.2 (Nat.pow_le_pow_left hx 2)
    have s2 := Int.mul_le_mul_of_nonneg_right s1 s0
    have s3 := Int.mul_nonneg s0 s0
    have s4 := Int.mul_le_mul_of_nonneg_right s1 s3
    rw [show pows 2 (x :: xs) = x ^ 2 + pows 2 xs from rfl, show pows 4 (x :: xs) = x ^ 4 + pows 4 xs from rfl,
      show pows 6 (x :: xs) = x ^ 6 + pows 6 xs from rfl, List.length_cons, dot, show x ^ 4 = x ^ 2 * x ^ 2 by grind,
      show x ^ 6 = x ^ 2 * (x ^ 2 * x ^ 2) by grind, Int.natCast_add]
    refine ⟨by omega, by grind, by omega, by grind, by grind, ?_, by rw [Nat.add_mul]; split <;> omega⟩
    generalize x ^ 2 = z at *
    generalize pows 2 xs = v at *
    generalize pows 4 xs = w at *
    have : 2 * v * z ≤ w + xs.length * (z * z) := by
      by_cases n : xs.length = 0
      · rw [n] at b ⊢; have : v = 0 := by simp at b; omega
        subst this; simp; omega
      · refine Int.le_of_mul_le_mul_left (a := (xs.length : Int)) ?_ (by omega)
        have := square_nonneg (v - xs.length * z)
        grind
    grind

/-- On sums of squares from lo to hi, a + b x² - c x⁴ + d x⁶ lies above 0 and r, and its mean below α + β v. -/
structure Piece where
  (lo hi a b c d : Int)
def Piece.ok (r : List Int) (τ B α β : Int) (p : Piece) : Bool :=
  let P := [p.a, 0, p.b, 0, -p.c, 0, p.d]
  0 ≤ p.d && cover P 14 0 (τ * B) && cover (plus P (r.map (-1 * ·))) 14 0 (τ * B) &&
    cover [α - p.a, β - p.b - 2 * p.c * B ^ 2 - 16 * p.d * B ^ 4, 3 * p.c + 30 * p.d * B ^ 2, -15 * p.d] 10 p.lo p.hi &&
    cover [τ * (α - p.a), τ * (β - p.b), (3 * τ - 2) * p.c - 16 * p.d * B ^ 2, (30 - 15 * τ) * p.d] 10 p.lo p.hi
/-- The intervals reach from a to b. -/
def chain : Int → List Piece → Int → Bool
  | a, [], b => b < a
  | a, p :: ps, b => p.lo ≤ a && chain (p.hi + 1) ps b
theorem chain_ok {v b : Int} : ∀ {a ps}, chain a ps b = true → a ≤ v → v ≤ b → ∃ p ∈ ps, p.lo ≤ v ∧ v ≤ p.hi
  | _, [], h, u, w => by have := of_decide_eq_true h; omega
  | a, p :: ps, h, u, w => by
    have h := Bool.and_eq_true_iff.1 h
    have := of_decide_eq_true h.1
    by_cases c : v ≤ p.hi
    · exact ⟨p, List.mem_cons_self, by omega, c⟩
    · obtain ⟨p', m, z⟩ := chain_ok h.2 (by omega) w
      exact ⟨p', List.mem_cons_of_mem _ m, z⟩
theorem mean_le {g : Nat → Int} {r : List Int} {τ B : Nat} {α β : Int} {ps : List Piece} (hτ : 0 < τ)
    (hg : ∀ x : Nat, g x ≤ 0 ∨ g x ≤ valueAt r x) (hp : ps.all (Piece.ok r τ B α β) = true) (hc : chain 0 ps (τ * B ^ 2) = true)
    {xs : List Int} (hx : ∀ x ∈ xs, x.natAbs ≤ B) (hl : xs.length ≤ τ) {n : Nat} (hn : xs.length ≤ n) :
    (iid coin n).E (fun l => (g (dot (l.getD · false) xs).natAbs : Rat)) ≤ (α + β * pows 2 xs : Int) := by
  have l : (xs.length : Int) ≤ τ := Int.ofNat_le.2 hl
  obtain ⟨v0, v1, w0, w1, s1, cs, -⟩ := pows_facts hx fun _ => false
  obtain ⟨p, m, lo, hi⟩ := chain_ok hc v0 (Int.le_trans v1 (Int.mul_le_mul_of_nonneg_right l (Int.pow_nonneg (Int.natCast_nonneg B))))
  have k := List.all_eq_true.1 hp p m
  simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨d0, c1⟩, c2⟩, c3⟩, c4⟩ := k
  refine Rat.le_trans (E_mono _ fun σ => Rat.intCast_le_intCast.2 ?_) (Rat.le_trans (le_of_eq' (sixth_dot p.a p.b (-p.c) p.d xs n hn 0))
    (Rat.intCast_le_intCast.2 ?_))
  · have t := (pows_facts hx (σ.getD · false)).2.2.2.2.2.2
    have t : ((dot (σ.getD · false) xs).natAbs : Int) ≤ τ * B := by
      rw [← Int.natCast_mul]; exact Int.ofNat_le.2 (Nat.le_trans t (Nat.mul_le_mul_right B hl))
    have a := cover_ok c1 (Int.natCast_nonneg _) t
    have b := cover_ok c2 (Int.natCast_nonneg _) t
    rw [valueAt_plus, valueAt_scale] at b
    have e := abs_square (dot (σ.getD · false) xs)
    have i := hg (dot (σ.getD · false) xs).natAbs
    generalize dot (σ.getD · false) xs = y at *
    generalize (y.natAbs : Int) = z at *
    have : valueAt [p.a, 0, p.b, 0, -p.c, 0, p.d] z = p.a + p.b * (0 + y) ^ 2 + -p.c * (0 + y) ^ 4 + p.d * (0 + y) ^ 6 := by
      rw [Int.zero_add, show y ^ 4 = (y ^ 2) ^ 2 by grind, show y ^ 6 = (y ^ 2) ^ 3 by grind, ← e]; simp only [valueAt]; grind
    omega
  · have a := cover_ok c3 lo hi
    have b := cover_ok c4 lo hi
    simp only [valueAt] at a b
    have s := Int.mul_le_mul_of_nonneg_left s1 d0
    have cs := Int.le_trans cs (Int.mul_le_mul_of_nonneg_right l w0)
    generalize pows 2 xs = v at *
    generalize pows 4 xs = w at *
    by_cases c : 0 ≤ 2 * p.c + p.d * (16 * B ^ 2 - 30 * v)
    · have := Int.mul_le_mul_of_nonneg_left w1 c
      grind
    · have := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt (Int.lt_of_not_ge c)) cs
      refine Int.le_of_mul_le_mul_left (a := (τ : Int)) ?_ (by omega)
      have := Int.mul_le_mul_of_nonneg_left s (Int.natCast_nonneg τ)
      grind
end MlDsa.Complete
