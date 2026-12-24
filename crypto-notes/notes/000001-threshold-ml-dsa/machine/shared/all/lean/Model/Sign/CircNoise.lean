import Model.Sign.CircCells
import Model.Sign.CircKeygen
set_option linter.unusedSectionVars false
namespace Sig.Circ
open Lean.Grind

/-- The thresholds th_0, …, th_12 of specs/moulin-signing.md, section 5.1. -/
def th (i : Nat) : Nat :=
  [35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
   34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152,
   22182373592940, 14379542418763, 2514429550063].getD i 0

theorem th_lt : ∀ i, i < 13 → th i < 2 ^ 46 := by decide

/-- specs/moulin-signing.md, section 5.1: E = ∑_{i=0}^{10} 2^{31+i} [U_i < th_i] + 2^42 ([U_11 < th_11] + [U_11 < th_12]) + ∑_{j=0}^{3} V_j. -/
def noiseE (U V : Nat → Nat) : Nat :=
  sumTo 11 (fun i => 2 ^ (31 + i) * iv (U i < th i)) +
    2 ^ 42 * (iv (U 11 < th 11) + iv (U 11 < th 12)) + sumTo 4 V

/-- specs/moulin-majority-bytes.md, section 4.3: each attempt takes 764 bits in this order: U_0, …, U_11 (46 bits each), V_0, …, V_3 (31 each),
and two candidates (44 each). -/
def uBits {α : Type _} (β : Nat → α) (i : Nat) : Nat → α := drop (46 * i) β
def vBits {α : Type _} (β : Nat → α) (j : Nat) : Nat → α := drop (552 + 31 * j) β
def rBits {α : Type _} (β : Nat → α) (c : Nat) : Nat → α := drop (676 + 44 * c) β

def attU (b : Nat → Bool) (i : Nat) : Nat := numN (uBits b i) 46
def attV (b : Nat → Bool) (j : Nat) : Nat := numN (vBits b j) 31
def attR (b : Nat → Bool) (c : Nat) : Nat := numN (rBits b c) 44

theorem drop_drop {α : Type _} (a c : Nat) (b : Nat → α) : drop a (drop c b) = drop (c + a) b := by
  funext j; simp [drop, Nat.add_assoc]

theorem drop_zero {α : Type _} (b : Nat → α) : drop 0 b = b := by funext j; simp [drop]

theorem readNums_replicate (w m : Nat) (ws : List Nat) (b : Nat → Bool) :
    readNums (List.replicate m w ++ ws) b =
      (List.range m).map (fun i => numN (drop (w * i) b) w) ++ readNums ws (drop (w * m) b) := by
  induction m generalizing b with
  | zero => simp [drop_zero]
  | succ m ih =>
    simp only [List.replicate, List.cons_append, readNums, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map, Nat.mul_zero, drop_zero, drop_drop, Nat.mul_succ, Nat.add_comm w, Function.comp_def]

section ring
variable {R : Type _} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

def attCmp (junk : Nat → Nat → R) (β : Nat → R) (n : Nat) : R :=
  if n < 12 then less (junk n) (uBits β n) (th n) 23 5
  else if n = 12 then less (junk n) (uBits β 11) (th 12) 23 5
  else less (junk n) (rBits β (n - 13)) 𝐏ₙ 22 5

def attE (junk : Nat → Nat → R) (β : Nat → R) : R :=
  sumTo 11 (fun i => 2 ^ (31 + i) * attCmp junk β i) + 2 ^ 42 * (attCmp junk β 11 + attCmp junk β 12) +
    sumTo 4 (fun j => numR (vBits β j) 31)

def attKept (junk : Nat → Nat → R) (β : Nat → R) (c n : Nat) : R :=
  if n = 0 then attE junk β + numR (rBits β c) 44 else cell (rBits β c) (n - 1)

theorem attCmp_bits (junk : Nat → Nat → R) {β : Nat → R} {b : Nat → Bool}
    (h : ∀ j, j < 764 → β j = bit (b j)) :
    (∀ i, i < 12 → attCmp junk β i = iv (attU b i < th i)) ∧
    attCmp junk β 12 = iv (attU b 11 < th 12) ∧
    (∀ c, c < 2 → attCmp junk β (13 + c) = iv (attR b c < 𝐏ₙ)) := by
  refine ⟨fun i hi => ?_, ?_, fun c hc => ?_⟩
  · unfold attCmp
    rw [if_pos hi]
    exact less46 _ _ (fun j hj => h _ (by omega)) (th_lt i (by omega))
  · unfold attCmp
    rw [if_neg (by decide), if_pos rfl]
    exact less46 _ _ (fun j hj => h _ (by omega)) (th_lt 12 (by decide))
  · unfold attCmp
    rw [if_neg (by omega), if_neg (by omega), show 13 + c - 13 = c by omega]
    exact less44 _ _ (fun j hj => h _ (by omega)) (by decide)

theorem attE_correct (junk : Nat → Nat → R) {β : Nat → R} {b : Nat → Bool}
    (h : ∀ j, j < 764 → β j = bit (b j)) :
    attE junk β = ((noiseE (attU b) (attV b) : Nat) : R) := by
  obtain ⟨c1, c2, -⟩ := attCmp_bits junk h
  unfold attE noiseE
  rw [Semiring.natCast_add, Semiring.natCast_add, natCast_sumTo, natCast_sumTo, Semiring.natCast_mul,
    Semiring.natCast_add, natCast_iv, natCast_iv, natCast_two_pow, c1 11 (by decide), c2]
  congr 1
  · congr 1
    exact sumTo_congr (fun i hi => by
      rw [Semiring.natCast_mul, natCast_two_pow, natCast_iv, c1 i (by omega)])
  · exact sumTo_congr (fun j hj => numR_bits (b := vBits b j) (fun t ht => h _ (by omega)))

theorem attKept_correct (junk : Nat → Nat → R) {β : Nat → R} {b : Nat → Bool}
    (h : ∀ j, j < 764 → β j = bit (b j)) (c : Nat) (hc : c < 2) :
    attKept junk β c 0 = ((noiseE (attU b) (attV b) + attR b c : Nat) : R) ∧
    ∀ j, j < 120 → attKept junk β c (j + 1) = iv (attR b c / 2 ^ 37 = j) := by
  have hb : ∀ t, t < 44 → rBits β c t = bit (rBits b c t) := fun t ht => h _ (by omega)
  refine ⟨?_, fun j hj => ?_⟩
  · unfold attKept
    rw [if_pos rfl, attE_correct junk h, numR_bits hb, Semiring.natCast_add]; rfl
  · unfold attKept
    rw [if_neg (by omega), Nat.add_sub_cancel, cell_correct hb j (by omega)]; rfl

end ring

end Sig.Circ
