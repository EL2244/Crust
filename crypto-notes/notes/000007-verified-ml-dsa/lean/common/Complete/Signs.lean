import Orc.Octets
/-! Sums with independent signs, and the places where SampleInBall puts them. -/
namespace MlDsa.Complete
open Skel Skel.Dist Orc
open Problems (unifNat tab)
open Problems.PF (unifNat_mul unifNat_mass E_one)
open Sig (sumTo sibStep sumTo_congr sumTo_add sumTo_single)

/-- The sum of the x t with the signs σ t. -/
def dot (σ : Nat → Bool) : List Int → Int
  | [] => 0
  | x :: xs => (if σ 0 then -x else x) + dot (fun t => σ (t + 1)) xs
theorem dot_snoc (σ : Nat → Bool) (xs : List Int) (x : Int) : dot σ (xs ++ [x]) = dot σ xs + if σ xs.length then -x else x := by
  induction xs generalizing σ with
  | nil => simp [dot]
  | cons y xs ih => simp only [List.cons_append, dot, ih, List.length_cons]; omega
theorem dot_congr {σ σ' : Nat → Bool} (xs : List Int) (h : ∀ t < xs.length, σ t = σ' t) : dot σ xs = dot σ' xs := by
  induction xs generalizing σ σ' with
  | nil => rfl
  | cons y xs ih => rw [dot, dot, h 0 (by simp), ih fun t ht => h (t + 1) (by simpa using ht)]

def coin : Dist Bool := (unifNat 2).map (· = 1)
theorem E_coin (g : Bool → Rat) : coin.E g = (g false + g true) / 2 := by
  rw [coin, E_map, unifNat, E_unif, show List.range 2 = [0, 1] from rfl]
  show ((2 : Nat) : Rat)⁻¹ * (g false + (g true + 0)) = _
  simp only [Rat.natCast_ofNat]; grind
theorem coin_mass : coin.mass = 1 := by rw [mass, E_coin]; grind
theorem iid_cons {α : Type} (d : Dist α) (n : Nat) (G : List α → Rat) :
    (iid d (n + 1)).E G = d.E fun a => (iid d n).E fun l => G (a :: l) := by simp only [iid, E_bind, E_map]
theorem law_bits (n : Nat) (G : List Bool → Rat) : (unifNat (2 ^ n)).E (fun x => G (tab n x.testBit)) = (iid coin n).E G := by
  induction n generalizing G with
  | zero => simp [unifNat, E_unif, iid, tab, inv_one']
  | succ n ih =>
    have e : ∀ x : Nat, tab (n + 1) x.testBit = decide (x % 2 = 1) :: tab n (x / 2).testBit := fun x => by
      rw [tab, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.testBit_zero]
      exact congrArg _ (List.map_congr_left fun i _ => Nat.testBit_succ ..)
    simp only [e]
    rw [Nat.pow_succ', unifNat_mul (2 ^ n) 2 fun a b => G (decide (a = 1) :: tab n b.testBit), E_comm, iid_cons, coin, E_map]
    exact E_congr _ fun a => ih fun l => G (decide (a = 1) :: l)
/-- Bit t of a string. -/
def bit (b : Bytes) (t : Nat) : Bool := (b.getD (t / 8) 0).testBit (t % 8)
theorem bits_getD (b : Bytes) {t : Nat} (h : t < 8 * b.length) : (b.map fun x => tab 8 x.testBit).flatten.getD t false = bit b t := by
  induction b generalizing t with
  | nil => cases h
  | cons x b ih =>
    have l : (tab 8 x.testBit).length = 8 := by simp [tab]
    rw [List.map_cons, List.flatten_cons, bit, List.getD_eq_getElem?_getD]
    by_cases c : t < 8
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
      simp [tab, c]
    · rw [List.getElem?_append_right (by omega), l, ← List.getD_eq_getElem?_getD, ih (by simp at h; omega), bit,
        show t / 8 = (t - 8) / 8 + 1 by omega, show (t - 8) % 8 = t % 8 by omega]
      rfl
/-- The signs of SampleInBall are independent coins. -/
theorem law_dot (xs : List Int) (h : xs.length ≤ 64) (g : Int → Rat) :
    (octets 8).E (fun b => g (dot (bit b) xs)) = (iid coin 64).E fun l => g (dot (l.getD · false) xs) := by
  have e : Eqv ((unifNat 256).map fun x => tab 8 x.testBit) (iid coin 8) := fun G => (E_map ..).trans (law_bits 8 G)
  rw [show 64 = 8 * 8 from rfl, iid_mul, ← iid_congr e, iid_map]
  refine E_congr_supp fun b hb => congrArg g (dot_congr _ fun t ht => (bits_getD b ?_).symm)
  rw [(octets_supp hb).1]; omega
/-- The product of the f x. -/
def prod {α : Type} (f : α → Rat) (l : List α) : Rat := l.foldr (fun x a => f x * a) 1
theorem grow_dot {g : Int → Rat} (h0 : g 0 = 1) (hg : ∀ x y, g (x + y) = g x * g y) (xs : List Int) (n : Nat) (h : xs.length ≤ n) :
    (iid coin n).E (fun l => g (dot (l.getD · false) xs)) = prod (fun x => (g x + g (-x)) / 2) xs := by
  induction xs generalizing n with
  | nil => exact (E_one (iid_mass coin_mass n) _).trans h0
  | cons x xs ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    simp only [iid_cons, E_coin, dot, List.getD_cons_zero, List.getD_cons_succ, hg, E_mul_left, ih n (by simpa using h)]
    simp only [Bool.false_eq_true, if_false, if_true, prod, List.foldr_cons]
    grind

/-- One step: the sign at place j moves to place i, and a new one comes to place j. -/
def move (ps : List Nat) (i j : Nat) : List Nat := ps.map (fun p => if p = j then i else p) ++ [j]
/-- The places of the signs, in the order in which they are drawn. -/
def places : List Nat → Nat → List Nat → List Nat
  | [], _, ps => ps
  | j :: rest, i, ps => if 256 ≤ i then ps else if i < j then places rest i ps else places rest (i + 1) (move ps i j)
theorem length_places (b : List Nat) (i : Nat) (ps : List Nat) (h : i ≤ 256) : (places b i ps).length + i ≤ ps.length + 256 := by
  induction b generalizing i ps with
  | nil => rw [places]; omega
  | cons j b ih =>
    rw [places]
    split
    · omega
    · split
      · exact ih i ps h
      · have := ih (i + 1) (move ps i j) (by omega)
        simp only [move, List.length_append, List.length_map, List.length_singleton] at this ⊢
        omega
/-- c has the signs σ at the places ps. -/
def Holds (σ : Nat → Bool) (c : Nat → Int) (ps : List Nat) : Prop := ∀ a : Nat → Int, sumTo 256 (fun k => c k * a k) = dot σ (ps.map a)
theorem Holds.step {σ c ps} (h : Holds σ c ps) {i j : Nat} (hi : i < 256) (hj : j ≤ i) (hz : c i = 0) :
    Holds σ (sibStep c i j (σ ps.length)) (move ps i j) := fun a => by
  have e : ∀ k, k < 256 → sibStep c i j (σ ps.length) k * a k = c k * a (if k = j then i else k) +
      ((if k = j then (if σ ps.length then -a j else a j) - c j * a i else 0) + if k = i then c j * a i else 0) := fun k _ => by
    unfold sibStep
    by_cases h1 : k = j
    · subst h1
      by_cases h2 : k = i
      · subst h2; cases σ ps.length <;> simp [hz]
      · cases σ ps.length <;> simp [h2] <;> omega
    · by_cases h2 : k = i
      · subst h2; simp [h1, hz]
      · simp [h1, h2]
  rw [sumTo_congr e, sumTo_add, sumTo_add, h, sumTo_single 256 j _ (by omega) (fun k _ hk => if_neg hk),
    sumTo_single 256 i _ hi (fun k _ hk => if_neg hk), if_pos rfl, if_pos rfl, move, List.map_append, List.map_map, List.map_singleton, dot_snoc,
    List.length_map]
  show _ = dot σ (ps.map fun k => a (if k = j then i else k)) + _
  omega

theorem lsum_sumTo (n : Nat) (f : Nat → Rat) : lsum (List.range n) f = sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, lsum_append, ih, Sig.sumTo_succ]; simp
theorem cast_sum {α : Type} (l : List α) (f : α → Int) : (((l.map f).sum : Int) : Rat) = lsum l fun a => (f a : Rat) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, Rat.intCast_add, ih, lsum_cons]
/-- An even function of the coefficients has the same sum after a rotation. -/
theorem rotate (a : Sig.NP Int) (g : Int → Rat) (hg : ∀ x, g (-x) = g x) (k : Int) :
    lsum (List.range 256) (fun j => g (a.f (j - k))) = lsum (List.range 256) (fun j => g (a.coeff j)) ∧
    lsum (List.range 256) (fun j => g (a.f (k - j))) = lsum (List.range 256) fun j => g (a.coeff j) := by
  have p : ∀ i : Int, g (a.f (i + (256 : Nat))) = g (a.f i) := fun i => (congrArg g (a.anti i)).trans (hg _)
  simp only [lsum_sumTo]
  exact ⟨Sig.sumTo_shift 256 (fun i => g (a.f i)) p (-k), Sig.sumTo_reflect 256 (fun i => g (a.f i)) p k⟩
/-- A string as 8 bytes for the signs and the rest. -/
theorem split_signs (n : Nat) (G : (Nat → Bool) → Bytes → Rat) :
    (octets (8 + n)).E (fun b => G (fun t => t < 64 && bit b t) (b.drop 8)) =
      (octets n).E fun r => (octets 8).E fun a => G (fun t => t < 64 && bit a t) r := by
  rw [octets, iid_add, E_comm]
  refine E_congr _ fun r => E_congr_supp fun a ha => ?_
  have l := (octets_supp ha).1
  rw [List.drop_left' l]
  refine congrArg (G · r) (funext fun t => ?_)
  by_cases c : t < 64
  · rw [bit, bit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
  · simp [c]
theorem dot_cut (σ : Nat → Bool) {xs : List Int} (h : xs.length ≤ 64) : dot (fun t => t < 64 && σ t) xs = dot σ xs :=
  dot_congr _ fun t ht => by simp [show t < 64 by omega]
end MlDsa.Complete
