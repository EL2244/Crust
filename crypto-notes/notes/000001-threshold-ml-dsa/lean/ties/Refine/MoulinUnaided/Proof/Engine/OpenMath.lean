import Refine.MoulinUnaided.Proof.Engine.OpenCut
import Moulin.Proof.Engine.FactsCong
/-! # The maps and sides of the opening claims as elements of O -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings
variable {G : Setup} (D : Scene G)

/-- Lane l's weights on ciphertext k, and digit d of its weights on pair p. -/
def single (l : ℕ) (k : Fin 176) : O := uncell fun c => 16384 * (nth D.lane l).1.1 (.inl (k, c))
def weight (l : ℕ) (p : Fin 192) : O := uncell fun c => 16384 * (nth D.lane l).1.1 (.inr (p, c))
def digit (l d : ℕ) (p : Fin 192) : O := onCo (dg d) (weight D l p)
/-- The factors of lk and sk for pair p. -/
def both (p : Fin 192) : O := D.dot p D.s.a D.s.a
def crossed (p : Fin 192) : O := D.dot p D.ct D.s.a + D.dot p D.s.a D.ct
/-- Minus map number e: M_lk of claim e / 2 for an even e, and M_sk for an odd one. -/
def mapAt (e : ℕ) : O := ∑ p ∈ D.pairs, digit D (e / 16) (e / 2 % 8) p * (if e % 2 = 0 then both D p else crossed D p) +
  if e % 16 = 1 then ∑ k ∈ D.cts, single D (e / 16) k * D.s.a k else 0
def MapsAre (r : ring.residues.Residues) : Prop := Residues r .Q1 (48 * 16384) fun n => refl (co (mapAt D (n / 16384))) (n % 16384)
variable {D}
theorem weigh_eq (l d : ℕ) (J ph) : D.weigh l d J ph =
    Moulin.Engine.fold (∑ p ∈ D.pairs, digit D l d p * J p + if d = 0 then ∑ k ∈ D.cts, single D l k * ph k else 0) := rfl
theorem weigh_maps {c : ℕ} (lk sk : O) : D.weigh (c / 8) (c % 8) (D.J sk fun _ => lk) (fun k => -(D.s.a k * sk)) =
    Moulin.Engine.fold (-(mapAt D (2 * c) * lk + mapAt D (2 * c + 1) * sk)) := by
  rw [weigh_eq, mapAt, mapAt, show 2 * c / 16 = c / 8 by omega, show (2 * c + 1) / 16 = c / 8 by omega, show 2 * c / 2 = c by omega,
    show (2 * c + 1) / 2 = c by omega, if_neg (show ¬ 2 * c % 16 = 1 by omega), if_congr (show (2 * c + 1) % 16 = 1 ↔ c % 8 = 0 by omega) rfl rfl]
  simp only [show 2 * c % 2 = 0 by omega, show ¬ (2 * c + 1) % 2 = 0 by omega, if_true, if_false, add_zero, add_mul, sum_mul, neg_add,
    ← sum_neg_distrib, ← add_assoc, ← sum_add_distrib]
  refine congrArg Moulin.Engine.fold (congrArg₂ _ (sum_congr rfl fun p _ => ?_) ?_)
  · simp only [Scene.J, Scene.dot, Scene.quad, both, crossed]; ring
  · split_ifs
    · rw [sum_mul, ← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
    · simp
theorem co_mul_one (x y : O) {k : ℕ} (hk : k < 16384) : co (x * y) k = nega 16384 (co x) (co y) k := by
  simpa using co_mul (d := 1) (.inl rfl) (In_all x) (In_all y) (k := k) (by simpa using hk)
theorem co_fold (x : O) {r : ℕ} (hr : r < 128) : co (Moulin.Engine.fold x) (128 * r) = co x (128 * r) := by
  rw [Moulin.Engine.fold, co_strand (by decide), if_pos ⟨Dvd.intro _ rfl, by omega⟩, add_zero]
theorem fold_sum (s : Finset ℕ) (f : ℕ → O) : Moulin.Engine.fold (∑ i ∈ s, f i) = ∑ i ∈ s, Moulin.Engine.fold (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ext_co fun i _ => by rw [sum_empty, sum_empty, Moulin.Engine.fold, co_strand (by decide), co_zero, co_zero, ite_self]
  | insert a s h ih => rw [sum_insert h, sum_insert h, fold_add, ih]
/-- The parts of a reflected element meet those of a factor in part 0 of minus their product. -/
theorem parts_meet (x y : O) {r : ℕ} (hr : r < 128) : ∑ t ∈ range 128, nega 128 (fun u => refl (co x) (128 * u + t))
    (fun u => co y (128 * u + t)) r = -co (x * y) (128 * r) := by
  have e : x * y = ∑ t ∈ range 128, strand 128 t y * (Z ^ t * x) := by
    conv_lhs => rw [← sum_strand (d := 128) (by decide) y, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [← co_fold _ hr, e, fold_sum, co_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  rw [fold_mul (In_strand (by decide) t y), ← co_neg, mul_comm, ← neg_mul,
    co_mul (d := 128) (.inr (.inr rfl)) ((In_fold _).neg (by decide)) (In_strand (by decide) t y) (by simpa using hr)]
  refine nega_congr (fun u hu => ?_) (fun u hu => ?_) hr
  · have hu : u < 128 := hu
    rw [co_neg, co_fold _ hu, co_Z_pow_mul (by omega) _ (by omega), refl, show (128 * u + t) / 128 * 128 = 128 * u by omega,
      show (128 * u + t) % 128 = t by omega]
    split_ifs with c
    · rfl
    · rw [neg_neg, show 128 * u + 16384 - t = 16384 - t by omega]
  · have hu : u < 128 := hu
    rw [co_strand (by decide), if_pos ⟨Dvd.intro _ rfl, by omega⟩]
theorem matVec_one (x y : ℕ → ℤ) {i : ℕ} (hi : i < 16384) : matVec 16384 1 x y i = nega 16384 x y i := by
  simp [matVec, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
theorem nega_add_right (d : ℕ) (x y z : ℕ → ℤ) (a : ℤ) (k : ℕ) :
    nega d x (fun i => y i + a * z i) k = nega d x y k + a * nega d x z k := by
  simp only [nega, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> ring
theorem nega_zero_left {d k : ℕ} {x : ℕ → ℤ} (y : ℕ → ℤ) (h : ∀ i < d, x i = 0) : nega d x y k = 0 :=
  sum_eq_zero fun i hi => by rw [h i (mem_range.1 hi)]; simp
theorem join_sum {ι : Type} (s : Finset ι) (g : ℕ) (f : ι → ℕ → ℤ) : join g (fun m => ∑ p ∈ s, f p m) = ∑ p ∈ s, join g (f p) := by
  unfold join; split <;> simp only [sum_add_distrib, mul_sum]
/-- Sums on limbs join to the product modulo prime g. -/
theorem join_nega (x y : O) {g i : ℕ} (hg : g < 4) (hi : i < 16384) :
    join g (fun m => nega 16384 (co x) (limbOf (co y) m) i) ≡ co (x * y) i [ZMOD prime g] := by
  have e : join g (fun m => nega 16384 (co x) (limbOf (co y) m) i) = nega 16384 (co x) (fun j => join g (limbOf (co y) · j)) i := by
    interval_cases g <;> simp only [join, nega_add_right]
  rw [e, co_mul_one _ _ hi]
  exact nega_modEq (fun _ _ => .refl _) (fun j _ => join_limbs _ hg j ▸ bmod_modEq _ _) hi
theorem thirds_nega (x y : ℕ → ℤ) (k : ℕ) : nega 16384 x y k = ∑ m ∈ range 3, nega 16384 x (fun i => third m (y i)) k * 2 ^ (40 * m) := by
  have e : y = fun i => (third 0 (y i) + 2 ^ 40 * third 1 (y i)) + 2 ^ 80 * third 2 (y i) := funext fun i => by simp only [third]; omega
  conv_lhs => rw [e, nega_add_right, nega_add_right]
  simp only [sum_range_succ, sum_range_zero]; ring
theorem third_le {x : ℤ} (h : |x| ≤ 2 ^ 118) (m : ℕ) : |third m x| ≤ 2 ^ 40 := by
  rw [abs_le] at h ⊢; unfold third; split <;> omega
theorem co_uncell (w : Cell → Fp) {j : ℕ} (hj : j < 16384) : co (uncell fun c => 16384 * w c) j =
    (∑ c : Fin 16384, w c * 15719429494184⁻¹ ^ ((2 * c.val + 1) * j)).valMinAbs := by
  have u : (16384 : Fp) ≠ 0 := by show (16384 : ZMod 16476570255361) ≠ 0; decide
  rw [uncell, co_poly, if_pos ⟨one_dvd _, by simpa using hj⟩, Nat.div_one]
  simp only [mul_assoc, ← mul_sum, inv_mul_cancel_left₀ u]
theorem val_le (z : Fp) : |z.valMinAbs| ≤ 2 ^ 43 := by
  have := ZMod.natAbs_valMinAbs_le z
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (by decide)
theorem co_digit (l d : ℕ) (p : Fin 192) {j : ℕ} (hj : j < 16384) : co (digit D l d p) j = dg d (co (weight D l p) j) := by
  rw [digit, co_onCo, if_pos hj]
theorem cap_one : cap 1 = 864691128454373376 := by simp [cap, aux]
theorem cap_two : 2 ^ 120 + 2 ^ 100 ≤ cap 2 := by simp [cap, aux, prod_range_succ]
theorem abs_sum_le {ι : Type} (s : Finset ι) (f : ι → ℤ) {b : ℤ} {n : ℕ} (hs : #s ≤ n) (hb : 0 ≤ b) (h : ∀ i ∈ s, |f i| ≤ b) :
    |∑ i ∈ s, f i| ≤ n * b :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans (by rw [nsmul_eq_mul]; gcongr))
theorem abs_co_le {x : O} {b : ℕ} (h : size x ≤ b) (i : ℕ) : |co x i| ≤ b := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast (Moulin.Engine.natAbs_le_size x i).trans h
theorem centred_le (x : ℤ) (g : ℕ) : |Int.bmod x (prime g)| ≤ 2 ^ 49 := by
  have := bmod_half x (show prime g % 2 = 1 by unfold prime; split <;> rfl)
  have : (prime g : ℤ) < 2 ^ 50 := by exact_mod_cast prime_range.2
  omega
end Refine.MoulinUnaided.Engine.Op
