import Graupel.Keygen.Program.Proof.Reads
import Graupel.Keygen.Program.Proof.Rings
import Graupel.Keygen.Program.Proof.Fixed
/-! # Given the opened values, the free choices are uniform -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole
namespace Fibres
variable {τ V : ℕ → Fp} {p : Picks} {x y : Cells}

theorem source_bit {c j : ℕ} (hc : c < 6) (hj : j < 44) : Source (free (163200 + 44 * c + j)) := .inr ⟨_, by omega, rfl⟩
theorem bitsOf_one {c j : ℕ} : bitsOf τ V c j = 1 ↔ bit V (free (163200 + 44 * c + j)) τ = 1 := by
  unfold bitsOf bitOf; split <;> simp [*]
theorem places_at (x : Cells) (i : Index) : places x (i.place V) = x (spot (i.place V)) :=
  places_low x (i.place_eq V ▸ (i.named V).1.lt)
/-- On true openings each fixed cell holds the value that the picks give it. -/
theorem own (h : Truly τ V) (T : Tests V) : ∀ i : Index, τ (i.place V) = i.new V (picks V τ)
  | .sign n => own_sign h.toOpened T.1 (.inr ⟨n, by omega, rfl⟩)
  | .thin t => own_sign h.toOpened T.1 (.inl ⟨_, by omega, by omega, rfl⟩)
  | .trit i => own_turn h.toOpened T i.2
  | .bare _ | .coin .. | .key _ | .keys .. => rfl
  | .test z j => by
    obtain ⟨c6, g⟩ := chosen_good z.2 T.two
    have lt : numeral (bitsOf τ V (chosen V z)) 22 < Moulin.P := by
      by_contra n
      rw [h.good _ c6, h.toOpened.good T.1 c6, if_neg n] at g
      exact zero_ne_one g
    have o : told V .masked z - (picks V τ).made.tested z = (numeral (bitsOf τ V (chosen V z)) 22 : ℕ) := by
      rw [h.sums z z.2, ← h.toOpened.tested T z, ← h.toOpened.number T.1 c6, value, Pi.add_apply, add_sub_cancel_left]
    rw [Index.new, o, ZMod.val_cast_of_lt lt, numeral, testBit_sum bitsOf_le, Index.place, own_sign h.toOpened T.1 (source_bit c6 j.2)]
    simp only [bitsOf_one, j.2, true_and]

/-- y takes the values for the picks p, agrees with x at the other cells that are no masks, and has true masked openings. -/
structure Moved (V : ℕ → Fp) (p : Picks) (x y : Cells) : Prop where
  new : ∀ i : Index, places y (i.place V) = i.new V p
  rest : ∀ s, (¬ ∃ a, Masks a ∧ s = spot a) → (¬ ∃ i : Index, spot (i.place V) = s) → y s = x s
  masked : Masked (places y) V
theorem exists_moved (two : 2 ≤ (goods V).length) (p : Picks) (x : Cells) : ∃ y, Moved V p x y := by
  obtain ⟨y, a, b⟩ := solve_exists V (Function.extend (fun i : Index => spot (i.place V)) (Index.new V p) x)
  refine ⟨y, fun i => ?_, fun s m n => by rw [a s m, Function.extend_apply' _ _ _ n], b⟩
  rw [places_at, a _ (i.place_eq V ▸ (i.named V).1.bare (i.named V).2), (place_inj two).extend_apply]

variable (m : Moved V p x y) (T : Tests V)
include m
theorem Moved.other {c j : ℕ} (hc : c < 6) (hj : j < 44) (n : ¬ ∃ z : Fin 2, chosen V z = c) :
    places y (free (163200 + 44 * c + j)) = places x (free (163200 + 44 * c + j)) := by
  obtain ⟨a, b⟩ := free_stays (V := V) (n := 163200 + 44 * c + j) (.inr ⟨by omega, by omega, fun z e => n ⟨z, by omega⟩⟩)
  rw [places_low y (free_lt (by omega)), places_low x (free_lt (by omega)), m.rest _ a b]
include T
theorem Moved.number (z : Fin 2) : numeral (bitsOf (places y) V (chosen V z)) 22 = (told V .masked z - p.made.tested z).val := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [numeral, testBit_sum bitsOf_le]
  by_cases hj : j < 44
  · rw [← bit_signed T.1 (source_bit (chosen_lt V z) hj) (places_one y) (m.new (.test z ⟨j, hj⟩))]
    simp only [bitsOf_one, hj, true_and]
  · rw [Nat.testBit_lt_two_pow ((ZMod.val_lt _).trans_le ((by decide : Moulin.P ≤ 2 ^ 44).trans (Nat.pow_le_pow_right two_pos (by omega))))]
    exact decide_eq_false (by omega)
theorem Moved.opened (h : Opened (places x) V) : Opened (places y) V where
  one := places_one y
  products := places_prod y
  masked := m.masked
  cubes i hi := by
    rw [show places y (twin (153728 + i) 1) = _ from m.new (.trit ⟨i, hi⟩), Index.new, mul_pow, turn_cube, root_cube T hi, mul_one]
  sq a s := by
    obtain ⟨t, h1, h2, rfl⟩ | ⟨n, hn, rfl⟩ := id s
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
      exact signed_sq T.1 s (m.new (.thin ⟨t, by omega⟩))
    by_cases lo : n < 163200
    · exact signed_sq T.1 s (m.new (.sign ⟨n, lo⟩))
    obtain ⟨c, j, hj, rfl⟩ : ∃ c j, j < 44 ∧ n = 163200 + 44 * c + j := ⟨(n - 163200) / 44, (n - 163200) % 44, by omega, by omega⟩
    by_cases g : ∃ z : Fin 2, chosen V z = c
    · obtain ⟨z, rfl⟩ := g
      exact signed_sq T.1 s (m.new (.test z ⟨j, hj⟩))
    · rw [m.other (by omega) hj g, h.sq _ s]
theorem Moved.picks (o : Opened (places y) V) : picks V (places y) = p :=
  Prod.ext (funext fun n => bit_signed T.1 (.inr ⟨n, by omega, rfl⟩) o.one (m.new (.sign n))) <|
  Prod.ext (funext fun t => bit_signed T.1 (.inl ⟨_, by omega, by omega, rfl⟩) o.one (m.new (.thin t))) <|
  Prod.ext (funext fun i => trit_turn o T i.2 (m.new (.trit i))) <| Prod.ext (funext fun k => m.new (.bare k)) <|
  Prod.ext (funext₂ fun r k => m.new (.coin r k)) <| Prod.ext (funext fun l => m.new (.key l)) (funext₂ fun r l => m.new (.keys r l))
theorem Moved.truly (h : Truly (places x) V) : Truly (places y) V := by
  have o := m.opened T h.toOpened
  refine ⟨o, fun c hc => ?_, fun z hz => ?_⟩
  · rw [o.good T.1 hc]
    by_cases g : ∃ z : Fin 2, chosen V z = c
    · obtain ⟨z, rfl⟩ := g
      rw [m.number T, if_pos (ZMod.val_lt _), (chosen_good z.2 T.two).2]
    · rw [h.good c hc, h.toOpened.good T.1 hc, numeral, numeral, sum_congr rfl fun j hj => ?_]
      simp only [bitsOf, bitOf, bit, unit, cell, Pi.smul_apply, Pi.add_apply, places_one, m.other hc (mem_range.1 hj) g]
  · rw [value, Pi.add_apply, o.number T.1 (chosen_lt V z), m.number T ⟨z, hz⟩, o.tested T ⟨z, hz⟩, m.picks T o, ZMod.natCast_zmod_val,
      add_sub_cancel]
end Fibres
open Fibres

theorem fibres {V : ℕ → Fp} (T : Tests V) (J : Cells → Prop)
    (hJ : ∀ x y, (∀ a, Idle a → x (spot a) = y (spot a)) → J x → J y) (some : ∃ x, Truly (places x) V ∧ J x) :
    (given (unif Cells) fun x => Truly (places x) V ∧ J x).map (fun x => picks V (places x)) = unif Picks := by
  choose f hf using exists_moved T.two
  refine given_map some f (fun p x h => ⟨⟨(hf p x).truly T h.1, hJ x _ ?_ h.2⟩, (hf p x).picks T ((hf p x).opened T h.1.toOpened)⟩)
    fun p x y hx hy e e' => solve_unique hx.1.masked hy.1.masked fun s m => ?_
  · rintro _ ⟨n, h1, h2, rfl⟩
    obtain ⟨a, b⟩ := free_stays (V := V) (.inl ⟨h1, h2⟩)
    exact ((hf p x).rest _ a b).symm
  · by_cases c : ∃ i : Index, spot (i.place V) = s
    · obtain ⟨i, rfl⟩ := c
      rw [← places_at x, ← places_at y, own hx.1 T, own hy.1 T, e]
    · rw [← (hf p x).rest s m c, e', (hf p y).rest s m c]
end Graupel.Keygen.Program
