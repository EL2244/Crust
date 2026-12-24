import Refine.Yedoma.Proof.Forms.Rounding
import Refine.Yedoma.Proof.Batch.FollowHot
/-! # The forms of digits, vectors and masks -/
namespace Refine.Yedoma.Proof.Forms
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play Classical
open _root_.ExactSeeds (Fp)
open _root_.ExactSeeds.Lines (oneHot)
open Pieces (number)
open Batch

theorem p_zero : (1021 : Fp) = 0 := by exact_mod_cast ZMod.natCast_self 1021
theorem digit_form (k : Code) (v part : ℕ) (h : part < 1024) : (digitOf k v part : Fp) = v + k.offset 10 + 3 - part := by
  simp only [digitOf, Code.shortConstant, ZMod.natCast_mod, Nat.cast_add]
  rw [Nat.cast_sub (by omega)]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, p_zero]; ring

theorem row_form {b n k l : ℕ} {points : List (List ℕ)} {row : List ℕ} (hp : points.length = 2 ^ b - 1) (hk : k < 2 ^ b) (hl : l < n) (V : Fp)
    (hV : ∀ e < points.length, ((points[e]!)[l]! : Fp) = V ^ (e + 1)) (e : evaluate points (lagrange (2 ^ b))[k]! n = some row) :
    (row[l]! : Fp) = oneHot b V k := by
  obtain ⟨-, rfl⟩ := given_eq.1 e
  have w : ∀ i < 2 ^ b, ((((lagrange (2 ^ b))[k]!)[i]! : ℕ) : Fp) = (Lagrange.basis (Finset.range (2 ^ b)) (fun j => (j : Fp)) k).coeff i := fun i hi => by
    simp [lagrange, hk, hi]
  have pos : 2 ^ b = points.length + 1 := by have := Nat.one_le_two_pow (n := b); omega
  rw [getElem!_pos _ l (by simpa using hl), List.getElem_map, List.getElem_range, ZMod.natCast_mod, oneHot]
  conv => rhs; arg 1; rw [pos]
  rw [Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum, w 0 (by omega), pow_zero, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [Nat.cast_mul, hV i hi, w _ (by omega), mul_comm]

theorem hot_form [Engine] (b : Mind) (r hot r') (e : b.hot r = some (hot, r')) : hot.length = 3 * b.p.slots ∧ ∀ i < hot.length, ∀ powers n points,
    b.powersAt i r = some ((powers, n), r) → powers.mapM (residues 1021) r = some (points, r) → powers.length = 2 ^ (4 + i % 3) - 1 →
    hot[i]!.length = 2 ^ (4 + i % 3) * n ∧ ∀ l < n, ∀ V : Fp, (∀ e < powers.length, ((points[e]!)[l]! : Fp) = V ^ (e + 1)) →
      ∀ k < 2 ^ (4 + i % 3), ((hot[i]!)[k * n + l]! : Fp) = oneHot (4 + i % 3) V k := by
  obtain ⟨h1, h2⟩ := at_range (Still.all (fun i => (still_powersAt b i).bind fun _ => (Still.mapM (still_residues _) _).bind fun _ => .may _) e)
  refine ⟨h1, fun i hi powers n points e1 e2 hp => ?_⟩
  have := h2 i hi
  simp only [run_bind', e1, e2, Option.bind_some] at this
  obtain ⟨rows, e3, e4⟩ := Option.map_eq_some_iff.1 (run_may.1 this).1
  rw [getElem!_pos hot i hi, ← show rows.flatten = hot[i] from e4]
  rw [show 16 * 2 ^ (i % 3) = 2 ^ (4 + i % 3) by rw [pow_add]; rfl] at e3
  have all := all_some e3
  have len : rows.length = 2 ^ (4 + i % 3) := by rw [← all.length_eq]; simp [lagrange]
  have each : ∀ y ∈ rows, y.length = n := fun y m => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    exact (evaluate_facts ((List.forall₂_iff_get.1 all).2 j (all.length_eq ▸ hj) hj)).1
  refine ⟨by rw [flatten_length each, len], fun l hl V hV k hk => ?_⟩
  have lp := mapM_length e2
  rw [flatten_get each (len ▸ hk) hl]
  refine row_form (lp ▸ hp) hk hl V (lp ▸ hV) ?_
  have := (List.forall₂_iff_get.1 all).2 k (all.length_eq ▸ len ▸ hk) (len ▸ hk)
  rwa [getElem!_pos _ k (all.length_eq ▸ len ▸ hk), getElem!_pos rows k (len ▸ hk)]

theorem vectors_form (b : Mind) (y x a i size hot out) (e : out ∈ b.vectors y x a i size hot) (z) (hz : z ∈ x.digits[i]?) (j)
    (hj : j < (shape x.kind).slots) : let lane := j * x.count + a
    let table := hot[b.vectorOf x z lane]!
    ∃ θ ∈ number y z.theta lane, ∀ k < size, out[j * size + k]! = table[(k ^^^ θ) * (table.length / 2 ^ z.bits) + z.place[lane]!]! := by
  simp only [Mind.vectors, Option.mem_def, show x.digits[i]? = some z from hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
    Option.map_eq_map, Option.map_eq_some_iff] at e
  obtain ⟨-, -, rows, e, rfl⟩ := e
  obtain ⟨h1, h2⟩ := at_range (all_some e)
  have one : ∀ j (hj : j < rows.length), ∃ θ ∈ number y z.theta (j * x.count + a), rows[j].length = size ∧ ∀ k < size,
      rows[j][k]! = (hot[b.vectorOf x z (j * x.count + a)]!)[(k ^^^ θ) * ((hot[b.vectorOf x z (j * x.count + a)]!).length / 2 ^ z.bits) +
        z.place[j * x.count + a]!]! := fun j hj => by
    have := h2 j hj
    simp only [Option.bind_eq_some_iff] at this
    obtain ⟨table, e1, θ, e2, place, e3, e4⟩ := this
    obtain ⟨g1, g2⟩ := at_range (all_some e4)
    refine ⟨θ, e2, g1, fun k hk => ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, e1, e3, Option.getD_some, g2 k (g1 ▸ hk), List.getElem?_eq_getElem (g1 ▸ hk)]
  obtain ⟨θ, e1, -, e2⟩ := one j (h1 ▸ hj)
  refine ⟨θ, e1, fun k hk => ?_⟩
  rw [flatten_get (n := size) (fun y m => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m; exact (one j hj).choose_spec.2.1) (h1 ▸ hj) hk,
    getElem!_pos rows j (h1 ▸ hj), e2 k hk]

theorem mask_form [Engine] (b : Mind) (s l x a hot zeta r y r') (e : b.near s l x a hot zeta r = some (y, r')) (j) (hj : j < (shape x.kind).slots) :
    (zeta[l.maskOf[x.start + j * x.count + a]!]! : Fp) + b.p.codeOf.offset 10 = -y.zeta[j]! - if x.kind = .Low then 516 else 514 := by
  simp only [Mind.near, run_bind, run_may, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, _, -, _, _, -, _, _, -, _, _, -, _, _, -, _, _, -, ⟨_, -, _, -, z, e, _, -, _, -, rfl⟩, -⟩ := e
  obtain ⟨h1, h2⟩ := at_range (all_some e)
  have := h2 j (h1 ▸ hj)
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at this
  obtain ⟨i, e1, v, e2, e3⟩ := this
  simp only [List.getElem!_eq_getElem?_getD, e1, e2, Option.getD_some, List.getElem?_eq_getElem (h1 ▸ hj), ← e3, ZMod.natCast_mod]
  rw [Nat.cast_sub (Nat.mod_lt _ (by omega)).le]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat, Code.shortConstant, p_zero]
  cases x.kind <;> simp [maskConstant] <;> ring
end Forms

open Forms in
theorem slotForms : SlotForms := ⟨digit_form, fun b r hot r' e => hot_form b r hot r' e,
  fun b y x a i size hot out e z hz j hj => vectors_form b y x a i size hot out e z hz j hj,
  fun b s l x a hot zeta r y r' e j hj => mask_form b s l x a hot zeta r y r' e j hj⟩

end Refine.Yedoma.Proof
