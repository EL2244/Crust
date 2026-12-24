import Seed.Proof.MlKem
import Seed.Statement.Keys
/-! # The signs of the values a trade places with uniform bits

The map resign keeps each square, gives the used values a the signs that the bits name, and keeps their old signs as
bits. It undoes itself, so the secret has the law of cbd beside the squares. -/
noncomputable section
namespace Seed.Keys
open Classical Finset

theorem cbd_form (b : Fin 8192 → Bool) : cbd b = fun t i k =>
    ((b (slot t i k 0)).toNat + (b (slot t i k 1)).toNat - (b (slot t i k 2)).toNat - (b (slot t i k 3)).toNat : Zp) := by
  delta cbd; refine (Seal.wrap_eq _).trans ?_
  funext t i k
  refine (MlKem.SamplePolyCBD_form _ k).trans ?_
  have e (u h) (j : Fin 4) (hu : u = 4 * k.val + j) : b ⟨1024 * (4 * t + i) + u, h⟩ = b (slot t i k j) :=
    congrArg b (Fin.ext (by simp only [slot]; omega))
  simp only [Vector.getElem_ofFn]
  rw [e (4 * k) _ 0 rfl, e (4 * k + 1) _ 1 rfl, e (4 * k + 2) _ 2 rfl, e (4 * k + 3) _ 3 rfl]
attribute [eqns cbd_form] cbd

theorem share_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    share (fun z => E (e z)) = share E := by
  unfold share
  rw [Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)

theorem share_eq {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    share E = #{z | E z} / Fintype.card Ω := by
  unfold share
  congr

theorem share_invol {Ω : Type} [Fintype Ω] (f : Ω → Ω) (hf : ∀ z, f (f z) = z) (E : Ω → Prop) :
    share (fun z => E (f z)) = share E := share_equiv (Function.Involutive.toPerm f hf) E

theorem share_fst {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] [Nonempty Ω'] (E : Ω → Prop) :
    share (fun z : Ω × Ω' => E z.1) = share E := by
  unfold share
  have h : (univ.filter fun z : Ω × Ω' => E z.1) = (univ.filter E) ×ˢ univ := by ext z; simp
  have h0 : (Fintype.card Ω' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [h, card_product, Fintype.card_prod, card_univ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ h0]

theorem root_spec {x : Zp} (hx : x ≠ 0) :
    1 ≤ (root (x * x)).val ∧ (root (x * x)).val ≤ 1664 ∧ root (x * x) * root (x * x) = x * x := by
  refine epsilon_spec (p := fun r : Zp => 1 ≤ r.val ∧ r.val ≤ 1664 ∧ r * r = x * x) ?_
  have h0 : x.val ≠ 0 := by simpa using hx
  have hl := ZMod.val_lt x
  by_cases h : x.val ≤ 1664
  · exact ⟨x, by omega, h, rfl⟩
  · refine ⟨-x, ?_, ?_, by ring⟩ <;> rw [ZMod.neg_val, if_neg hx] <;> omega

theorem root_ne {x : Zp} (hx : x ≠ 0) : root (x * x) ≠ 0 := fun h => by
  have := (root_spec hx).1
  rw [h] at this
  simp at this

theorem eq_root {x : Zp} (hx : x ≠ 0) : x = root (x * x) ∨ x = -root (x * x) :=
  mul_self_eq_mul_self_iff.1 (root_spec hx).2.2.symm

/-- The sign that the bit b names at the place u: the first two bits of a coefficient add, and the last two subtract. -/
def sg (u : Fin 8192) (b : Bool) : Zp := if (u.val % 4 < 2) = (b = true) then 1 else -1
/-- The bit that names the sign of x at the place u. -/
def bitOf (u : Fin 8192) (x : Zp) : Bool := decide ((u.val % 4 < 2) = (x = root (x * x)))

theorem two_ne : (2 : Zp) ≠ 0 := by decide
theorem ne_neg {r : Zp} (h : r ≠ 0) : -r ≠ r := fun e => h (by
  have : 2 * r = 0 := by linear_combination -e
  exact (mul_eq_zero.1 this).resolve_left two_ne)
theorem sg_sq (u : Fin 8192) (b : Bool) : sg u b * sg u b = 1 := by unfold sg; split_ifs <;> ring
theorem sg_bitOf (u : Fin 8192) {x : Zp} (hx : x ≠ 0) : sg u (bitOf u x) * root (x * x) = x := by
  unfold sg bitOf
  by_cases h : x = root (x * x)
  · rw [if_pos (by by_cases h' : u.val % 4 < 2 <;> simp [h', ← h]), one_mul, ← h]
  · rw [if_neg (by by_cases h' : u.val % 4 < 2 <;> simp [h', h]), neg_one_mul]
    exact ((eq_root hx).resolve_left h).symm
theorem sq_sg (u : Fin 8192) (b : Bool) {x : Zp} (hx : x ≠ 0) :
    sg u b * root (x * x) * (sg u b * root (x * x)) = x * x := by
  linear_combination (root (x * x) * root (x * x)) * sg_sq u b + (root_spec hx).2.2
theorem bitOf_sg (u : Fin 8192) (b : Bool) {x : Zp} (hx : x ≠ 0) : bitOf u (sg u b * root (x * x)) = b := by
  unfold bitOf
  rw [sq_sg u b hx]
  have := ne_neg (root_ne hx)
  unfold sg
  by_cases h' : u.val % 4 < 2 <;> cases b <;> simp [h', this]

/-- The places of the values whose squares g are not 0, in order, if there are enough. -/
def used (g : Fin 8224 → Zp) (h : 8192 ≤ #{u | g u ≠ 0}) : Fin 8192 ↪o Fin 8224 := orderEmbOfCardLe _ h
theorem used_ne {a : Fin 8224 → Zp} (h : 8192 ≤ #{u | (a * a) u ≠ 0}) (j : Fin 8192) : a (used (a * a) h j) ≠ 0 := by
  have := (mem_filter.1 (orderEmbOfCardLe_mem _ h j)).2
  exact fun e => this (by show a (used _ h j) * a (used _ h j) = 0; rw [e, zero_mul])
theorem secret_pos {a : Fin 8224 → Zp} (h : 8192 ≤ #{u | (a * a) u ≠ 0}) : secret a = some fun t i k => 2⁻¹ * ∑ e,
    a (used (a * a) h (slot t i k e)) / root (a (used (a * a) h (slot t i k e)) * a (used (a * a) h (slot t i k e))) :=
  dif_pos h
theorem secret_neg {a : Fin 8224 → Zp} (h : ¬ 8192 ≤ #{u | (a * a) u ≠ 0}) : secret a = none := dif_neg h

/-- The trade on the places of an embedding. -/
def trade (m : Fin 8192 → Fin 8224) (z : (Fin 8224 → Zp) × (Fin 8192 → Bool)) :
    (Fin 8224 → Zp) × (Fin 8192 → Bool) :=
  (Function.extend m (fun j => sg j (z.2 j) * root (z.1 (m j) * z.1 (m j))) z.1, fun j => bitOf j (z.1 (m j)))
def resign (z : (Fin 8224 → Zp) × (Fin 8192 → Bool)) : (Fin 8224 → Zp) × (Fin 8192 → Bool) :=
  if h : 8192 ≤ #{u | (z.1 * z.1) u ≠ 0} then trade (used _ h) z else z

variable {m : Fin 8192 → Fin 8224} {z : (Fin 8224 → Zp) × (Fin 8192 → Bool)}
theorem trade_at (hm : Function.Injective m) (j : Fin 8192) :
    (trade m z).1 (m j) = sg j (z.2 j) * root (z.1 (m j) * z.1 (m j)) := by
  unfold trade
  exact hm.extend_apply (fun j => sg j (z.2 j) * root (z.1 (m j) * z.1 (m j))) z.1 j
theorem trade_sq (hm : Function.Injective m) (h0 : ∀ j, z.1 (m j) ≠ 0) : (trade m z).1 * (trade m z).1 = z.1 * z.1 := by
  funext u
  by_cases hu : ∃ j, m j = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Pi.mul_apply, trade_at hm, sq_sg _ _ (h0 j), Pi.mul_apply]
  · simp only [Pi.mul_apply, trade, Function.extend_apply' _ _ _ hu]
theorem trade_trade (hm : Function.Injective m) (h0 : ∀ j, z.1 (m j) ≠ 0) : trade m (trade m z) = z := by
  refine Prod.ext (funext fun u => ?_) (funext fun j => ?_)
  · by_cases hu : ∃ j, m j = u
    · obtain ⟨j, rfl⟩ := hu
      rw [trade_at hm, trade_at hm, sq_sg _ _ (h0 j)]
      exact sg_bitOf j (h0 j)
    · simp only [trade, Function.extend_apply' _ _ _ hu]
  · show bitOf j ((trade m z).1 (m j)) = z.2 j
    rw [trade_at hm, bitOf_sg _ _ (h0 j)]

theorem resign_sq (z : (Fin 8224 → Zp) × (Fin 8192 → Bool)) : (resign z).1 * (resign z).1 = z.1 * z.1 := by
  unfold resign
  split_ifs with h
  · exact trade_sq (used _ h).injective (used_ne h)
  · rfl
theorem used_congr {g g' : Fin 8224 → Zp} (e : g = g') (h : 8192 ≤ #{u | g u ≠ 0}) (h' : 8192 ≤ #{u | g' u ≠ 0}) :
    used g h = used g' h' := by subst e; rfl
theorem resign_resign (z : (Fin 8224 → Zp) × (Fin 8192 → Bool)) : resign (resign z) = z := by
  have hs := resign_sq z
  by_cases h : 8192 ≤ #{u | (z.1 * z.1) u ≠ 0}
  · have h' : 8192 ≤ #{u | ((resign z).1 * (resign z).1) u ≠ 0} := by rw [hs]; exact h
    rw [resign, dif_pos h', used_congr hs h' h, resign, dif_pos h]
    exact trade_trade (used _ h).injective (used_ne h)
  · have e : resign z = z := dif_neg h
    rw [e, e]

theorem half_sum (b : Fin 8192 → Bool) (t : Fin 2) (i : Fin 4) (k : Fin 256) :
    2⁻¹ * ∑ e, sg (slot t i k e) (b (slot t i k e)) = cbd b t i k := by
  have hm : ∀ e : Fin 4, (slot t i k e).val % 4 = e := fun e => by simp only [slot]; omega
  rw [inv_mul_eq_iff_eq_mul₀ two_ne, Fin.sum_univ_four, cbd]
  simp only [sg, hm]
  cases b (slot t i k 0) <;> cases b (slot t i k 1) <;> cases b (slot t i k 2) <;> cases b (slot t i k 3) <;>
    simp <;> norm_num

/-- After the trade the secret is cbd of the old bits. -/
theorem secret_resign (z : (Fin 8224 → Zp) × (Fin 8192 → Bool)) :
    secret (resign z).1 = (secret z.1).map fun _ => cbd z.2 := by
  have hs := resign_sq z
  by_cases h : 8192 ≤ #{u | (z.1 * z.1) u ≠ 0}
  · have h' : 8192 ≤ #{u | ((resign z).1 * (resign z).1) u ≠ 0} := by rw [hs]; exact h
    rw [secret_pos h', secret_pos h, used_congr hs h' h, Option.map_some]
    refine congrArg some (funext fun t => funext fun i => funext fun k => ?_)
    rw [← half_sum]
    refine congrArg _ (sum_congr rfl fun e _ => ?_)
    rw [resign, dif_pos h, trade_at (used _ h).injective, sq_sg _ _ (used_ne h _),
      mul_div_cancel_right₀ _ (root_ne (used_ne h _))]
  · rw [show resign z = z from dif_neg h, secret_neg h, Option.map_none]

theorem law : Law := fun D => by
  have e : ∀ a : Fin 8224 → Zp, (fun u => a u * a u) = a * a := fun _ => rfl
  simp only [e]
  rw [← share_fst (Ω' := Fin 8192 → Bool), ← share_invol resign resign_resign]
  refine congrArg share (funext fun z => ?_)
  rw [secret_resign, resign_sq]

theorem cbd_range (b : Fin 8192 → Bool) (t : Fin 2) : InRange 2 (cbd b t) := fun i k => by
  rewrite [cbd]; beta_reduce
  cases b (slot t i k 0) <;> cases b (slot t i k 1) <;> cases b (slot t i k 2) <;> cases b (slot t i k 3) <;> decide

theorem secret_range (a : Fin 8224 → Zp) : ∀ y ∈ secret a, ∀ t, InRange 2 (y t) := fun y hy t => by
  have h := secret_resign (resign (a, fun _ => false))
  rw [resign_resign, show secret a = some y from hy] at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h.symm
  exact cbd_range _ t
end Seed.Keys
