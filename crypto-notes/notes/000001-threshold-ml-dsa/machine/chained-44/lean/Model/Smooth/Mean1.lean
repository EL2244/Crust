import Model.Smooth.PD
set_option linter.unusedSectionVars false
namespace Sm.MeanAux
open Lean.Grind Sig Sig.Exp Sm
attribute [local instance] Semiring.natCast Ring.intCast

theorem ones_zero (T : Nat → Nat) : ones 0 T = 0 := rfl
theorem ones_succ (n : Nat) (T : Nat → Nat) : ones (n + 1) T = ones n T + T n := rfl

attribute [local irreducible] sumTo

theorem ivT {p : Prop} {_ : Decidable p} (h : p) : (iv p : ℝ) = 1 := if_pos h
theorem ivF {p : Prop} {_ : Decidable p} (h : ¬ p) : (iv p : ℝ) = 0 := if_neg h
theorem iv_nn (p : Prop) {_ : Decidable p} : (0 : ℝ) ≤ iv p := Noise.iv_nonneg p
theorem iv_iff {p r : Prop} {_ : Decidable p} {_ : Decidable r} (h : p ↔ r) : (iv p : ℝ) = iv r := by
  by_cases hp : p
  · rw [ivT hp, ivT (h.1 hp)]
  · rw [ivF hp, ivF (fun hr => hp (h.2 hr))]

theorem iv_all (n : Nat) {P : Nat → Prop} {_ : DecidablePred P} {r : Prop} {_ : Decidable r}
    (hr : r ↔ ∀ k, k < n → P k) : prodTo n (fun k => (iv (P k) : ℝ)) = iv r := by
  by_cases h : ∀ k, k < n → P k
  · rw [ivT (hr.2 h), prodTo_congr (g := fun _ => 1) (fun k hk => ivT (h k hk)), prodTo_one]
  · rw [ivF (fun a => h (hr.1 a))]
    have : ∃ k, k < n ∧ ¬ P k := Classical.byContradiction fun hc =>
      h fun k hk => Classical.byContradiction fun hn => hc ⟨k, hk, hn⟩
    obtain ⟨k, hk, hn⟩ := this
    exact prodTo_eq_zero hk (ivF hn)

theorem prod_sel (n : Nat) (T : Nat → Nat) (hT : ∀ k, k < n → T k < 2) (Q : ℝ) :
    prodTo n (fun k => if T k = 1 then Q else 1) = Q ^ ones n T := by
  induction n with
  | zero => rw [prodTo_zero, ones_zero, Semiring.pow_zero]
  | succ n ih =>
    rw [prodTo_succ, ih (fun k hk => hT k (by omega)), ones_succ]
    have := hT n (by omega)
    by_cases h : T n = 1
    · rw [if_pos h, h, Semiring.pow_succ]
    · rw [if_neg h, show T n = 0 by omega, Nat.add_zero, Semiring.mul_one]

theorem prod_ones (n : Nat) (T : Nat → Nat) (hT : ∀ k, k < n → T k < 2) (Q : ℝ) {P : Nat → Prop} {_ : DecidablePred P}
    {r : Prop} {_ : Decidable r} (hr : r ↔ ∀ k, k < n → T k = 1 → P k) :
    prodTo n (fun k => if T k = 1 then Q * iv (P k) else 1) = Q ^ ones n T * iv r := by
  rw [← iv_all n (P := fun k => T k = 1 → P k) hr, ← prod_sel n T hT Q, ← prodTo_mul]
  · apply prodTo_congr; intro k _
    by_cases h : T k = 1
    · rw [if_pos h, if_pos h, iv_iff (p := T k = 1 → P k) (r := P k) ⟨fun f => f h, fun a _ => a⟩]
    · rw [if_neg h, if_neg h, ivT (fun a => absurd a h), Semiring.mul_one]
  · exact fun _ => Classical.propDecidable _

theorem cancel {R X A B : ℝ} (hR : 0 < R) (e : R * X * A = R * B) : X * A = B := by
  have hi := Field.mul_inv_cancel (a := R) (by grind)
  have : X * A = R * X * A * R⁻¹ := by grind
  rw [this, e]; grind

variable {α : Type}

theorem hasSum_iv {S P : α → Prop} {_ : DecidablePred P} {f : α → ℝ} {s : ℝ}
    (h : HasSum (fun a => S a ∧ P a) f s) : HasSum S (fun a => iv (P a) * f a) s := by
  have h1 : HasSum (fun a => S a ∧ P a) (fun a => iv (P a) * f a) s :=
    h.congr (fun _ => Iff.rfl) (fun a ha => by rw [ivT ha.2, Semiring.one_mul])
  refine h1.of_supp (fun a ha => Or.inl ha.1) (fun a ha => ?_)
  by_cases hp : P a
  · exact Or.inl ⟨ha, hp⟩
  · exact Or.inr (by rw [ivF hp, Semiring.zero_mul])

theorem hasSum_avg {S : α → Prop} (N : Nat) {F : Nat → α → ℝ} {g : Nat → ℝ}
    (h : ∀ u, u < N → HasSum S (F u) (g u)) :
    HasSum S (fun a => Noise.avg N (fun u => F u a)) (Noise.avg N g) := by
  have := (hasSum_sumTo N h).mul_right (Noise.inv_nonneg' (Noise.cast_nonneg (K := ℝ) N))
  rw [Noise.avg_eq]
  exact this.congr (fun _ => Iff.rfl) (fun a _ => (Noise.avg_eq N (fun u => F u a)).symm)

theorem hasSum_avgVec' {S : α → Prop} (N : Nat) : ∀ (m : Nat) {F : (Nat → Nat) → α → ℝ} {g : (Nat → Nat) → ℝ},
    (∀ U, HasSum S (F U) (g U)) →
      HasSum S (fun a => Noise.avgVec N m (fun U => F U a)) (Noise.avgVec N m g)
  | 0, _, _, h => h _
  | m + 1, F, g, h => hasSum_avg N (fun u _ => hasSum_avgVec' N m (F := fun U => F (Noise.vcons u U))
      (g := fun U => g (Noise.vcons u U)) (fun _ => h _))

variable {p : Nat} [NeZero p]

theorem count_ZP : HasSum All (fun _ : ZP p => (1 : ℝ)) (p : ℝ) := by
  have h := hasSum_range p (f := fun _ => (1 : ℝ)) (fun _ _ => by grind)
  rw [sumTo_const, Semiring.mul_one] at h
  refine (hasSum_bij (S := All) (f := fun _ : ZP p => (1 : ℝ)) (T := fun i => i < p) ZP.ofNat (fun _ _ => trivial)
    (fun b b' hb hb' e => ?_) (fun a _ => ⟨a.val, a.val_lt, ZP.ofNat_val a⟩)).1 h
  have := congrArg ZP.val e
  rwa [ZP.val_ofNat, ZP.val_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at this

theorem cast_pos' : (0 : ℝ) < (p : ℝ) := Noise.cast_pos (Nat.pos_of_ne_zero (NeZero.ne p))

theorem count_coord {n k : Nat} (hk : k < n) :
    HasSum (fun x : Nat → ZP p => Supp n x ∧ x k = 0) (fun _ => (1 : ℝ)) ((p : ℝ) ^ n * (p : ℝ)⁻¹) := by
  have h1 : HasSum (fun y : Nat → ZP p => Supp n y ∧ All y) (fun _ => (1 : ℝ)) ((p : ℝ) ^ n) :=
    (count_vec n).congr (fun _ => ⟨fun a => ⟨a, trivial⟩, fun a => a.1⟩) (fun _ _ => rfl)
  have h2 := (hasSum_coord hk (P := All) (F := fun _ => (1 : ℝ))).2 h1
  have h3 := (hasSum_sigma (S := fun x : Nat → ZP p => Supp n x ∧ x k = 0) (T := fun x c => All (upd x k c))
    (F := fun _ _ => (1 : ℝ)) (g := fun _ => (p : ℝ)) (fun _ _ => count_ZP)).1 h2
  have hp := cast_pos' (p := p)
  exact (h3.mul_right (Noise.inv_nonneg' (by grind))).congr (fun _ => Iff.rfl)
    (fun _ _ => Field.mul_inv_cancel (by grind))

theorem sum_upd {R : Type} [CommRing R] {n k : Nat} (hk : k < n) (x a : Nat → R) (hx : x k = 0) (c : R) :
    sumTo n (fun l => upd x k c l * a l) = c * a k + sumTo n (fun l => x l * a l) := by
  have e : sumTo n (fun l => upd x k c l * a l)
      = sumTo n (fun l => (if l = k then c * a k else 0) + x l * a l) := by
    apply sumTo_congr; intro l _
    unfold upd
    by_cases h : l = k
    · subst h; rw [if_pos rfl, if_pos rfl, hx]; grind
    · rw [if_neg h, if_neg h]; grind
  rw [e, sumTo_add, sumTo_single n k _ hk (fun i _ h => if_neg h), if_pos rfl]

variable [PrimeMod p]

theorem lin_one (a r : ZP p) (ha : a ≠ 0) : HasSum All (fun c : ZP p => (iv (c * a + r = 0) : ℝ)) 1 := by
  have hi := Field.mul_inv_cancel ha
  have hc : -r * a⁻¹ * a + r = 0 := by grind
  have h1 := hasSum_single (f := fun c : ZP p => (iv (c * a + r = 0) : ℝ)) (-r * a⁻¹) (iv_nn _)
  have e : (iv (-r * a⁻¹ * a + r = 0) : ℝ) = 1 := ivT hc
  rw [e] at h1
  refine h1.of_supp (fun _ _ => Or.inl trivial) (fun c _ => ?_)
  by_cases h : c * a + r = 0
  · exact Or.inl (by grind)
  · exact Or.inr (ivF h)

theorem lin_count_ne {n k : Nat} (hk : k < n) (a : Nat → ZP p) (b : ZP p) (ha : a k ≠ 0) :
    HasSum (fun x : Nat → ZP p => Supp n x ∧ All x) (fun x => (iv (sumTo n (fun l => x l * a l) + b = 0) : ℝ))
      ((p : ℝ) ^ n * (p : ℝ)⁻¹) := by
  refine (hasSum_coord hk (P := All) (F := fun x => (iv (sumTo n (fun l => x l * a l) + b = 0) : ℝ))).1 ?_
  refine (hasSum_sigma (S := fun x : Nat → ZP p => Supp n x ∧ x k = 0) (T := fun x c => All (upd x k c))
    (F := fun x c => (iv (sumTo n (fun l => upd x k c l * a l) + b = 0) : ℝ)) (g := fun _ => (1 : ℝ))
    (fun x hx => ?_)).2 (count_coord hk)
  refine (lin_one (a k) (sumTo n (fun l => x l * a l) + b) ha).congr (fun _ => Iff.rfl) (fun c _ => iv_iff ?_)
  rw [sum_upd hk x a hx.2 c, Semiring.add_assoc]

theorem lin_count_zero {n : Nat} (a : Nat → ZP p) (b : ZP p) (ha : ∀ l, l < n → a l = 0) :
    HasSum (fun x : Nat → ZP p => Supp n x ∧ All x) (fun x => (iv (sumTo n (fun l => x l * a l) + b = 0) : ℝ))
      ((p : ℝ) ^ n * iv (b = 0)) := by
  refine ((count_vec n).mul_right (iv_nn (b = 0))).congr (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩)
    (fun x _ => ?_)
  have e : sumTo n (fun l => x l * a l) = 0 := sumTo_eq_zero (fun l hl => by rw [ha l hl, Semiring.mul_zero])
  rw [Semiring.one_mul]
  exact iv_iff (by rw [e]; constructor <;> intro h <;> grind)

theorem slot_count (a : Nat → ZP p) (b : ZP p) (z : Prop) [Decidable z] (hz : z ↔ ∀ l, l < 4 → a l = 0) :
    HasSum (fun x : Nat → ZP p => Supp 4 x ∧ All x) (fun x => (iv (sumTo 4 (fun l => x l * a l) + b = 0) : ℝ))
      ((p : ℝ) ^ 3 * (if z then (p : ℝ) * iv (b = 0) else 1)) := by
  have hp := cast_pos' (p := p)
  by_cases h : z
  · have := lin_count_zero a b (hz.1 h)
    rw [show (4 : Nat) = 3 + 1 from rfl, Semiring.pow_succ, Semiring.mul_assoc] at this
    rw [if_pos h]; exact this
  · have : ∃ k, k < 4 ∧ a k ≠ 0 := Classical.byContradiction fun hc =>
      h (hz.2 fun l hl => Classical.byContradiction fun hn => hc ⟨l, hl, hn⟩)
    obtain ⟨k, hk, hn⟩ := this
    have := lin_count_ne hk a b hn
    rw [show (4 : Nat) = 3 + 1 from rfl, Semiring.pow_succ, Semiring.mul_assoc,
      Field.mul_inv_cancel (a := (p : ℝ)) (by grind)] at this
    rw [if_neg h]; exact this

end Sm.MeanAux
