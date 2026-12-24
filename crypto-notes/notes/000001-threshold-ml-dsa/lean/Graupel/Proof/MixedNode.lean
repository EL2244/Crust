import Graupel.Proof.MixedAsk
import Quantum.Proof.WalkUnroll
open Compressed Quantum.Deep
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset Matrix Function
namespace Graupel.Proof.Mixed
open Common.Walk Quantum
open Common.Walk.LinkRun (block_all weight_nonneg)
open Quantum.Deep (len Ideal actF Addr Joint answers)
open Quantum.Deep.Walk (test move len_nonneg)
variable {B C Y U A O : Type} [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] [Fintype O]
  {S : Regs} {Rc : Compressed.DB C Y} {c n r k s : ℕ}

structure Fine (Rc : Compressed.DB C Y) (Φ : St B C Y) (c n : ℕ) : Prop where (agrees : Agrees Rc Φ) (thin : Compressed.Thin Rc c Φ) (small : Rc.AtMost n)
theorem own_rare (x x' : C) (y' : Y) (_ : x ≠ x') : (Compressed.chance {y | own x y = own x' y'} : ℝ) ≤ (Fintype.card Y : ℝ)⁻¹ := by
  simp [chance_eq]
theorem moved {f : O → St B C Y → St B C Y} (hM : Moves (fun _ => True) r k (stack f)) {Φ : St B C Y} (h : Fine Rc Φ c n)
    (hs : n + c + r * k ≤ s) : (∀ o, Fine Rc (f o Φ) (c + r * k) n) ∧ ∑ o, nrm (f o Φ) = nrm Φ ∧ ∀ p p',
      √(∑ o, pot (ind (Twin own p p')) Rc (f o Φ)) ≤
        √(pot (ind (Twin own p p')) Rc Φ) + 2 * r * √k * √(2 * s * (Fintype.card Y : ℝ)⁻¹) * √(nrm Φ) := by
  refine ⟨fun o => ⟨fun b g hb => hM.agrees Rc Φ h.agrees (b, o) g hb, fun D hD => hM.thin Rc _ Φ h.thin D fun h0 => hD ?_, h.small⟩,
    (nrm_stack ..).symm.trans (hM.norm Φ), fun p p' => pot_stack _ Rc f Φ ▸ hM.gain _ Rc n c s _ Φ (ind_nonneg _) (Real.sqrt_nonneg _)
      ((block_all Rc).symm ▸ rate_twin own_rare (by positivity) s) h.small hs h.thin⟩
  rw [rho_stack] at h0
  exact (sum_eq_zero_iff_of_nonneg fun _ _ => rho_nonneg ..).1 h0 o (mem_univ o)

def beside (K : (A → U) → Matrix B B ℂ) : Matrix (B × (A → U)) (B × (A → U)) ℂ := fun i i' => if i.2 = i'.2 then K i.2 i.1 i'.1 else 0
theorem beside_app (K : (A → U) → Matrix B B ℂ) (Φ : St (B × (A → U)) C Y) (b Γ h) :
    app (beside K) Φ (b, Γ) h = (K Γ *ᵥ fun b' => Φ (b', Γ) h) b := by
  simp [app, mulVec, dotProduct, beside, Fintype.sum_prod_type]
theorem moves_beside (K : O → (A → U) → Matrix B B ℂ) (h : ∀ Γ, ∑ o, (K o Γ)ᴴ * K o Γ = 1) :
    Moves (fun _ => True) 0 0 (stack fun o => (app (beside (K o)) : St (B × (A → U)) C Y → _)) := by
  refine moves_act _ (Matrix.ext fun i i' => ?_)
  have e := congrFun₂ (h i.2) i.1 i'.1
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, beside, Fintype.sum_prod_type, Prod.ext_iff] at e ⊢
  by_cases u : i.2 = i'.2
  · simp only [u, and_true] at e ⊢
    rw [← e]
    exact sum_congr rfl fun o _ => sum_congr rfl fun b _ => by rw [sum_eq_single i'.2] <;> simp +contextual
  · simp only [u, and_false, if_false]
    exact sum_eq_zero fun o _ => sum_eq_zero fun b _ => sum_eq_zero fun Γ _ => by by_cases v : Γ = i.2 <;> simp [v, u]
variable (a : C → Y → A)
theorem moves_move (l : Finset (Fin S.K)) (pt : S.X → C) (enc : C → Y × U → S.V) : ∃ f : Unit → St (S.Basis × (A → U)) C Y → St _ C Y,
    Moves (fun _ => True) 1 #l (stack f) ∧ ∀ o Ψ, st (actF a (move l pt enc) Ψ) = f o (st Ψ) := by
  let e : (S.Basis × (A → U)) ≃ ((Fin S.K → S.X) × S.W × (A → U)) × (Fin S.K → S.V) :=
    ⟨fun z => ((z.1.1, z.1.2.2, z.2), z.1.2.1), fun y => ((y.1.1, y.2, y.1.2.1), y.1.2.2), fun _ => rfl, fun _ => rfl⟩
  let g (z : (Fin S.K → S.X) × S.W × (A → U)) (x : C) (y : Y) (i : Fin S.K) : S.V :=
    if i ∈ l ∧ pt (z.1 i) = x then enc x (y, z.2.2 (a x y)) else 0
  have u := moves_shift (op := fun _ => True) (k := #l) g (fun _ _ h => (h trivial).elim) fun z =>
    (card_le_card (t := l.image fun i => pt (z.1 i)) fun x hx => by
      by_contra k
      simp only [mem_filter, mem_univ, true_and] at hx
      exact hx fun y => funext fun i => if_neg fun w => k (mem_image.2 ⟨i, w.1, w.2⟩)).trans card_image_le
  refine ⟨fun _ Φ z h => Φ (e.symm ((e z).1, (e z).2 - ∑ x, g (e z).1 x (h x))) h, (((moves_equiv (k := #l) e.symm).comp u).comp (moves_equiv e)).comp (moves_equiv (Equiv.prodUnique _ Unit)),
    fun _ Ψ => funext₂ fun z h => ?_⟩
  simp only [st, actF, Deep.Walk.move_vec, Quantum.shift, Function.comp, e, g, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  congr 3
  funext i
  by_cases hi : i ∈ l <;> simp [hi, answers]
theorem tested (j : C) (Ψ : Joint S.Basis C Y U A) {R : Y → Compressed.DB C Y} (h : ∀ y, Fine (R y) (cut j y (st Ψ)) c n) :
    (∀ x, Fine (R x.1) (st (actF a (test j x) Ψ)) c n) ∧ ∑ x, nrm (st (actF a (test j x) Ψ)) = nrm (st Ψ) ∧ ∀ p p' : Y → C → Prop,
      ∑ x, pot (ind (Twin own (p x.1) (p' x.1))) (R x.1) (st (actF a (test j x) Ψ)) ≤
        ∑ y, pot (ind (Twin own (p y) (p' y))) (R y) (cut j y (st Ψ)) := by
  have one (y) := moved (moves_beside (C := C) (Y := Y) (fun u (Γ : A → U) => if Γ (a j y) = u then (1 : Matrix S.Basis S.Basis ℂ) else 0)
    fun Γ => by rw [sum_eq_single (Γ (a j y)) (fun u _ k => by simp [k.symm]) (by simp)]; simp; congr!) (h y) le_rfl
  have e (x : Y × U) : st (actF a (test j x) Ψ) = app (beside fun Γ : A → U => if Γ (a j x.1) = x.2 then 1 else 0) (cut j x.1 (st Ψ)) :=
    funext₂ fun z g => by
      rw [beside_app]
      by_cases k : g j = x.1 <;> by_cases k' : z.2 (a j x.1) = x.2 <;> simp [st, actF, test, cut, answers, Prod.ext_iff, k, k']
  simp only [e, Fintype.sum_prod_type (α₁ := Y)]
  refine ⟨fun x => (one x.1).1 x.2, (sum_congr rfl fun y _ => (one y).2.1).trans (sum_nrm_cut ..), fun p p' => sum_le_sum fun y _ => ?_⟩
  have := (one y).2.2 (p y) (p' y)
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at this
  exact (Real.sqrt_le_sqrt_iff (pot_nonneg (ind_nonneg _) ..)).1 this

def pull (Rc : Compressed.DB C Y) (Ψ : Joint B C Y U A) (ω : Deep.Ideal B C Y U → ℂ) : ℝ :=
  gap a Rc Ψ ω ^ 2 + 2 * pot (ind (One own Rc)) Rc (st Ψ) + 4 * pot (ind (Both own Rc)) Rc (st Ψ)
def size (Ψ : Joint B C Y U A) (ω : Deep.Ideal B C Y U → ℂ) : ℝ := √(3 * Real.pi ^ 2 * len ω ^ 2 + 48 * nrm (st Ψ))
theorem pull_nonneg (Ψ : Joint B C Y U A) (ω) : 0 ≤ pull a Rc Ψ ω := by
  have := pot_nonneg (ind_nonneg (One own Rc)) Rc (st Ψ); have := pot_nonneg (ind_nonneg (Both own Rc)) Rc (st Ψ)
  unfold pull; positivity
theorem three {x y z X Y Z u v : ℝ} (hX : √X ≤ x + u) (hY : √Y ≤ √y + v) (hZ : √Z ≤ √z + v) (y0 : 0 ≤ y) (z0 : 0 ≤ z) :
    √(X + 2 * Y + 4 * Z) ≤ √(x ^ 2 + 2 * y + 4 * z) + √(u ^ 2 + 6 * v ^ 2) := by
  have a := (Real.sqrt_le_iff.1 hX).2; have b := (Real.sqrt_le_iff.1 hY).2; have c := (Real.sqrt_le_iff.1 hZ).2
  have e := Real.sq_sqrt y0; have e' := Real.sq_sqrt z0
  have k : x * u + 2 * √y * v + 4 * √z * v ≤ √(x ^ 2 + 2 * y + 4 * z) * √(u ^ 2 + 6 * v ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    generalize √y = p at *; generalize √z = q at *
    subst e e'
    nlinarith [sq_nonneg (x * v - p * u), sq_nonneg (x * v - q * u), sq_nonneg (p * v - q * v)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith
variable {a} {Ψ : Joint B C Y U A} {ω : Deep.Ideal B C Y U → ℂ}
theorem pull_step {Φ : O → Joint B C Y U A} {ω' : O → Deep.Ideal B C Y U → ℂ} (hk : k ≤ s)
    (near : √(∑ o, gap a Rc (Φ o) (ω' o) ^ 2) ≤ gap a Rc Ψ ω + Real.pi * √(k * (2 * s + k) / Fintype.card Y) * len ω)
    (gain : ∀ p p', √(∑ o, pot (ind (Twin own p p')) Rc (st (Φ o))) ≤
      √(pot (ind (Twin own p p')) Rc (st Ψ)) + 2 * √k * √(2 * s * (Fintype.card Y : ℝ)⁻¹) * √(nrm (st Ψ))) :
    √(∑ o, pull a Rc (Φ o) (ω' o)) ≤ √(pull a Rc Ψ ω) + √(s / Fintype.card Y) * √k * size Ψ ω := by
  simp only [pull, sum_add_distrib, ← mul_sum]
  refine (three near (gain ..) (gain ..) (pot_nonneg (ind_nonneg _) ..) (pot_nonneg (ind_nonneg _) ..)).trans (add_le_add_right ?_ _)
  have n0 := nrm_nonneg (st Ψ)
  have l : (k : ℝ) ≤ s := by exact_mod_cast hk
  rw [size, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  simp only [mul_pow, Real.sq_sqrt n0, Real.sq_sqrt k.cast_nonneg, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * s * (Fintype.card Y : ℝ)⁻¹ by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ k * (2 * s + k) * (Fintype.card Y : ℝ)⁻¹ by positivity), div_eq_mul_inv]
  have : 0 ≤ Real.pi ^ 2 * len ω ^ 2 * (Fintype.card Y : ℝ)⁻¹ * k * (s - k) := by have := sub_nonneg.2 l; positivity
  nlinarith
theorem pull_ask {Ψ : Joint S.Basis C Y U A} {ω : Deep.Ideal S.Basis C Y U → ℂ} {j : C} {m : ℕ} (ha : Addr a) (hω : Deep.Thin m ω)
    (hj : Rc j = none) (h : Fine Rc (st Ψ) c n) (hs : c + n ≤ s) {z : ℝ} (z0 : 0 ≤ z) :
    √(∑ x, pull a (Rc.put j x.1) (actF a (test j x) Ψ) (next j ω x) + z) ≤
      √(pull a Rc Ψ ω + (6 * (s / Fintype.card Y) * nrm (st Ψ) + z)) + √(Fintype.card Y : ℝ)⁻¹ * len ω ∧
    ∀ y, Fine (Rc.put j y) (cut j y (st Ψ)) c (n + 1) := by
  have fine (y) : Fine (Rc.put j y) (cut j y (st Ψ)) c (n + 1) :=
    ⟨((call_sums Rc j hj c _ h.agrees h.thin).2.2 y).2, ((call_sums Rc j hj c _ h.agrees h.thin).2.2 y).1,
      (Small.put (pt := fun _ => false) ⟨h.small, le_of_eq_of_le (by simp) (zero_le (a := ((0 : ℕ) : ℕ∞)))⟩ j y).1⟩
  refine ⟨?_, fine⟩
  have t := (tested a j Ψ fine).2.2
  have t1 := t (fun y => (Rc.put j y · = none)) fun _ _ => True
  have t2 := t (fun y => (Rc.put j y · = none)) fun y => (Rc.put j y · = none)
  have c1 := call_one own_rare (by positivity) hj h.agrees h.thin h.small
  have c2 := call_both (f := own) hj h.agrees h.thin
  have sh := shown_le hj h.agrees h.thin h.small
  have n0 := nrm_nonneg (st Ψ)
  have w0 : 0 ≤ leftBoth own Rc j (st Ψ) := weight_nonneg ..
  have l : ((c + n) * (Fintype.card Y : ℝ)⁻¹) * nrm (st Ψ) ≤ s / Fintype.card Y * nrm (st Ψ) := by
    rw [← div_eq_mul_inv]; gcongr; exact_mod_cast hs
  have cross : 2 * √((c + n) * (Fintype.card Y : ℝ)⁻¹ * leftBoth own Rc j (st Ψ) * nrm (st Ψ)) ≤
      leftBoth own Rc j (st Ψ) + (c + n) * (Fintype.card Y : ℝ)⁻¹ * nrm (st Ψ) := by
    rw [mul_right_comm, Real.sqrt_mul' _ w0]
    nlinarith [sq_nonneg (√((c + n) * (Fintype.card Y : ℝ)⁻¹ * nrm (st Ψ)) - √(leftBoth own Rc j (st Ψ))), Real.sq_sqrt w0,
      Real.sq_sqrt (show 0 ≤ (c + n) * (Fintype.card Y : ℝ)⁻¹ * nrm (st Ψ) by positivity)]
  have s0 : 0 ≤ shown Rc j (st Ψ) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs; exacts [sum_nonneg fun _ _ => by split_ifs <;> simp, le_rfl]
  simp only [pull, sum_add_distrib, ← mul_sum, add_assoc]
  refine (sqrt_shift _ _ _ _ (by positivity) (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _)) (add_nonneg (mul_nonneg zero_le_two
    (sum_nonneg fun _ _ => pot_nonneg (ind_nonneg _) ..)) (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
      pot_nonneg (ind_nonneg _) ..)) z0)) (ask_free ha hω hj Ψ)).trans (add_le_add_left (Real.sqrt_le_sqrt ?_) _)
  rw [div_eq_mul_inv] at sh
  linarith
end Graupel.Proof.Mixed
