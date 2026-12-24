import DepthBound.Run
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
/-! In the Fourier basis of the answer registers a batch is diagonal. A verifier's check of the log is one more batch. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

theorem con_of_iso {B : Type} [Fintype B] [DecidableEq B] {T : Matrix B B ℂ} (h : Tᴴ * T = 1) : Con T := con_iff.2 fun v => by
  have e : ∀ u : B → ℂ, ((∑ w, ‖u w‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := fun u => by
    simp [dotProduct, Complex.conj_mul']
  have : star (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]
  rw [← e, ← e] at this
  exact le_of_eq (by exact_mod_cast this)

variable {M X Y : Type} {n : ℕ} [Fintype M] [Fintype X] [Fintype Y] [AddCommGroup Y]
/-- The characters of the answer registers, indexed by the registers' own values. -/
def chr : (Fin n → Y) ≃ AddChar (Fin n → Y) ℂ := Fintype.equivOfCardEq (by convert AddChar.card_eq.symm)
def four : Matrix (St M X Y n) (St M X Y n) ℂ := fun w' w =>
  if w'.1 = w.1 ∧ w'.2.1 = w.2.1 then chr w'.2.2 w.2.2 / (√(Fintype.card (Fin n → Y)) : ℝ) else 0

theorem four_ap (v : St M X Y n → ℂ) (w : St M X Y n) :
    (four *ᵥ v) w = ∑ η, chr w.2.2 η / (√(Fintype.card (Fin n → Y)) : ℝ) * v (w.1, w.2.1, η) := by
  simp only [mulVec, dotProduct, four, Fintype.sum_prod_type, ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single w.1 (fun a _ h => by simp [h.symm]) (by simp),
    Finset.sum_eq_single w.2.1 (fun a _ h => by simp [h.symm]) (by simp)]
  simp

theorem four_iso : (four : Matrix (St M X Y n) (St M X Y n) ℂ)ᴴ * four = 1 := by
  ext ⟨m, x, η⟩ ⟨m', x', η'⟩
  have c : (0 : ℝ) < Fintype.card (Fin n → Y) := by exact_mod_cast Fintype.card_pos
  have s : ((√(Fintype.card (Fin n → Y)) : ℝ) : ℂ) * (√(Fintype.card (Fin n → Y)) : ℝ) = Fintype.card (Fin n → Y) := by
    exact_mod_cast Real.mul_self_sqrt c.le
  simp only [mul_apply, conjTranspose_apply, four, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m (fun a _ h => by simp [h]) (by simp),
    Finset.sum_eq_single x (fun a _ h => by simp [h]) (by simp)]
  by_cases k : m = m' ∧ x = x'
  · obtain ⟨rfl, rfl⟩ := k
    have e : ∀ κ : Fin n → Y, star (chr κ η / ((√(Fintype.card (Fin n → Y)) : ℝ) : ℂ)) *
        (chr κ η' / (√(Fintype.card (Fin n → Y)) : ℝ)) = chr κ (η' - η) / Fintype.card (Fin n → Y) := fun κ => by
      rw [← s, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [and_self, if_true, e, ← Finset.sum_div]
    rw [chr.sum_comp (fun ψ : AddChar (Fin n → Y) ℂ => ψ (η' - η)), AddChar.sum_apply_eq_ite, one_apply]
    have c' : (Fintype.card (Fin n → Y) : ℂ) ≠ 0 := by exact_mod_cast c.ne'
    by_cases k : η = η'
    · subst k; simp only [sub_self, if_true]; convert div_self c'
    · rw [if_neg (fun a => k (sub_eq_zero.1 a).symm), if_neg (by simpa using k), zero_div]
  · rw [one_apply, if_neg (fun a => k (by simp at a; exact ⟨a.1, a.2.1⟩))]
    simp [k]

theorem four_con : Con (four : Matrix (St M X Y n) (St M X Y n) ℂ) := con_of_iso four_iso
theorem four_mem {w' w : St M X Y n} (h : four w' w ≠ 0) : w'.1 = w.1 := by
  by_contra k; exact h (if_neg fun a => k a.1)
theorem mul_ne {B : Type} [Fintype B] {T U : Matrix B B ℂ} {a b : B} (h : (T * U) a b ≠ 0) :
    ∃ c, T a c ≠ 0 ∧ U c b ≠ 0 := by
  obtain ⟨c, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨c, mul_ne_zero_iff.1 k⟩

theorem chr_sum {G ι : Type} [AddCommMonoid G] (ψ : AddChar G ℂ) (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s k ih => rw [sum_insert k, prod_insert k, AddChar.map_add_eq_mul, ih]

namespace Attacker
variable (A : Attacker M X Y n)
/-- The same attacker, with its answer registers in the Fourier basis. -/
def core : Core (St M X Y n) X Y where
  S := A.S
  init := four *ᵥ A.init
  stage t := four * A.stage t * fourᴴ
  wid s w := A.wid s w.1
  ask s w := (univ.filter fun i : Fin n => (i : ℕ) < A.wid s w.1).image w.2.1
  chi s w x y := ∏ i ∈ (univ.filter fun i : Fin n => (i : ℕ) < A.wid s w.1).filter fun i => w.2.1 i = x,
    chr w.2.2 (Pi.single i y)
  init_le := (con_iff.1 four_con _).trans A.init_le
  con t := (four_con.mul (con_iff.2 (A.con t))).mul four_con.adj
  keep t w' w k s hs := by
    obtain ⟨b, k1, k2⟩ := mul_ne k
    obtain ⟨a, k0, k1⟩ := mul_ne k1
    rw [four_mem k0, A.keep t a b k1 s hs, four_mem (w' := w) (w := b) (by simpa using k2)]
  ask_le s w := card_image_le.trans (by
    simpa using Finset.card_le_card_of_injOn (s := univ.filter fun i : Fin n => (i : ℕ) < A.wid s w.1)
      (t := range (A.wid s w.1)) Fin.val (by intro i; simp) (Fin.val_injective.injOn))
  chi_le s w x y := by rw [norm_prod]; simp

theorem four_batch (H : X → Y) (s : ℕ) (v : St M X Y n → ℂ) : four *ᵥ A.batch H s v =
    fun w => (∏ x ∈ A.core.ask s w, A.core.chi s w x (H x)) * (four *ᵥ v) w := by
  ext w
  set g : Fin n → Y := fun i => if (i : ℕ) < A.wid s w.1 then H (w.2.1 i) else 0 with hg
  have e : ∏ x ∈ A.core.ask s w, A.core.chi s w x (H x) = chr w.2.2 g := by
    rw [← Finset.univ_sum_single g, chr_sum, ← Finset.prod_filter_of_ne (p := fun i : Fin n => (i : ℕ) < A.wid s w.1)
      (fun i _ a => by by_contra k; simp [hg, k] at a),
      ← Finset.prod_fiberwise_of_maps_to (g := w.2.1) (fun i a => mem_image_of_mem _ a)]
    simp only [core]
    refine Finset.prod_congr (by congr) fun x _ => Finset.prod_congr (by congr) fun i a => ?_
    simp only [mem_filter, mem_univ, true_and] at a
    simp [hg, a.1, a.2]
  rw [e, four_ap, four_ap, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight g)]
  refine Finset.sum_congr rfl fun η _ => ?_
  have : (fun i : Fin n => if (i : ℕ) < A.wid s w.1 then (η + g) i - H (w.2.1 i) else (η + g) i) = η := by
    ext i; by_cases k : (i : ℕ) < A.wid s w.1 <;> simp [hg, k]
  simp only [batch, Equiv.coe_addRight, this, AddChar.map_add_eq_mul]
  ring

theorem core_state (H : X → Y) : ∀ t, A.core.state H t = four *ᵥ A.state H t
  | 0 => by
    simp only [Core.state, core, state, mulVec_mulVec]
    rw [Matrix.mul_assoc, four_iso, Matrix.mul_one]
  | t + 1 => by
    rw [Core.state, core_state H t, ← four_batch, state]
    simp only [core, mulVec_mulVec]
    rw [Matrix.mul_assoc, four_iso, Matrix.mul_one]
end Attacker

theorem four_cut (P : M → Prop) (v : St M X Y n → ℂ) :
    four *ᵥ cut (fun w => P w.1) v = cut (fun w => P w.1) (four *ᵥ v) := by
  ext w; simp only [four_ap, cut]; split_ifs <;> simp

/-- An event of the memory and the database has no more weight before the change of basis than after it. -/
theorem compressed_four (ψ : (X → Y) → St M X Y n → ℂ) (E : M → DB X Y → Prop) :
    compressed ψ (fun w Γ => E w.1 Γ) ≤ compressed (fun H => four *ᵥ ψ H) fun w Γ => E w.1 Γ := by
  unfold compressed
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w Γ => if E (Prod.fst w) Γ then _ else _)]
  refine Finset.sum_le_sum fun Γ _ => ?_
  have e : (fun w => amp (fun H => four *ᵥ ψ H) w Γ) = four *ᵥ fun w => amp ψ w Γ := by
    ext w
    simp only [amp, four_ap, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have a := four_con.adj (four *ᵥ cut (fun w => E w.1 Γ) fun w => amp ψ w Γ)
  rw [mulVec_mulVec, four_iso, one_mulVec, four_cut (fun m => E m Γ), ← e] at a
  have b := pow_le_pow_left₀ (nm_nonneg _) a 2
  rwa [cut_sq, cut_sq] at b

namespace Core
variable {W : Type} [Fintype W] (C : Core W X Y) (log : W → Finset (X × Y))
/-- The run followed by a check of the log against the oracle. -/
def check : Core W X Y where
  S := C.S + 1
  init := C.init
  stage t := if t ≤ C.S then C.stage t else 1
  wid s w := if s < C.S then C.wid s w else (log w).card
  ask s w := if s < C.S then C.ask s w else (log w).image Prod.fst
  chi s w := if s < C.S then C.chi s w else fun x y => if ∀ q ∈ log w, q.1 = x → y = q.2 then 1 else 0
  init_le := C.init_le
  con t := by split_ifs; exacts [C.con t, con_one]
  keep t w' w k s hs := by
    by_cases c : t ≤ C.S
    · rw [if_pos c] at k
      simp only [if_pos (hs.trans_le c), C.keep t w' w k s hs]
    · rw [if_neg c] at k
      rw [show w' = w from by_contra fun a => k (one_apply_ne a)]
  ask_le s w := by split_ifs; exacts [C.ask_le s w, card_image_le]
  chi_le s w x y := by
    split_ifs
    · exact C.chi_le s w x y
    · dsimp only; split_ifs <;> simp

theorem check_state (H : X → Y) : ∀ t ≤ C.S, (C.check log).state H t = C.state H t
  | 0, _ => by simp [state, check]
  | t + 1, k => by
    rw [state, state, check_state H t (by omega)]
    simp only [check, if_pos k, if_pos (show t < C.S from k)]
theorem check_final (H : X → Y) :
    (C.check log).final H = cut (fun w => ∀ q ∈ log w, H q.1 = q.2) (C.final H) := by
  ext w
  show (C.check log).state H (C.S + 1) w = _
  rw [state, check_state _ _ _ _ le_rfl]
  simp only [check, Nat.add_one_le_iff, lt_irrefl, if_false, one_mulVec, cut, final, Finset.prod_boole]
  by_cases k : ∀ q ∈ log w, H q.1 = q.2
  · rw [if_pos k, if_pos (fun x _ q hq e => e ▸ k q hq), one_mul]
  · rw [if_neg k, if_neg (fun a => k fun q hq => a _ (mem_image_of_mem _ hq) q hq rfl), zero_mul]

/-- The run against the oracle that returns g x y for the value y at x. -/
def comp (g : X → Y → Y) : Core W X Y :=
  { C with chi := fun s w x y => C.chi s w x (g x y), chi_le := fun s w x _ => C.chi_le s w x _ }
theorem comp_state (g : X → Y → Y) (H : X → Y) : ∀ t, (C.comp g).state H t = C.state (fun x => g x (H x)) t
  | 0 => rfl
  | t + 1 => by rw [state, state, comp_state g H t]; rfl
end Core

end DepthBound
