import Common.Laws
import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
import Shared.Gauss.Lemmas.MaskShamirGraupel
open Common Common.Negacyclic
noncomputable section
namespace Graupel.Proof.Signer.W.Gate
open Classical Finset
open Graupel (chance)
open scoped ENNReal

theorem rot_inj {n : ℕ} {g g' : ZMod 512} (h : g ≠ g') {v : Vec n Fq} (e : rot g v = rot g' v) : v = 0 := by
  have two : ∀ d : Fin 512, d ≠ 0 → ∃ a : Fin 9, d.val * 2 ^ a.val % 512 = 256 := by decide +kernel
  have hd : g - g' ≠ 0 := sub_ne_zero.2 h
  obtain ⟨a, ha⟩ := two (g - g') hd
  refine ext_ev fun j => ?_
  have e1 := congrArg (fun w => ev (elt w j)) e
  simp only [ev_rot] at e1
  generalize ev (elt v j) = x at e1 ⊢
  have cyc (m : ℕ) : (ρ : Rg Fq) ^ m = ρ ^ (m % 512) := by
    conv_lhs => rw [← Nat.div_add_mod m 512, pow_add, pow_mul, ρ_pow_512, one_pow, one_mul]
  have fix : (ρ : Rg Fq) ^ (g - g').val * x = x := by
    have s1 : (ρ : Rg Fq) ^ (g - g').val = ρ ^ (-g').val * ρ ^ g.val := by
      rw [← pow_add, cyc (_ + _), ← ZMod.val_add, neg_add_eq_sub]
    have s2 : (ρ : Rg Fq) ^ (-g').val * ρ ^ g'.val = 1 := by
      rw [← pow_add, cyc (_ + _), ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero]
    rw [s1, mul_assoc, e1, ← mul_assoc, s2, one_mul]
  have many (m : ℕ) : (ρ : Rg Fq) ^ ((g - g').val * m) * x = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, pow_add, mul_assoc, fix, ih]
  have neg := many (2 ^ a.val)
  have ha' : (g - g').val * 2 ^ a.val % 512 = 256 := ha
  rw [cyc, ha', ρ_pow] at neg
  have half : (AdjoinRoot.of _ (4190209 : Fq) : Rg Fq) * 2 = 1 := by
    rw [← map_ofNat (AdjoinRoot.of _) 2, ← map_mul, show (4190209 : Fq) * 2 = 1 by decide +kernel]
    exact map_one _
  have zero : ev (elt (0 : Vec n Fq) j) = 0 := by simp [ev, elt]
  rw [zero]
  linear_combination (-x) * half - AdjoinRoot.of _ (4190209 : Fq) * neg

def rotation (g : ZMod 512) : Vec 6 Fq →+ Vec 6 Fq := .mk' (rot g) fun u v => scale_add _ u v
def columnOf (j : Fin 5) : Mat →+ Vec 6 Fq := .mk' (column · j) fun _ _ => rfl
def gap (e e' f f' : ZMod 512) : Mat →+ Vec 6 Fq :=
  (rotation e - rotation e').comp (columnOf 0) + (rotation f - rotation f').comp (columnOf 1)

theorem gap_onto {e e' f f' : ZMod 512} (h : e ≠ e' ∨ f ≠ f') : Function.Surjective (gap e e' f f') := by
  have onto {g g' : ZMod 512} (h : g ≠ g') : Function.Surjective (rotation g - rotation g') :=
    Finite.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => rot_inj h (sub_eq_zero.1 hv))
  have put (j : Fin 5) (v : Vec 6 Fq) : ∃ A : Mat, columnOf j A = v ∧ ∀ i, i ≠ j → columnOf i A = 0 :=
    ⟨fun a i k => if i = j then v (finProdFinEquiv (a, k)) else 0,
      funext fun x => (if_pos rfl).trans (congrArg v (pair_div_mod x)), fun i hi => funext fun x => if_neg hi⟩
  intro t
  rcases h with h | h
  · obtain ⟨v, rfl⟩ := onto h t
    obtain ⟨A, h1, h2⟩ := put 0 v
    exact ⟨A, by rw [gap, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h1, h2 1 (by decide),
      map_zero, add_zero]⟩
  · obtain ⟨v, rfl⟩ := onto h t
    obtain ⟨A, h1, h2⟩ := put 1 v
    exact ⟨A, by rw [gap, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h1, h2 0 (by decide),
      map_zero, zero_add]⟩

theorem chance_unif {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    chance (unif α) E = (#{x | E x} : ℝ≥0∞) / Fintype.card α := by
  rw [chance, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  rfl

theorem chance_onto {G H : Type} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H] (f : G →+ H)
    (hf : Function.Surjective f) (T : Finset H) : chance (unif G) (f · ∈ T) = (#T : ℝ≥0∞) / Fintype.card H := by
  have fib (y : H) : #{x | f x = y} = #{x | f x = 0} := AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have count (S : Finset H) : #{x | f x ∈ S} = #S * #{x | f x = 0} := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := S) fun x hx => by simpa using hx]
    rw [sum_congr rfl fun y hy => (congrArg card ?_).trans (fib y), sum_const, smul_eq_mul]
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hy
  have all : Fintype.card G = Fintype.card H * #{x | f x = 0} := by
    rw [← card_univ, ← card_univ, ← count univ]
    simp
  have pos : (#{x | f x = 0} : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨0, by simp⟩)
  have e : chance (unif G) (f · ∈ T) = ((#T * #{x | f x = 0} : ℕ) : ℝ≥0∞) / Fintype.card G := by
    rw [chance_unif, ← count]
    congr
  rw [e, all, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_right _ _ pos (ENNReal.natCast_ne_top _)]

end Graupel.Proof.Signer.W.Gate
