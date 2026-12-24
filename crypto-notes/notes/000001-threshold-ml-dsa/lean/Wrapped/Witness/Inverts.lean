import Wrapped.Witness.Controls
import Common.Tools.Norm
import Common.Tools.Mean
/-! # A view that inverts the masks' image

A third preprocessing meets all four premises and protects nothing. Its masks have the distribution of a key of ML-DSA-65, so
its MLWE problem is the standard's own. A true attempt writes its masks in the high digits of each coefficient and shows `s₂`
in the low digit. The view on `b` finds the masks from `b` by search, so only the distinguisher of the reduction is costly. This
shows why `view` must be cheap on every `b`. -/
noncomputable section
namespace Wrapped.Witness
open Classical Function Common

/-- The digits of short masks, at the places above 16. -/
def digits (e : Pair) (k : Fin (6 * 256)) : ℤ :=
  16 * (e.2 k + 4 + 9 * if h : k.val < 5 * 256 then e.1 ⟨k, h⟩ + 4 else 0) + 8

theorem digits_mem {e : Pair} (h1 : size e.1 ≤ 4) (h2 : size e.2 ≤ 4) (k : Fin (6 * 256)) :
    8 ≤ digits e k ∧ digits e k ≤ 1288 ∧ digits e k % 16 = 8 := by
  have a := size_le_iff_abs.1 h2 k
  unfold digits
  split_ifs with h
  · have b := size_le_iff_abs.1 h1 ⟨k, h⟩
    rw [abs_le] at a b
    omega
  · rw [abs_le] at a
    omega

theorem val_int {n : ℤ} (h0 : 0 ≤ n) (h1 : n < 8380417) : (((n : Fq).val : ℕ) : ℤ) = n := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 h1

theorem digits_inj {e e' : Pair} (h1 : size e.1 ≤ 4) (h2 : size e.2 ≤ 4) (h1' : size e'.1 ≤ 4) (h2' : size e'.2 ≤ 4)
    (h : modq (digits e) = modq (digits e')) : e = e' := by
  have all (k : Fin (6 * 256)) : digits e k = digits e' k := by
    have m := digits_mem h1 h2 k
    have m' := digits_mem h1' h2' k
    rw [← val_int (n := digits e k) (by omega) (by omega), ← val_int (n := digits e' k) (by omega) (by omega)]
    exact congrArg (fun x : Fq => (x.val : ℤ)) (congrFun h k)
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · have d := all ⟨i, by have := i.2; omega⟩
    have a := abs_le.1 (size_le_iff_abs.1 h2 ⟨i, by have := i.2; omega⟩)
    have a' := abs_le.1 (size_le_iff_abs.1 h2' ⟨i, by have := i.2; omega⟩)
    simp only [digits, dif_pos i.2, Fin.eta] at d
    omega
  · have d := all k
    have a := abs_le.1 (size_le_iff_abs.1 h2 k)
    have a' := abs_le.1 (size_le_iff_abs.1 h2' k)
    unfold digits at d
    split_ifs at d <;> omega

/-- Some permutation of all vectors takes each image of short masks to the digits of masks with this image. -/
theorem exists_unmask (A : Mat) : ∃ π : Equiv.Perm (Vec 6 Fq), ∀ e : Pair, size e.1 ≤ 4 → size e.2 ≤ 4 →
    π (image A e) = modq (digits (solve A (image A e))) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (α := {b : Vec 6 Fq // ∃ e : Pair, size e.1 ≤ 4 ∧ size e.2 ≤ 4 ∧ image A e = b})
    (f := Subtype.val) (g := fun b => modq (digits (solve A b))) Subtype.val_injective (by
      rintro ⟨_, e, h1, h2, rfl⟩ ⟨_, e', h1', h2', rfl⟩ h
      have s := solve_spec A e h1 h2
      have s' := solve_spec A e' h1' h2'
      exact Subtype.ext (s.2.2.symm.trans ((congrArg (image A) (digits_inj s.1 s.2.1 s'.1 s'.2.1 h)).trans s'.2.2)))
  exact ⟨π, fun e h1 h2 => hπ ⟨_, e, h1, h2, rfl⟩⟩

/-- It never signs, and its view on `b` is the digits of the masks behind `b`, found by search, plus `s₂`. -/
abbrev inverting : Prep where
  Kn := Unit
  Pub := Unit
  Arg := Unit
  View := Vec 6 Fq
  Rel := Unit
  Early := Vec 6 Fq
  Late := Unit
  pub _ := PMF.pure ()
  zero := 0
  early v := v
  late _ := ()
  high _ := 0
  Passes _ _ _ _ _ := False
  masks := Stock.key
  view _ A s _ _ _ _ b := PMF.pure ((exists_unmask A).choose b + modq s.2)
  real _ A s _ _ _ _ := Stock.key.map fun e => ((modq (digits (solve A (image A e))) + modq s.2, none), none)
  fit _ _ _ _ _ _ _ := PMF.pure none

/-- **A preprocessing whose view inverts `A m - m'` meets the four premises.** Its masks are drawn as a key of ML-DSA-65. Each true
view shows `s₂` in the low digits. Where short masks have distinct images, the true attempt needs no search. -/
theorem inverting_all : (inverting.Masks ∧ inverting.Uniform ∧ inverting.Fit ∧ inverting.Rare) ∧ inverting.masks = Stock.key ∧
    ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes), size s.2 ≤ 4 →
      (∀ r ∈ (inverting.real H A s () () () mu).support, ∀ k, s.2 k = ((r.1.1 k).val : ℤ) % 16 - 8) ∧
      ((∀ e e' : Pair, size e.1 ≤ 4 → size e.2 ≤ 4 → size e'.1 ≤ 4 → size e'.2 ≤ 4 → image A e = image A e' → e = e') →
        inverting.real H A s () () () mu = Stock.key.map fun e => ((modq (digits e) + modq s.2, none), none)) := by
  have congr {β : Type} {f g : Pair → β} (h : ∀ e, size e.1 ≤ 4 → size e.2 ≤ 4 → f e = g e) :
      Stock.key.map f = Stock.key.map g := ext_mean fun F => by
    rw [mean_map, mean_map]
    exact mean_congr _ fun e he => by rw [h e (Stock.key_short he).1 (Stock.key_short he).2]
  refine ⟨⟨fun H A s k g a mu => ⟨?_, ?_⟩, fun H A s k g a mu => ?_, fun H A s k g a mu x σ _ _ => ?_, fun k g t cf => ?_⟩, rfl,
    fun H A s mu hs => ⟨fun r hr k => ?_, fun hu => congr fun e h1 h2 => ?_⟩⟩
  · change (Stock.key.map _).map _ = (Stock.key.map fun e => (exists_unmask A).choose (image A e) + modq s.2).map _
    rw [PMF.map_comp, PMF.map_comp]
    exact congr fun e h1 h2 => by simp [← (exists_unmask A).choose_spec e h1 h2]
  · intro r hr _
    obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rfl
  · exact unif_map_equiv ((exists_unmask A).choose.trans (Equiv.addRight (modq s.2)))
  · have z : inverting.real H A s k g a mu (x, some σ) = 0 :=
      map_off_image _ _ fun e h => by cases (Prod.mk.inj h).2
    rw [z]
    simp [PMF.pure_apply]
  · simp
  · obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    have sp := solve_spec A e (Stock.key_short he).1 (Stock.key_short he).2
    have m := digits_mem sp.1 sp.2.1 k
    have a := abs_le.1 (size_le_iff_abs.1 hs k)
    have v : (((modq (digits (solve A (image A e))) + modq s.2) k).val : ℤ) = digits (solve A (image A e)) k + s.2 k := by
      rw [← val_int (n := digits (solve A (image A e)) k + s.2 k) (by omega) (by omega), Int.cast_add]
      rfl
    change s.2 k = (((modq (digits (solve A (image A e))) + modq s.2) k).val : ℤ) % 16 - 8
    omega
  · have sp := solve_spec A e h1 h2
    rw [hu _ _ sp.1 sp.2.1 h1 h2 sp.2.2]
end Wrapped.Witness
