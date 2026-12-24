import Ml87.Nilas.Statement.Blame
import Ml87.ShortLived.Proof.Rounding
import Ml87.Common.Tools.Rounding
-- A copy of `Nilas.Proof.CorrectAlgebra` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The algebra of an honest session -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Function
variable {S : Type} [CommRing S]

/-! ## Turned sums -/
/-- The turned sum from place `n` on. -/
def turnedFrom (g : Fin 128 → ZMod 512) (l : List (Vec 8 S)) (n : ℕ) : Vec 8 S :=
  ((l.zipIdx n).map fun x => rot (turn g x.2) x.1).sum
theorem turned_eq (g : Fin 128 → ZMod 512) (l : List (Vec 8 S)) : turned g l = turnedFrom g l 0 := rfl
theorem turnedFrom_cons (g : Fin 128 → ZMod 512) (v : Vec 8 S) (l : List (Vec 8 S)) (n : ℕ) :
    turnedFrom g (v :: l) n = rot (turn g n) v + turnedFrom g l (n + 1) := by
  simp only [turnedFrom, List.zipIdx_cons, List.map_cons, List.sum_cons]
theorem turned_map {ι : Type} (g : Fin 128 → ZMod 512) (l : List ι) (f : ι → Vec 8 S) :
    turned g (l.map f) = (l.zipIdx.map fun x => rot (turn g x.2) (f x.1)).sum := by
  rw [turned, List.zipIdx_map, List.map_map]; rfl
/-- Turned sums are additive. -/
theorem turned_add {ι : Type} (g : Fin 128 → ZMod 512) (l : List ι) (f f' : ι → Vec 8 S) :
    turned g (l.map fun i => f i + f' i) = turned g (l.map f) + turned g (l.map f') := by
  simp only [turned_map, rot_add, List.sum_map_add]
theorem turned_add_sub {ι : Type} (g : Fin 128 → ZMod 512) (l : List ι) (f f' : ι → Vec 8 S) :
    turned g (l.map fun i => f i + f' i) - turned g (l.map f') = turned g (l.map f) := by
  rw [turned_add, add_sub_cancel_right]

/-! ## The shift -/
theorem unit_eq (κ : Fin 16) : unit κ = rot κ.val (Pi.single 0 1 : Vec 7 ℤ) := by
  have hv : ((κ.val : ℕ) : ZMod 512).val = κ.val := ZMod.val_cast_of_lt (by omega)
  funext i
  obtain ⟨⟨j, e⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [Negacyclic.rot_apply, Negacyclic.shiftE_apply, Negacyclic.flip, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  have h0 : (0 : Fin (7 * 256)) = finProdFinEquiv ((0 : Fin 7), (0 : Fin 256)) := rfl
  have hk : (⟨((κ.val : ℕ) : ZMod 512).val % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256) = ⟨κ.val, by omega⟩ :=
    Fin.ext (by simp only [hv]; omega)
  rw [hk, h0]
  simp only [unit, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, sub_eq_zero, hv]
  by_cases h : j = 0 ∧ e = ⟨κ.val, by omega⟩
  · obtain ⟨rfl, rfl⟩ := h
    have : ¬ 256 ≤ κ.val := by omega
    simp [this]
  · simp [h]
theorem app_unit (A : Mat) (κ : Fin 16) : A.app (modq (unit κ)) = rot κ.val (column A) := by
  have : modq (Pi.single 0 1 : Vec 7 ℤ) = Pi.single 0 1 := funext fun i => by
    simp only [modq, Pi.single_apply]; split_ifs <;> simp
  rw [unit_eq, modq_rot, app_rot, this, app_one]; rfl

/-! ## One response, and their sum -/
/-- `A z_j - c X^r Ā s = X^g Ā y - X^g y' - c X^r s'`. -/
theorem app_response (A : Mat) (c : Fin 256 → ℤ) (s y : Pair) (g r : Fin 128 → ZMod 512) (j : ℕ) :
    A.app (modq (response g r c y s j)) = rot (turn g j) (Common.image A y) - rot (turn g j) (modq y.2) +
      (scale c (rot (turn r j) (Common.image A s)) - scale c (rot (turn r j) (modq s.2))) := by
  rw [response, modq_add, modq_rot, modq_scale, modq_rot, app_add, app_rot, app_scale, app_rot, ← rot_sub, ← scale_sub,
    ← rot_sub, Common.image, Common.image, add_sub_cancel_right, add_sub_cancel_right]

theorem honestGap : HonestGap := by
  intro b A c s y g r j w
  refine congrArg centred ?_
  rw [app_response, rot_add, rot_sub]
  generalize rot (turn g j) w = x₁
  generalize rot (turn g j) (Common.image A y) = x₂
  generalize rot (turn g j) (modq y.2) = x₃
  generalize scale c (rot (turn r j) (Common.image A s)) = x₄
  generalize scale c (rot (turn r j) (modq s.2)) = x₅
  abel

theorem scale_list_sum {ι : Type} {n : ℕ} (c : Fin 256 → ℤ) (l : List ι) (f : ι → Vec n S) :
    scale c (l.map f).sum = (l.map fun i => scale c (f i)).sum := by
  induction l with
  | nil => exact scale_zero c
  | cons x l ih => simp only [List.map_cons, List.sum_cons, scale_add, ih]
theorem app_modq_list_sum {ι : Type} (A : Mat) (l : List ι) (f : ι → Vec 7 ℤ) :
    A.app (modq (l.map f).sum) = (l.map fun i => A.app (modq (f i))).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, modq_zero, app_zero]
  | cons x l ih => simp only [List.map_cons, List.sum_cons, modq_add, app_add, ih]
theorem list_sum_map_sub {ι M : Type} [AddCommGroup M] (l : List ι) (f f' : ι → M) :
    (l.map fun i => f i - f' i).sum = (l.map f).sum - (l.map f').sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem honestSum : HonestSum := by
  intro A c κ g r S s y W
  set t := turned r (S.map fun i => Common.image A (s i)) with ht'
  set z := modq ((responses g r c S s y).sum + unit κ) with hz'
  have ht : scaleUp (high t) = t - modq (low t) := eq_sub_of_add_eq (scaleUp_high_add_low t)
  have hz : A.app z = turned g (S.map fun i => Common.image A (y i)) - turned g (S.map fun i => modq (y i).2) +
      (scale c t - scale c (turned r (S.map fun i => modq (s i).2))) + rot κ.val (column A) := by
    simp only [hz', ht', responses, modq_add, app_add, app_unit, app_modq_list_sum, app_response, List.sum_map_add, list_sum_map_sub,
      turned_map, scale_list_sum]
  rw [hz, ht, scale_sub, noise, ← ht']
  generalize turned g (S.map fun i => Common.image A (y i)) = x₁
  generalize turned g (S.map fun i => modq (y i).2) = x₂
  generalize scale c (turned r (S.map fun i => modq (s i).2)) = x₃
  generalize scale c (modq (low t)) = x₄
  generalize scale c t = x₅
  generalize rot (κ.val : ZMod 512) (column A) = x₆
  abel

theorem rounding : Rounding := by
  intro b g ws
  have h := dec_sum_enc b (ws.zipIdx.map fun x => rot (turn g x.2) x.1)
  rw [List.length_map, List.length_zipIdx, List.map_map] at h
  rw [turned_map, turned]
  simpa only [Function.comp_def, enc_rot] using h

/-! ## Any responses -/
theorem stands_turnedFrom {b : ℕ} (g : Fin 128 → ZMod 512) (l : List (Pad b)) (n : ℕ) (i : Fin (8 * 256)) :
    Stands b (turnedFrom g l n i) (turnedFrom g (l.map ShortLived.dec) n i) (l.length * 2 ^ b) := by
  induction l generalizing n with
  | nil => rw [List.length_nil, zero_mul]; exact Stands.zero
  | cons x l ih =>
    rw [List.map_cons, turnedFrom_cons, turnedFrom_cons, List.length_cons, add_mul, one_mul, add_comm (l.length * 2 ^ b)]
    exact (stands_rot (stands_dec x) _ i).add (ih _)
theorem modq_list_sum {ι : Type} {n : ℕ} (l : List ι) (f : ι → Vec n ℤ) : modq (l.map f).sum = (l.map fun i => modq (f i)).sum := by
  induction l with
  | nil => exact modq_zero
  | cons x l ih => simp only [List.map_cons, List.sum_cons, modq_add, ih]
theorem sum_map_zipIdx {ι M : Type} [AddCommMonoid M] (l : List ι) (f : ι → M) :
    (l.zipIdx.map fun x => f x.1).sum = (l.map f).sum := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
  rfl

theorem anySum : AnySum := by
  intro b A c κ g l W t err gaps
  refine ⟨?_, ?_⟩
  · have ht : scaleUp (high t) = t - modq (low t) := eq_sub_of_add_eq (scaleUp_high_add_low t)
    have hg : modq gaps = turned g (l.map fun x => ShortLived.dec x.1) + scale c t - A.app (modq (l.map (·.2.2)).sum) := by
      simp only [gaps, t, gap, modq_list_sum, modq_centred, list_sum_map_sub, List.sum_map_add, turned_map, scale_list_sum]
      rw [sum_map_zipIdx l fun x => scale c x.2.1, sum_map_zipIdx l fun x => A.app (modq x.2.2), ← app_modq_list_sum,
        modq_list_sum]
    rw [hg, ht, scale_sub, modq_add, app_add, app_unit]
    simp only [err]
    generalize turned g (l.map fun x => ShortLived.dec x.1) = x₁
    generalize A.app (modq (l.map (·.2.2)).sum) = x₂
    generalize scale c (modq (low t)) = x₄
    generalize scale c t = x₅
    generalize rot (κ.val : ZMod 512) (column A) = x₆
    clear_value W
    abel
  · have h := size_of_stands (stands_dec (turned g (l.map (·.1)))) (stands_turnedFrom g (l.map (·.1)) 0)
    rw [List.map_map, List.length_map, ← turned_eq] at h
    refine Nat.le_of_mul_le_mul_left (?_ : 2 ^ b * _ ≤ 2 ^ b * _) (by positivity)
    calc 2 ^ b * (2 * size (centred err)) = 2 * 2 ^ b * size (centred err) := by ring
      _ ≤ 2 ^ b + l.length * 2 ^ b := h
      _ = 2 ^ b * (l.length + 1) := by ring
end Nilas
