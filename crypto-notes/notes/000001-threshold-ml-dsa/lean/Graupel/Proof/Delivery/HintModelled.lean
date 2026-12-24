import Graupel.Proof.Delivery.HintPlan
import Graupel.Proof.Top.LiveHint
open Common
/-! # Graupel: over A and the pads the points of the model are uniform, and a win gives a light hint -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Function Common Graupel.Live
open scoped BigOperators

/-- A map that follows every shift of its values carries the uniform law to the uniform law. -/
theorem expect_shift {G H : Type} [Add G] [AddGroup H] {_ : Fintype G} {_ : Fintype H} (Φ : G → H) (f : H → ℝ)
    (bij : ∀ σ : G, Bijective (· + σ)) (h : ∀ b : H, ∃ σ, ∀ g, Φ (g + σ) = Φ g + b) [Nonempty G] :
    𝔼 g, f (Φ g) = 𝔼 b, f b := by
  choose σ hσ using h
  calc 𝔼 g, f (Φ g) = 𝔼 b : H, 𝔼 g, f (Φ g) := (Fintype.expect_const _).symm
    _ = 𝔼 b : H, 𝔼 g, f (Φ g + b) := expect_congr rfl fun b _ =>
        (Fintype.expect_bijective _ (bij (σ b)) _ _ fun g => by rw [hσ]).symm
    _ = 𝔼 g, 𝔼 b : H, f (Φ g + b) := expect_comm ..
    _ = 𝔼 _g : G, 𝔼 b : H, f b := expect_congr rfl fun g _ => Fintype.expect_equiv (Equiv.addLeft (Φ g)) _ _ fun _ => rfl
    _ = _ := Fintype.expect_const _

theorem add_app (A B : Mat) (v : Vec 5 Fq) : Mat.app (A + B) v = A.app v + B.app v := by
  funext i
  simp only [Mat.app, ringMul, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem modq_sub {n : ℕ} (u v : Vec n ℤ) : modq (u - v) = modq u - modq v := by
  funext i; simp [modq]
theorem modq_rest (S : Finset Party) (s : Pair) (c : Challenge) (y : Party → Pair) :
    modq (rest S s c y) = ∑ j ∈ S, modq (y j).2 + scale c (modq s.2) := by
  rw [← modq_scale]
  funext i; simp [modq, rest, Finset.sum_apply]
theorem modq_low (t : Point) : modq (low t) = t - fun i => ((high t i).val * 2 ^ 13 : Fq) := by
  funext i
  have lt : (t i).val < 8380417 := ZMod.val_lt _
  have e : ((high t i).val : ℤ) * 8192 = (t i).val - modpm (t i).val 8192 := by
    simp only [high_form, Fin.val_ofNat, modpm]
    split_ifs <;> omega
  have := congrArg (Int.cast : ℤ → Fq) e
  push_cast at this
  simp only [modq, low_form, Pi.sub_apply]
  rw [ZMod.natCast_zmod_val] at this
  linear_combination this

theorem first_sorted {n : ℕ} (f : Fin n → ℤ) (k d : Fin n) (h : ∀ k' ≠ k, f k < f k') :
    ((List.finRange n).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k').getD 0 d = k := by
  have sorted := List.pairwise_mergeSort (le := fun k k' : Fin n => decide (f k < f k' ∨ f k = f k' ∧ k ≤ k'))
    (fun a b c => by simp only [decide_eq_true_eq]; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (List.finRange n)
  have mem : k ∈ (List.finRange n).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k' :=
    List.mem_mergeSort.2 (List.mem_finRange k)
  generalize ((List.finRange n).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k') = l at sorted mem
  obtain _ | ⟨a, l⟩ := l
  · cases mem
  · by_contra ne
    have ne : a ≠ k := ne
    have le := List.rel_of_pairwise_cons sorted ((List.mem_cons.1 mem).resolve_left ne.symm)
    have := h a ne
    simp only [decide_eq_true_eq] at le
    omega
/-- An offset whose score is least alone has rank 0. -/
theorem least_of_unique (A : Mat) (w : Rounded) (k : Fin 8192)
    (h : ∀ k' ≠ k, score (offsetPoint A w k) < score (offsetPoint A w k')) : rankedOffset A w 0 = k :=
  first_sorted (fun k => score (offsetPoint A w k)) k 0 h

variable (S : Finset Party) (lead : Party) (s : Pair) (c : Challenge) (y : Party → Pair)
/-- The points of the model for a matrix and pads. -/
def toModel (x : Mat × (Party → Point)) : Model :=
  (_root_.Common.image x.1 (y lead) - ∑ i ∈ S.erase lead, x.2 i, fun j => _root_.Common.image x.1 (y j) + x.2 j, column x.1 0, column x.1 1,
    _root_.Common.image x.1 s)
variable {S lead s c y}

theorem toModel_shift (hl : lead ∈ S) (span : Spans (∑ j ∈ S, modq (y j).1) (modq s.1)) (b : Model) :
    ∃ σ, ∀ x, toModel S lead s y (x + σ) = toModel S lead s y x + b := by
  obtain ⟨v, r, a0, a1, t⟩ := b
  obtain ⟨B, hB⟩ := span (a0, a1, v + ∑ j ∈ S.erase lead, r j, t)
  simp only [Prod.mk.injEq] at hB
  obtain ⟨h0, h1, hy, hs⟩ := hB
  rw [app_total, ← add_sum_erase S _ hl] at hy
  refine ⟨(B, fun j => r j - B.app (modq (y j).1)), fun x => ?_⟩
  simp only [toModel, _root_.Common.image, Prod.fst_add, Prod.snd_add, add_app, Prod.mk_add_mk, Prod.mk.injEq, Pi.add_apply]
  refine ⟨?_, funext fun j => ?_, ?_, ?_, ?_⟩
  · rw [sum_add_distrib, sum_sub_distrib, eq_sub_of_add_eq hy]; abel
  · rw [Pi.add_apply]; abel
  · rw [← h0]; rfl
  · rw [← h1]; rfl
  · rw [hs]; abel

theorem wClear_eq (hl : IsLeast (S : Set Party) lead) (x : Mat × (Party → Point)) : wClear S x.1 y x.2 =
    round14 (toModel S lead s y x).1 + ∑ j ∈ S.erase lead, round14 ((toModel S lead s y x).2.1 j) := by
  rw [wClear, ← add_sum_erase S _ hl.1, if_pos hl, ← sub_eq_add_neg]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  rw [if_neg fun h => ne_of_mem_erase hj (h.unique hl)]
  rfl
theorem digits_eq (hl : IsLeast (S : Set Party) lead) (x : Mat × (Party → Point)) (k : Fin 8192) :
    digits (S.erase lead) (toModel S lead s y x) k = offsetPoint x.1 (wClear S x.1 y x.2) k := by
  rw [wClear_eq (s := s) hl]; rfl
theorem point_eq (hl : lead ∈ S) (x : Mat × (Party → Point)) (k : Fin 8192) :
    point (S.erase lead) (rest S s c y) c (toModel S lead s y x) k =
      x.1.app (∑ i ∈ S, modq (y i).1 + scale c (modq s.1) + offset k) -
        scale c fun i => ((high (_root_.Common.image x.1 s) i).val * 2 ^ 13 : Fq) := by
  rw [app_add, app_add, app_total, app_scale, app_offset, point, modq_sub, modq_rest, modq_scale, modq_low, scale_sub,
    ← add_sum_erase S (fun j => x.1.app (modq (y j).1)) hl, ← add_sum_erase S (fun j => modq (y j).2) hl]
  simp only [toModel]
  generalize (scale c fun i => ((high (_root_.Common.image x.1 s) i).val * 2 ^ 13 : Fq)) = u
  simp only [_root_.Common.image, scale_add, sum_add_distrib]
  abel

theorem light_of_wins (hl : IsLeast (S : Set Party) lead) (x : Mat × (Party → Point))
    (h : Wins (S.erase lead) (rest S s c y) c (toModel S lead s y x)) :
    weight (responseClear S x.1 s y x.2 0 c).h ≤ 55 := by
  obtain ⟨k, best, light⟩ := h
  simp only [digits_eq hl] at best
  have e : (responseClear S x.1 s y x.2 0 c).h = hints (S.erase lead) (rest S s c y) c (toModel S lead s y x) k := by
    unfold hints
    rw [point_eq hl.1, digits_eq hl]
    simp only [responseClear, least_of_unique _ _ k best]
    rfl
  rwa [e]

theorem modelled : Modelled := fun S lead s c y hl span => by
  rw [← expect_shift (toModel S lead s y) _ (fun σ => (Equiv.addRight σ).bijective) (toModel_shift hl.1 span)]
  refine expect_le_expect fun x _ => ?_
  unfold ind
  split_ifs with a b
  · exact le_rfl
  · exact absurd (light_of_wins hl x a) b
  · exact zero_le_one
  · exact le_rfl
end Graupel.Luck.Hint
