import Moulin.Proof.Engine.BaseEach
import Moulin.Proof.Engine.BaseSame
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {exact : Bool}
attribute [local irreducible] poly co In Quiet elt

theorem Base.option_ext {p p' : PMF (Option β)} (h : ∀ x, p (some x) = p' (some x)) : p = p' := by
  have h1 := (ENNReal.tsum_eq_add_tsum_ite (f := p) none).symm.trans p.tsum_coe
  have h2 := (ENNReal.tsum_eq_add_tsum_ite (f := p') none).symm.trans p'.tsum_coe
  refine PMF.ext fun o => ?_
  cases o with
  | some x => exact h x
  | none =>
    refine (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top (h1 ▸ le_add_self))).1
      ((h1.trans h2.symm).trans (congrArg (p' none + ·) (tsum_congr fun o => ?_)))
    cases o <;> simp [h]
theorem Base.same_shift [AddGroup β] {q : PartyProg G β} (hq : Quiet q) (T : β → Prop) (s : β)
    (h : ∀ x, T x → lawD exact q (x - s) = lawD exact q x) {f f' : β → Option β}
    (hf : ∀ y x, f y = some x ↔ T (y + s) ∧ y + s = x) (hf' : ∀ y x, f' y = some x ↔ T y ∧ y = x) (k : Option β → PartyProg G α) :
    Same exact (q >>= fun y => k (f y)) (q >>= fun y => k (f' y)) := by
  refine (Same.change hq (hq.map f') f ?_ k).trans (by rw [bind_map_left]; exact Same.refl _)
  rw [lawD_map]
  refine Base.option_ext fun x => ?_
  rw [PMF.map_apply, PMF.map_apply,
    tsum_eq_single (x - s) fun y hy => by exact if_neg fun e => hy (eq_sub_of_add_eq ((hf y x).1 e.symm).2),
    tsum_eq_single x fun y hy => by exact if_neg fun e => hy ((hf' y x).1 e.symm).2]
  by_cases hx : T x
  · rw [if_pos ((hf _ x).2 ⟨by rwa [sub_add_cancel], sub_add_cancel _ _⟩).symm, if_pos ((hf' x x).2 ⟨hx, rfl⟩).symm, h x hx]
  · rw [if_neg fun e => hx (by simpa only [sub_add_cancel] using ((hf _ x).1 e.symm).1),
      if_neg fun e => hx ((hf' x x).1 e.symm).1]
theorem Base.ite_some_iff {c c' : Prop} {_ : Decidable c} {y x : β} (h : c ↔ c') :
    (if c then some y else none) = some x ↔ c' ∧ y = x := by
  rw [← h, Option.ite_none_right_eq_some, Option.some.injEq]
theorem Base.cube_shift (b : (x : Port G) → PMF x.Reply) {Λ ε : ℕ} {s x : ℤ} (hs : s.natAbs ≤ ε) (hx : Inner Λ ε x) :
    lawOf b (interval (G := G) Λ) (x - s) = lawOf b (interval (G := G) Λ) x := by
  obtain ⟨h1, h2⟩ := hx
  rw [lawOf_cube b (by omega), lawOf_cube b (by omega), if_pos (by omega), if_pos (by omega)]

theorem mean_cube_inner {Λ ε : ℕ} (hε : ε ≤ Λ) {s : ℤ} (hs : s.natAbs ≤ ε) :
    mean (lawD exact (interval (G := G) Λ)) (fun y => if Inner Λ ε (y + s) then 1 else 0) = (Λ - ε : ℕ) / Λ := by
  rcases Nat.eq_zero_or_pos Λ with rfl | hΛ
  · rw [mean_congr _ (g' := fun _ => 0) fun y _ => if_neg fun h => by obtain ⟨h1, h2⟩ := h; omega, mean_const]; simp
  rw [mean, lawD_eq, tsum_eq_sum (s := Ico (-Λ + ε - s) (Λ - ε - s)) fun y hy => by
      rw [if_neg fun h => hy (by obtain ⟨h1, h2⟩ := h; rw [mem_Ico]; omega), mul_zero],
    sum_congr rfl (g := fun _ => ((2 * Λ : ℕ) : ℝ≥0∞)⁻¹) fun y hy => by
      rw [mem_Ico] at hy
      rw [lawOf_cube _ hΛ, if_pos (by omega), if_pos ⟨by omega, by omega⟩, mul_one],
    sum_const, Int.card_Ico, show ((Λ : ℤ) - ε - s - (-Λ + ε - s)).toNat = 2 * (Λ - ε) by omega, nsmul_eq_mul,
    ← div_eq_mul_inv, Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
theorem same_cube {Λ ε : ℕ} {s : ℤ} (hs : s.natAbs ≤ ε) (k : Option ℤ → PartyProg G α) :
    Same exact (do let y ← interval Λ; k (if Inner Λ ε (y + s) then some (y + s) else none))
      (do let y ← interval Λ; k (if Inner Λ ε y then some y else none)) :=
  Base.same_shift (Quiet.cube Λ) (Inner Λ ε) s (fun x hx => by rw [lawD_eq]; exact Base.cube_shift _ hs hx)
    (fun _ _ => Base.ite_some_iff .rfl) (fun _ _ => Base.ite_some_iff .rfl) k
end Moulin.Engine
