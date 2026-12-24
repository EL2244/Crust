import Refine.RangeKeys.Statement.Order
import Refine.RangeKeys.Proof.Game.Oracles
/-! # The code's sampler on reordered bytes -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std
open Refine.Nilas (first weights)
open Refine.Nilas.Code (place drawnVec_first weights_of)

theorem row_lengths {r : ShortLived.Row} (h : r ∈ ShortLived.rows) :
    r.s1.length ≤ 5 ∧ r.s2.length ≤ 4 ∧ r.y1.length ≤ 5 ∧ r.y2.length ≤ 4 := by
  simp only [ShortLived.rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The places for u and u' weights. -/
def spotFor (u u' : ℕ) : Spots → ℕ
  | .inl (i, j, b) => if j.val < u then 4096 * u * (i / 256) + 4096 * j + 16 * (i % 256) + b
      else 4096 * u * 5 + 4096 * u' * 6 + 16 * (i * (5 - u) + (j - u)) + b
  | .inr (i, j, b) => if j.val < u' then 4096 * u * 5 + 4096 * u' * (i / 256) + 4096 * j + 16 * (i % 256) + b
      else 4096 * u * 5 + 4096 * u' * 6 + 16 * 1280 * (5 - u) + 16 * (i * (4 - u') + (j - u')) + b
theorem spot_eq (Y : Setting) (a : ℕ) : Y.spot a = spotFor (Y.rowWeights a).1.length (Y.rowWeights a).2.length := by
  funext z; rcases z with ⟨i, j, b⟩ | ⟨i, j, b⟩ <;> rfl
theorem spotFor_lt {u u' : ℕ} (hu : u ≤ 5) (hu' : u' ≤ 4) (z : Spots) : spotFor u u' z < 270336 := by
  rcases z with ⟨i, j, b⟩ | ⟨i, j, b⟩ <;> simp only [spotFor] <;> have := i.isLt <;> have := j.isLt <;> have := b.isLt <;>
    split_ifs <;> interval_cases u <;> interval_cases u' <;> omega
set_option maxHeartbeats 2000000 in
theorem inj_ll {u u' : ℕ} (hu : u ≤ 5) (hu' : u' ≤ 4) {i i' : Fin (5 * 256)} {j j' : Fin 5} {b b' : Fin 16}
    (e : spotFor u u' (.inl (i, j, b)) = spotFor u u' (.inl (i', j', b'))) : i = i' ∧ j = j' ∧ b = b' := by
  simp only [spotFor] at e
  have := i.isLt; have := j.isLt; have := b.isLt; have := i'.isLt; have := j'.isLt; have := b'.isLt
  simp only [Fin.ext_iff]
  split_ifs at e <;> interval_cases u <;> omega
set_option maxHeartbeats 2000000 in
theorem inj_rr {u u' : ℕ} (_hu : u ≤ 5) (hu' : u' ≤ 4) {i i' : Fin (6 * 256)} {j j' : Fin 4} {b b' : Fin 16}
    (e : spotFor u u' (.inr (i, j, b)) = spotFor u u' (.inr (i', j', b'))) : i = i' ∧ j = j' ∧ b = b' := by
  simp only [spotFor] at e
  have := i.isLt; have := j.isLt; have := b.isLt; have := i'.isLt; have := j'.isLt; have := b'.isLt
  simp only [Fin.ext_iff]
  split_ifs at e <;> interval_cases u' <;> omega
set_option maxHeartbeats 2000000 in
theorem inj_lr {u u' : ℕ} (hu : u ≤ 5) (hu' : u' ≤ 4) {i : Fin (5 * 256)} {j : Fin 5} {b : Fin 16} {i' : Fin (6 * 256)}
    {j' : Fin 4} {b' : Fin 16} : spotFor u u' (.inl (i, j, b)) ≠ spotFor u u' (.inr (i', j', b')) := by
  simp only [spotFor]
  have := i.isLt; have := j.isLt; have := b.isLt; have := i'.isLt; have := j'.isLt; have := b'.isLt
  split_ifs <;> interval_cases u <;> interval_cases u' <;> omega
theorem spotFor_inj {u u' : ℕ} (hu : u ≤ 5) (hu' : u' ≤ 4) : Function.Injective (spotFor u u') := by
  rintro (⟨i, j, b⟩ | ⟨i, j, b⟩) (⟨i', j', b'⟩ | ⟨i', j', b'⟩) e
  · obtain ⟨rfl, rfl, rfl⟩ := inj_ll hu hu' e; rfl
  · exact absurd e (inj_lr hu hu')
  · exact absurd e.symm (inj_lr hu hu')
  · obtain ⟨rfl, rfl, rfl⟩ := inj_rr hu hu' e; rfl

/-- Weights beyond a list count zero. -/
theorem sum_weights (ws : List ℕ) {k : ℕ} (hk : ws.length ≤ k) (G : Fin k → ℤ) (H : Fin ws.length → ℤ)
    (e : ∀ m : Fin ws.length, G ⟨m.val, by omega⟩ = H m) :
    ∑ j : Fin k, (ws.getD j.val 0 : ℤ) * G j = ∑ m : Fin ws.length, (ws.get m : ℤ) * H m := by
  let F : ℕ → ℤ := fun j => (ws.getD j 0 : ℤ) * if h : j < k then G ⟨j, h⟩ else 0
  have l : ∑ j : Fin k, (ws.getD j.val 0 : ℤ) * G j = ∑ j ∈ Finset.range k, F j := by
    rw [← Fin.sum_univ_eq_sum_range F k]; exact Finset.sum_congr rfl fun j _ => by simp [F, j.isLt]
  have r : ∑ m : Fin ws.length, (ws.get m : ℤ) * H m = ∑ j ∈ Finset.range ws.length, F j := by
    rw [← Fin.sum_univ_eq_sum_range F ws.length]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [F, dif_pos (show m.val < k by omega), e, List.getD_eq_getElem _ _ m.isLt, List.get_eq_getElem]
  rw [l, r]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hk) fun j _ hj => ?_).symm
  simp only [F, List.getD_eq_default _ _ (by simpa using hj), Nat.cast_zero, zero_mul]

theorem reorders : Reorders := fun Y hY a => by
  obtain ⟨l1, l2, l3, l4⟩ := row_lengths hY.1
  obtain ⟨-, w1, w2, w3, w4, -⟩ := hY.2
  set u := (Y.rowWeights a.val).1.length with hu
  set u' := (Y.rowWeights a.val).2.length with hu'
  have b1 : u ≤ 5 := by simp only [hu, Setting.rowWeights]; split <;> assumption
  have b2 : u' ≤ 4 := by simp only [hu', Setting.rowWeights]; split <;> assumption
  refine ⟨fun z => ⟨Y.spot a.val z, by rw [spot_eq]; exact spotFor_lt b1 b2 z⟩, fun z z' e => ?_, fun _ => rfl, fun D => ?_⟩
  · have := congrArg Fin.val e; simp only [spot_eq] at this; exact spotFor_inj b1 b2 this
  set s : ℕ → Fin 256 := ((List.ofFn D)[·]!)
  have get : ∀ z (h : Y.spot a.val z < 270336), D ⟨Y.spot a.val z, h⟩ = s (spotFor u u' z) := fun z h => by
    have e : Y.spot a.val z = spotFor u u' z := by rw [spot_eq]
    rw [e] at h
    simp only [s]
    rw [getElem!_pos (List.ofFn D) (spotFor u u' z) (by rw [List.length_ofFn]; exact h), List.getElem_ofFn]
    exact congrArg D (Fin.ext e)
  have both : ∀ (w₁ w₂ : Std.Array I32 6#usize) (ws ws' : List ℕ), Refine.Nilas.inUse w₁ = ws.map (↑) →
      Refine.Nilas.inUse w₂ = ws'.map (↑) → ws.length = u → ws'.length = u' → Y.scales a.val = (weights w₁, weights w₂) →
      Y.sam a D = (fun i => _root_.RangeKeys.Sampler.coef ws fun j b => D ⟨Y.spot a.val (.inl (i, j, b)), by
        rw [spot_eq]; exact spotFor_lt b1 b2 _⟩,
        fun i => _root_.RangeKeys.Sampler.coef ws' fun j b => D ⟨Y.spot a.val (.inr (i, j, b)), by
        rw [spot_eq]; exact spotFor_lt b1 b2 _⟩) := fun w₁ w₂ ws ws' h1 h2 e1 e2 sc => by
    obtain ⟨d1, -⟩ := weights_of h1
    obtain ⟨d2, -⟩ := weights_of h2
    have rd : Y.reads a.val = 4096 * u * 5 + 4096 * u' * 6 := by rw [Setting.reads, sc, d1, d2, e1, e2]
    simp only [Setting.sam, sc, rd, d1, e1]
    rw [drawnVec_first h1 s (by omega), drawnVec_first h2 s (by omega)]
    have k1 : ws.length ≤ 5 := e1 ▸ b1
    have k2 : ws'.length ≤ 4 := e2 ▸ b2
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> dsimp only <;> symm <;> unfold _root_.RangeKeys.Sampler.coef
    · refine sum_weights _ k1 _ _ fun m => congrArg (fun v => ShortLived.Draw.signed (ShortLived.Draw.num v)) (funext fun b => ?_)
      refine (get _ _).trans (congrArg s ?_)
      have mu : m.val < u := e1 ▸ m.isLt
      simp only [spotFor, place, if_pos mu, e1]; omega
    · refine sum_weights _ k2 _ _ fun m => congrArg (fun v => ShortLived.Draw.signed (ShortLived.Draw.num v)) (funext fun b => ?_)
      refine (get _ _).trans (congrArg s ?_)
      have mu : m.val < u' := e2 ▸ m.isLt
      simp only [spotFor, place, if_pos mu, e2]
  show _ = if a.val < Y.G.ks then _ else _
  unfold _root_.RangeKeys.Sampler.shapeOf
  by_cases c : a.val < Y.G.ks
  · rw [if_pos c]
    exact both _ _ _ _ w1 w2 (by simp [hu, Setting.rowWeights, c]) (by simp [hu', Setting.rowWeights, c]) (if_pos c)
  · rw [if_neg c]
    exact both _ _ _ _ w3 w4 (by simp [hu, Setting.rowWeights, c]) (by simp [hu', Setting.rowWeights, c]) (if_neg c)

end Refine.RangeKeys.Code
