-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopAlgReads`.
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgShift
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {x x' : Bool → Party G → Vals} {γ γ' : ℕ → Broadcast G}
attribute [local irreducible] Check.instFintypeF4 instFintypeF8

theorem seats_old {b : Bool} {j : Party G} (h : j ∈ dealtTo t b) : j ∈ t.parties := by
  have := mem_seats.1 h
  cases b
  · exact this
  · exact t.holders_subset this
theorem core_seats {b : Bool} {j : Party G} (h : j ∈ core t b) : j ∈ dealtTo t b ∧ j ∉ G.corrupt := by
  have := List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
  exact ⟨this.1, by simpa using this.2⟩
theorem through_congr {s : Finset (Party G)} {u u' : Party G → Vals} (h : ∀ j ∈ s, u' j = u j) (e : ℕ) :
    through G.point s u' e = through G.point s u e := sum_congr rfl fun j hj => by rw [h j hj]

section points
variable (h : ∀ b, ∀ j ∈ dealtTo t b, j ∉ G.corrupt → x' b j = x b j)
include h
theorem core_congr (b : Bool) (e : ℕ) : through G.point (core t b) (x' b) e = through G.point (core t b) (x b) e :=
  through_congr (fun j hj => h b j (core_seats hj).1 (core_seats hj).2) e
theorem values_congr : values t x' = values t x := by
  funext b n
  simp only [values, core_congr h]
theorem err_congr {b : Bool} {j : Party G} (hj : j ∈ dealtTo t b) (hc : j ∉ G.corrupt) : err t x' b j = err t x b j := by
  rw [err, err, core_congr h, h b j hj hc]
end points
theorem roots_congr (h : ∀ b, ∀ j ∈ dealtTo t b, j ∉ G.corrupt → err t x' b j = err t x b j) :
    (FitP t x' ↔ FitP t x) ∧ rootsP t x' = rootsP t x ∧ badQ t x' = badQ t x := by
  refine ⟨forall_congr' fun b => forall₂_congr fun j hj => forall_congr' fun hc => by rw [h b j hj hc], ?_, ?_⟩
  · ext r
    simp only [rootsP, mem_filter, mem_univ, true_and]
    exact forall_congr' fun b => forall₂_congr fun j hj => forall_congr' fun hc => by rw [h b j hj hc]
  · refine if_congr (forall₂_congr fun j hj => forall_congr' fun hc => by rw [h true j hj hc]) rfl ?_
    ext r
    simp only [rootsQ, mem_filter, mem_univ, true_and]
    exact forall₂_congr fun j hj => forall_congr' fun hc => by rw [h true j hj hc]

theorem claims_congr (h : ∀ n ≤ 11, γ' n = γ n) : checked t γ' = checked t γ ∧ spent t γ' = spent t γ := by
  have g : got t γ' = got t γ := by
    funext s j
    simp only [got, h 3 (by norm_num), h 11 le_rfl]
  have c : checkedAt t γ' = checkedAt t γ := by
    funext n
    simp only [checkedAt, g, h 3 (by norm_num)]
  exact ⟨by rw [checked, checked, c], by rw [spent, spent, h 3 (by norm_num), h 7 (by norm_num)]⟩
theorem upTo_congr {v : ℕ} (hv : v < 3) (h : ∀ n ≤ 11 + 2 * v, γ' n = γ n) : upTo t γ' v = upTo t γ v := by
  have c := claims_congr (t := t) fun n hn => h n (by omega)
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · simp only [upTo, c.1, c.2]
  · simp only [upTo, course, listed, c.1, c.2, h 12 (by norm_num), h 13 le_rfl]
  · simp only [upTo, course, listed, c.1, c.2, h 12 (by norm_num), h 13 (by norm_num), h 14 (by norm_num), h 15 le_rfl]

theorem badReads : BadReads := by
  intro G t _ x x' γ γ' v h hγ
  have R := roots_congr fun b j hj hc => err_congr h hj hc
  have V := values_congr h
  match v with
  | 0 =>
    have e : bad0 t x' γ' = bad0 t x γ := if_congr R.1 (by rw [V, upTo_congr (by norm_num) hγ]) (by rw [R.2.1])
    simp only [Bad, V, e]
  | 1 => simp only [Bad, V, upTo_congr (v := 1) (by norm_num) hγ]
  | 2 => simp only [Bad, V, upTo_congr (v := 2) (by norm_num) hγ]
  | _ + 3 => simp only [Bad, coinQ, core_congr h, R.2.2]
end MoulinHelped.Adaptive.Packed.Halt
