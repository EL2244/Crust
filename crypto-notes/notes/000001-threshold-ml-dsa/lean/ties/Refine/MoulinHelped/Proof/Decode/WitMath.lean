import Refine.MoulinHelped.Proof.Decode.WitSpec
import MoulinHelped.Witness.Controls.JudgeSingle
open Common MoulinMajority MoulinHelped
/-! # The points of these misfits -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Finset
open MoulinHelped.Ablation.Judge (fit_place judge_go judge_stop)
variable {G : Setup} {ρ : ℕ}

section
variable (hG : G.Ok) {S : List (Party G)} (hS : S.Nodup) (hon : ∀ i ∈ S, i ∈ G.members ρ) {l : Party G} (hl : l ∈ S)
  {v : Party G → Twin} {A : ℕ → Twin} (hA : ∀ j ∈ S, j ≠ l → v j = curve (G.f ρ) A (G.point j))
  (hv : v l ≠ curve (G.f ρ) A (G.point l))
include hG hS hon hl hA hv
theorem lone_misfits (h : G.f ρ + 2 ≤ S.length) : fit G.point S.toFinset (G.f ρ) v = none := by
  cases hc : fit G.point S.toFinset (G.f ρ) v with
  | none => rfl
  | some c =>
    have hs := fit_spec hc
    have hu : ∀ k ≤ G.f ρ, c k = A k := curve_unique (s := S.toFinset.erase l)
      ((point_injOn hG ρ).mono fun j hj => hon j (List.mem_toFinset.1 (mem_of_mem_erase hj))) (fun j _ => (point_le hG j).2)
      (by rw [card_erase_of_mem (List.mem_toFinset.2 hl), List.toFinset_card_of_nodup hS]; omega)
      fun j hj => by rw [← hs j (mem_of_mem_erase hj), hA j (List.mem_toFinset.1 (mem_of_mem_erase hj)) (ne_of_mem_erase hj)]
    exact absurd (by rw [hs l (List.mem_toFinset.2 hl), curve_congr hu]) hv
theorem lone_decodes (h : G.f ρ + 3 ≤ S.length) : ∃ c, decode ρ v S = some c ∧ off ρ v c S = [l] := by
  have : #({l} ∩ S.toFinset) ≤ 1 := (card_le_card inter_subset_left).trans (by simp)
  obtain ⟨c, hc, hcA⟩ := decode_honest (L := {l}) hG hS hon (fun j hj h => hA j hj (by simpa using h)) (by omega)
  refine ⟨c, hc, ?_⟩
  have : off ρ v c S = S.filter (· = l) := List.filter_congr fun j hj => by
    rw [curve_congr hcA]
    by_cases e : j = l
    · simp [e, hv.symm]
    · simp [e, hA j hj e]
  rw [this, List.filter_eq, List.count_eq_one_of_mem hS hl]; rfl
end
theorem misfit_at {x : Party G → Vals} {s : List (Party G)} {k : ℕ} (h : fit G.point s.toFinset (G.f ρ) (x · k) = none)
    (h' : ∀ j < k, (fit G.point s.toFinset (G.f ρ) (x · j)).isSome) : misfitValue ρ x s = some (x · k) := by
  unfold misfitValue
  rw [dif_pos ⟨k, h⟩, (Nat.find_eq_iff _).2 ⟨h, fun j hj e => by have := h' j hj; simp [e] at this⟩]
theorem misfit_nowhere {x : Party G → Vals} {s : List (Party G)} (h : ∀ j, (fit G.point s.toFinset (G.f ρ) (x · j)).isSome) :
    misfitValue ρ x s = none := by
  unfold misfitValue
  rw [dif_neg fun ⟨j, e⟩ => by have := h j; simp [e] at this]

def honest (k m : ℕ) : Twin := if k = 0 ∧ m = 1 then (1, 0) else if k = 1 ∧ m = 2 then (0, 1) else 0
theorem curve_honest (k e : ℕ) : curve 2 (honest k) e =
    if k = 0 then ((e : Moulin.Fp), 0) else if k = 1 then (0, ((e ^ 2 : ℕ) : Fq)) else 0 := by
  rcases k with _ | _ | k <;> simp [curve, honest, sum_range_succ, Prod.ext_iff]
theorem seven_ok : seven.Ok := (Ablation.Judge.rosters 7 5 (by omega) (by omega) (by omega) (by omega)).1
theorem seven_on (j : Party seven) : j ∈ seven.members 0 := by simp [Setup.members]
theorem seven_committee : Committee seven 0 7 5 partyAt :=
  ⟨seven_ok, (eq_univ_of_forall seven_on).trans (by decide), by decide, rfl, by omega⟩
theorem two_honest (i : Party seven) (k : ℕ) (h0 : ¬ (i = 0 ∧ k = 0)) (h1 : ¬ (i = 1 ∧ k = 1)) :
    pointsOf twoLies i k = curve (seven.f 0) (honest k) (seven.point i) := by
  show _ = curve 2 _ _
  rw [curve_honest]
  rcases k with _ | _ | k <;> fin_cases i <;> first | rfl | simp at h0 h1
theorem one_honest (i : Party seven) (hi : i ∈ ([0, 1, 2, 5, 6] : List (Party seven))) (k : ℕ) (h : ¬ (i = 0 ∧ k = 1)) :
    pointsOf oneLie i k = curve (seven.f 0) (honest k) (seven.point i) := by
  show _ = curve 2 _ _
  rw [curve_honest]
  rcases k with _ | _ | k <;> fin_cases i <;> first | rfl | simp at h hi
theorem two_p : pointsOf twoLies (0 : Party seven) 0 ≠ curve (seven.f 0) (honest 0) (seven.point 0) := by
  show _ ≠ curve 2 _ _
  rw [curve_honest]; intro h; exact absurd (congrArg Prod.fst h) (by decide)
theorem two_q : pointsOf twoLies (1 : Party seven) 1 ≠ curve (seven.f 0) (honest 1) (seven.point 1) := by
  show _ ≠ curve 2 _ _
  rw [curve_honest]; intro h; exact absurd (congrArg Prod.snd h) (by decide)
theorem one_q : pointsOf oneLie (0 : Party seven) 1 ≠ curve (seven.f 0) (honest 1) (seven.point 0) := by
  show _ ≠ curve 2 _ _
  rw [curve_honest]; intro h; exact absurd (congrArg Prod.snd h) (by decide)
theorem fits_of {x : Party seven → Vals} {s : Finset (Party seven)} {k : ℕ}
    (h : ∀ i ∈ s, x i k = curve (seven.f 0) (honest k) (seven.point i)) : (fit seven.point s (seven.f 0) (x · k)).isSome :=
  fit_isSome.2 ⟨honest k, h⟩
theorem fair_of {x : Party seven → Vals} {L K : Finset (Party seven)} {S : List (Party seven)} {k : ℕ}
    (h : ∀ i ∈ S.toFinset \ L, ∀ k, x i k = curve (seven.f 0) (honest k) (seven.point i))
    (h' : fit seven.point S.toFinset (seven.f 0) (x · k) = none) : Finding.Fair 0 L K S { misfit := some x } := by
  refine ⟨⟨by simp, by simp, by simp, ?_⟩, by simp [Finding.Nonempty]⟩
  rintro _ ⟨⟩
  refine ⟨fit_isSome.2 ⟨fun m k => honest k m, fun j hj => funext fun k => by rw [curve_apply, h j hj]⟩, ?_⟩
  cases hc : fit seven.point S.toFinset (seven.f 0) x with
  | none => rfl
  | some c => have := fit_place hc k; simp [h'] at this

theorem two_misfits : fit seven.point ([0, 1, 2, 3, 4, 5, 6] : List (Party seven)).toFinset (seven.f 0) (pointsOf twoLies · 0) = none :=
  lone_misfits seven_ok (by decide) (fun i _ => seven_on i) (l := 0) (by decide) (fun j _ h => two_honest j 0 (by simp [h]) (by simp))
    two_p (by decide)
theorem one_misfits : fit seven.point ([0, 1, 2, 5, 6] : List (Party seven)).toFinset (seven.f 0) (pointsOf oneLie · 1) = none :=
  lone_misfits seven_ok (by decide) (fun i _ => seven_on i) (l := 0) (by decide) (fun j hj h => one_honest j hj 1 (by simp [h]))
    one_q (by decide)
theorem judge_two (p : Selector seven) (hp : p.matched = []) :
    blameByDecoding 0 p [0, 1, 2, 3, 4, 5, 6] (pointsOf twoLies) 8 [] = ([0, 1], none) := by
  have s0 : ([0, 1, 2, 3, 4, 5, 6] : List (Party seven)).filter (· ∉ []) = [0, 1, 2, 3, 4, 5, 6] := by simp
  have s1 : ([0, 1, 2, 3, 4, 5, 6] : List (Party seven)).filter (· ∉ [0]) = [1, 2, 3, 4, 5, 6] := by simp
  have s2 : ([0, 1, 2, 3, 4, 5, 6] : List (Party seven)).filter (· ∉ [0, 1]) = [2, 3, 4, 5, 6] := by simp
  obtain ⟨c, d0, o0⟩ := lone_decodes seven_ok (S := [0, 1, 2, 3, 4, 5, 6]) (by decide) (fun i _ => seven_on i) (l := 0) (by decide)
    (fun j _ h => two_honest j 0 (by simp [h]) (by simp)) two_p (by decide)
  have a1 : ∀ j ∈ ([1, 2, 3, 4, 5, 6] : List (Party seven)), j ≠ 1 → pointsOf twoLies j 1 = _ :=
    fun j _ h => two_honest j 1 (by simp) (by simp [h])
  obtain ⟨c', d1, o1⟩ := lone_decodes seven_ok (by decide) (fun i _ => seven_on i) (by decide) a1 two_q (by decide)
  have m1 := misfit_at (lone_misfits seven_ok (by decide) (fun i _ => seven_on i) (by decide) a1 two_q (by decide)) fun j hj =>
    fits_of fun i hi => two_honest i j (fun h => by simp [h.1] at hi) (by omega)
  have m2 : misfitValue 0 (pointsOf twoLies) ([2, 3, 4, 5, 6] : List (Party seven)) = none :=
    misfit_nowhere fun j => fits_of fun i hi => two_honest i j (fun h => by simp [h.1] at hi) (fun h => by simp [h.1] at hi)
  rw [judge_go p _ _ 7 [] hp (by rw [s0]; exact misfit_at two_misfits (by simp)), s0, d0]
  dsimp only
  rw [o0, if_neg (by decide), List.nil_append, judge_go p _ _ 6 [0] hp (by rw [s1]; exact m1), s1, d1]
  dsimp only
  rw [o1, if_neg (by decide), judge_stop p _ _ 5 _ (by rw [← m2, ← s2]; rfl)]; rfl
theorem one_value : misfitValue 0 (pointsOf oneLie) ([0, 1, 2, 5, 6] : List (Party seven)) = some (pointsOf oneLie · 1) :=
  misfit_at one_misfits fun j hj => fits_of fun i hi => one_honest i (List.mem_toFinset.1 hi) j (by omega)
theorem one_decodes : ∃ c, decode 0 (pointsOf oneLie · 1) ([0, 1, 2, 5, 6] : List (Party seven)) = some c ∧
    off 0 (pointsOf oneLie · 1) c ([0, 1, 2, 5, 6] : List (Party seven)) = [0] :=
  lone_decodes seven_ok (by decide) (fun i _ => seven_on i) (by decide) (fun j hj h => one_honest j hj 1 (by simp [h])) one_q (by decide)
theorem judge_one (p : Selector seven) (hp : p.matched = []) :
    blameByDecoding 0 p [0, 1, 2, 5, 6] (pointsOf oneLie) 6 [] = ([], some (pointsOf oneLie · 1)) := by
  have s0 : ([0, 1, 2, 5, 6] : List (Party seven)).filter (· ∉ []) = [0, 1, 2, 5, 6] := by simp
  obtain ⟨c, d0, o0⟩ := one_decodes
  rw [judge_go p _ _ 5 [] hp (by rw [s0]; exact one_value), s0, d0]
  dsimp only
  rw [o0, if_pos (by decide)]
theorem judge_pair (p : Selector seven) (hp : p.matched = [{3, 4}]) :
    blameByDecoding 0 p [0, 1, 2, 5, 6] (pointsOf oneLie) 6 [] = ([0], none) := by
  have s0 : ([0, 1, 2, 5, 6] : List (Party seven)).filter (· ∉ []) = [0, 1, 2, 5, 6] := by simp
  have s1 : ([0, 1, 2, 5, 6] : List (Party seven)).filter (· ∉ [0]) = [1, 2, 5, 6] := by simp
  have x0 : ([{3, 4}] : List (Finset (Party seven))).filter (Disjoint · ([] : List (Party seven)).toFinset) = [{3, 4}] := by simp
  have y0 : ([0, 1, 2, 5, 6] : List (Party seven)).filter (fun i => ∀ e ∈ ([{3, 4}] : List (Finset (Party seven))), i ∉ e) =
      [0, 1, 2, 5, 6] := by simp
  have m1 : misfitValue 0 (pointsOf oneLie) ([1, 2, 5, 6] : List (Party seven)) = none := misfit_nowhere fun j => fits_of fun i hi =>
    one_honest i (List.mem_cons_of_mem _ (List.mem_toFinset.1 hi)) j fun h => by simp [h.1] at hi
  obtain ⟨c, d0, o0⟩ := one_decodes
  rw [blameByDecoding]
  simp only [s0, one_value, Option.elim, hp, x0, y0, d0, o0]
  rw [if_neg (by decide), List.nil_append, judge_stop p _ _ 4 _ (by rw [s1, m1])]
end Refine.Helped.Plan
