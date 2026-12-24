import MoulinHelped.Witness.Controls.JudgeJoin
import MoulinHelped.Witness.Controls.JudgeSearch
import MoulinHelped.Witness.Controls.JudgeSingle
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset MoulinHelped MoulinHelped.Ablation.Judge

def four : Setup := ⟨4, 64, 1, 1, 1, 32, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 4, fun _ => .c32, fun _ => 1⟩
def seats4 : List (Party four) := List.finRange 4
def seat0 : Party four := ⟨0, by decide⟩

theorem four_on0 : four.members 0 = univ := by ext j; simp [Setup.members, four]
theorem four_f (ρ : ℕ) : four.f ρ = 1 := by simp [Setup.f, four]
theorem four_C (j : Party four) : j ∈ four.corrupt ↔ j.val = 0 := by
  exact (Finset.mem_singleton (α := Fin 4) (a := ⟨0, by norm_num⟩) (b := j)).trans Fin.ext_iff

theorem four_ok : four.Ok := by
  refine ⟨fun j => ⟨by simp [four], by simp only [four]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    show a.val + 1 < b.val + 1
    have : a.val < b.val := hab
    omega
  · refine (card_le_card inter_subset_right).trans ?_
    simp [four, Setup.f]
  · by_cases h : ρ = 0
    · subst h; right; rw [four_on0]; refine ⟨by decide, ?_, by simp [four]⟩
      show 4 ≤ #(univ : Finset (Fin 4)); simp
    · left
      apply Finset.eq_empty_of_forall_notMem; intro j hj
      rw [Setup.members, Finset.mem_filter] at hj
      exact h hj.2.symm

theorem pick_four (z : Search four) : ({} : Selector four).pick 0 z = ({ allowed := seats4 }, some seats4) := by
  rw [pick_start pickPlain z 0 (by rw [four_on0]; show 4 ≤ #(univ : Finset (Fin 4)); simp), four_on0, Fin.sort_univ]
  rfl

structure OffLine (x : Party four → Vals) (c : ℕ → Vals) : Prop where
  on : ∀ j : Party four, j.val ≠ 0 → x j = curve 1 c (four.point j)
  off : x seat0 0 ≠ curve 1 c (four.point seat0) 0

variable {x : Party four → Vals} {c : ℕ → Vals}

theorem OffLine.place (h : OffLine x c) : fit four.point seats4.toFinset 1 (fun j => x j 0) = none := by
  cases hc : fit four.point seats4.toFinset 1 (fun j => x j 0) with
  | none => rfl
  | some e =>
    exfalso
    have hs := fit_spec hc
    have hall : ∀ j : Party four, j ∈ seats4.toFinset := fun j => List.mem_toFinset.2 (List.mem_finRange j)
    have hu : ∀ k ≤ 1, e k = c k 0 := curve_unique (s := univ.filter fun j : Party four => j.val ≠ 0)
      ((point_injOn four_ok 0).mono fun j _ => by rw [four_on0]; simp) (fun j _ => (point_le four_ok j).2) (by decide)
      fun j hj => by rw [← hs j (hall j), h.on j (mem_filter.1 hj).2, curve_apply]
    exact h.off (by rw [hs seat0 (hall _), curve_congr hu, curve_apply])

theorem OffLine.whole (h : OffLine x c) : fit four.point seats4.toFinset 1 x = none := by
  cases hc : fit four.point seats4.toFinset 1 x with
  | none => rfl
  | some e => have := fit_place hc 0; rw [h.place] at this; simp at this

theorem OffLine.judge (h : OffLine x c) (q : Selector four) (hq : q.matched = []) :
    blameByDecoding 0 q seats4 x (seats4.length + 1) [] = ([seat0], none) := by
  have hon : ∀ j : Party four, j ∈ four.members 0 := fun j => by rw [four_on0]; exact mem_univ _
  obtain ⟨e, hdec, he⟩ := decode_honest (ρ := 0) four_ok (L := {seat0}) (S := seats4) (List.nodup_finRange 4)
    (fun j _ => hon j) (v := fun j => x j 0) (A := fun k => c k 0)
    (fun j _ hj => by rw [h.on j fun e => hj (mem_singleton.2 (Fin.ext e)), curve_apply]; rfl) (by decide)
  have hoff : MoulinHelped.off 0 (fun j => x j 0) e seats4 = [seat0] := by
    rw [show [seat0] = seats4.filter fun j => decide (j.val = 0) by decide]
    refine List.filter_congr fun j _ => ?_
    rw [curve_congr he]
    by_cases hj : j.val = 0
    · obtain rfl : j = seat0 := Fin.ext hj
      have := h.off
      rw [curve_apply] at this
      simpa [hj, four_f] using this.symm
    · simp [hj, h.on j hj, curve_apply, four_f]
  have hs : seats4.filter (· ∉ []) = seats4 := by simp
  have hnone : misfitValue 0 x (seats4.filter (· ∉ [] ++ [seat0])) = none := by
    unfold misfitValue
    rw [dif_neg]
    rintro ⟨k, hk⟩
    have : (fit four.point (seats4.filter (· ∉ [] ++ [seat0])).toFinset (four.f 0) (fun j => x j k)).isSome :=
      fit_isSome.2 ⟨fun m => c m k, fun j hj => by
        have hj' := (List.mem_filter.1 (List.mem_toFinset.1 hj)).2
        rw [h.on j fun e => by simp [show j = seat0 from Fin.ext e] at hj', curve_apply]; rfl⟩
    rw [hk] at this; simp at this
  rw [show seats4.length + 1 = 4 + 1 from rfl, judge_go q _ _ 4 [] hq (by rw [hs]; exact misfit_zero h.place), hs, hdec]
  dsimp only
  rw [hoff, if_neg (by rw [four_f, show seats4.length = 4 from rfl]; simp), judge_stop q _ _ 3 _ hnone]
  rfl

theorem OffLine.note (h : OffLine x c) : (Selector.note 0 { allowed := seats4 } seats4 { misfit := some x }).blamed = [seat0] :=
  note_named ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (h.judge { allowed := seats4 } rfl)
end MoulinHelped.Witness.More
