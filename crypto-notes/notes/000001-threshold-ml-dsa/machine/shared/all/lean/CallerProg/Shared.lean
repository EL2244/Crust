import CallerProg.BaseSpec
/-! The five entries that all programs share. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical

theorem c_hash.answers : Answers c_hash (fun _ => []) hashes := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  vc_start
  vc
  exact Said.yes (shown := []) List.prefix_rfl rfl (by rw [h_c_sha3.1, h_c_sha3_0.1]; rfl)
theorem c_ending.answers : Answers c_ending endingShows ending := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  have one : inp.size = 1 → inp.toList = [rd inp 0] := fun h => by rw [toList_eq_map h]; rfl
  vc_start
  vc
  · refine Said.no (shown := []) List.nil_prefix ?_ (Nat.le_refl 16) rfl rfl
    rw [ending, guard_neg]; rfl
    rintro ⟨h1, h2⟩
    have : inp.toList.length = 1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with e | e <;> rw [show inp.toList = _ from e] <;> rfl
    simp only [length_toList', ML] at h1 this; omega
  · refine Said.no (shown := []) List.nil_prefix ?_ (Nat.le_refl 16) rfl rfl
    rw [ending, guard_neg]; rfl
    rintro ⟨-, h2⟩
    simp only [one (by omega), List.mem_cons, List.cons.injEq, List.not_mem_nil, and_true, or_false] at h2; omega
  vc_cut s = bit (coins.toList = h.toList)
  · vc
    · exact h_c_same.trans (bit_congr (vec_eq.trans eq_comm))
    · exact (bit_neg fun e => hc (by have := congrArg List.length e; simpa [sz_h] using this)).symm
  have : s ≤ 1 := hcut ▸ bit_le
  vc
  have e : ending (args pub inp msg priv coins) = some ([s], h.toList) := by
    rw [ending, guard_pos ⟨by simp only [length_toList', ML]; omega, by simp only [one (by omega)]; simp; omega⟩, hcut, h_c_closing.1]
    simp only [one (by omega), List.cons.injEq, and_true, mark, take_toList]; rfl
  exact Said.yes (shown := [[s]]) (by rw [endingShows, e]; exact List.prefix_rfl) e rfl
theorem c_place.answers : Answers c_place (fun x => showsSecret x.priv) place := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  vc_start
  vc
  · refine Said.no (shown := []) List.nil_prefix ?_ (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
    rw [place, guard_neg (by simp only [length_toList', ML]; omega)]; rfl
  all_goals
    obtain ⟨k1, k2, k3, -, k4⟩ := h_c_secret
    have g : ML ≤ (args pub inp msg priv coins).pub.length := by simp only [length_toList', ML]; omega
    have k5 : secret (mark (args pub inp msg priv coins)) priv.toList = _ := (congrArg (secret · _) take_toList).trans k4
  · refine Said.no List.prefix_rfl ?_ (Nat.le_refl 16) rfl (by rw [k1, slice_wr_one (by simp)]; simp)
    rw [place, guard_pos g, k5, if_neg (by omega)]; rfl
  · refine Said.yes List.prefix_rfl (by rw [place, guard_pos g, k5, if_pos (by omega)]; rfl) ?_
    have s : a'.size = EK + 65 + ML := sz_a'
    have e : (slice (wr (splice (wr (zeros (EK + 66 + ML)) 0 16) 1 a') 0 1) 0 (EK + 65 + 1)).toList =
        1 :: (slice a' 0 EK).toList ++ rd a' EK :: (slice a' (EK + 1) 64).toList := by
      rw [slice_cons (by simp; omega), rd_wr_same (by simp; omega), slice_wr_out (by omega), slice_splice_in (by omega) (by omega) (by simp; omega), toList_slice_add,
        slice_cons (n := 64) (by omega)]; simp
    rw [k1, ← e]; simp; rfl
/-- An entry that answers 1 or refuses. -/
theorem Said.guard {pub a : Vec} {p : Prop} {_ : Decidable p} (h : a.toList = [if p then 1 else 16]) :
    Said pub [] (do guard p; pure ([1], [])) [.commit (pub.toList, []), .reply a.toList []] := by
  by_cases k : p
  · exact Said.yes (shown := []) List.prefix_rfl (by rw [guard_pos k]; rfl) (by rw [h, if_pos k]; rfl)
  · exact Said.no (shown := []) List.prefix_rfl (by rw [guard_neg k]; rfl) (Nat.le_refl 16) (by rw [h, if_neg k]) rfl
theorem c_valid.answers : Answers c_valid (fun _ => []) valid := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  have d : msg.size % EK = 0 → msg.size = EK * (msg.size / EK) := by simp only [EK]; omega
  have u : ∀ n, msg.size = EK * n → n = msg.size / EK := by simp only [EK]; omega
  vc_start
  vc_step 1
  vc_cut a.toList = [if ∃ n ≤ 128, msg.toList.length = EK * n ∧ ∀ k ∈ keys msg.toList n, KeyOk k then 1 else 16]
  · vc_split
    · vc_call c_keys.spec O (msg.size / EK) msg (Nat.le_of_eq (d hc.1).symm) (by simp only [EK]; omega) bm
      vc
      · rw [if_pos ⟨_, by simp only [EK]; omega, d hc_0.1, bit_eq_one.1 (h_c_keys.symm.trans hc)⟩]; rfl
      · rw [if_neg fun ⟨n, _, e, k⟩ => hc (h_c_keys.trans (bit_pos (u n e ▸ k)))]; rfl
    · vc
      rw [if_neg fun ⟨n, _, e, k⟩ => hc (by simp only [EK, length_toList'] at e; omega)]; rfl
  vc
  exact Said.guard hcut
theorem c_young.answers : Answers c_young (fun _ => []) young := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  vc_start
  vc_step 1
  vc_cut a.toList = [if inp.toList.length = 40 ∧ Young (num (slice inp 0 8).toList) (num (slice inp 8 8).toList) (num (slice inp 16 8).toList)
    (num (slice inp 24 8).toList) (num (slice inp 32 8).toList) then 1 else 16]
  · vc
    rotate_right
    · rw [if_neg fun e => hc e.1]; rfl
    all_goals rw [← h_c_num_0.1, ← h_c_num_1.1, ← h_c_num_2.1, ← h_c_num_3.1, ← h_c_num.1]
    · rw [if_pos ⟨hc_0, by unfold Young; omega⟩]; rfl
    all_goals rw [if_neg (by unfold Young; omega)]; rfl
  vc
  simp only [← cut_toList] at hcut
  exact Said.guard hcut
end Threshold.CCode
