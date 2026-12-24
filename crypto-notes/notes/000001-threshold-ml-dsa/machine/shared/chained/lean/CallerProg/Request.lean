import CallerProg.Parts
import CallerProg.Fill
/-! The entries on frames and on requests. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical

/-- The head of the frame and the fields on the sheet. -/
theorem head_eq {x : Args} {pub : Vec} (hx : x.pub = pub.toList) :
    x.entry = rd pub 336 ∧ x.own = num (slice pub 338 8).toList ∧ x.other = num (slice pub 346 8).toList := by
  simp only [Args.entry, Args.own, Args.other, Args.at, fHead, hx]
  rw [getD_cut (by decide), cut_cut (by decide), cut_cut (by decide), getD_toList, cut_toList, cut_toList]
  exact ⟨rfl, rfl, rfl⟩
theorem at_eq {x : Args} {pub : Vec} (hx : x.pub = pub.toList) (f : Nat × Nat) : x.at f = (slice pub f.1 f.2).toList := by rw [Args.at, hx, cut_toList]
theorem byte_eq {x : Args} {pub : Vec} (hx : x.pub = pub.toList) (o : Nat) : x.byte o = rd pub o := by rw [Args.byte, hx, getD_toList]
theorem c_frame.answers : Answers c_frame (Test.shows .frame) (Test.reply .frame) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_frame.Gives _ _ (Said pub [] (frame (args pub inp msg priv coins)))
  generalize hx : args pub inp msg priv coins = x
  have hp : x.pub = pub.toList := hx ▸ rfl
  have e4 : SHEET = SHEET := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  unfold frame
  generalize hv : order x = v
  simp only [order, (head_eq hp).1, byte_eq hp, fLive, List.mem_cons, List.not_mem_nil, or_false] at hv
  rw [hp, length_toList']
  vc_start
  vc_step 1
  · vc
    exact Said.no (shown := []) List.nil_prefix (by rw [guard_neg (by omega)]; rfl) (Nat.le_refl 16) rfl rfl
  rw [guard_pos (by omega)]
  vc
  vc_cut a.toList = [v]
  · vc
    all_goals
      rw [toList_first (n := 0) (by simp), slice_zero]
      refine congrArg (fun y => [y]) ?_
      rw [← hv]
      repeat' split
      all_goals omega
  vc
  exact Said.yes (shown := []) List.nil_prefix rfl (by rw [hcut]; rfl)
theorem c_request.answers : Answers c_request (Test.shows .request) (Test.reply .request) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_request.Gives _ _ (Said pub [] (request (args pub inp msg priv coins)))
  generalize hx : args pub inp msg priv coins = x
  have hp : x.pub = pub.toList := hx ▸ rfl
  have hm : x.msg = msg.toList := hx ▸ rfl
  have e4 : SHEET = SHEET := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  have nil : msg.toList ≠ [] ↔ msg.size ≠ 0 := by rw [Ne, ← List.length_eq_zero_iff, length_toList']
  have W : (slice c_words.data 49 15).toList = str "test of sharing" := by decide
  unfold request Args.number
  simp only [(head_eq hp).1, byte_eq hp, at_eq hp, hm, nil]
  rw [hp, length_toList']
  sheet at ⊢
  have fin : ∀ {a1 a2 : Vec}, a1.size = 64 → a2.size = 64 → (splice (splice (wr (zeros 129) 0 2) 1 a1) 65 a2).toList = 2 :: a1.toList ++ a2.toList := by
    intro a1 a2 s1 s2
    rw [all_take (n := 129) (by simp), take_put (by omega) (by simp), take_put (by omega) (by simp), take_wr_succ (i := 0) (by simp)]; rfl
  vc_start
  vc
  iterate 2 exact Said.no (shown := []) List.nil_prefix (by rw [guard_neg (by omega)]; rfl) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  rw [W] at h_c_starts
  vc_split
  · have T := bit_eq_one.1 (h_c_starts.symm.trans hc)
    vc
    rotate_right
    · exact eight h_c_num.2
    all_goals
      have k : ok = 1 ↔ (c_tested_r = 1 ∧ c_opens_r = 1) ∧ c_same_r = 1 := by
        have := h_c_opens.1
        have : c_tested_r ≤ 1 := h_c_tested ▸ bit_le
        have : c_same_r ≤ 1 := h_c_same ▸ bit_le
        rw [hok]
        rcases (by omega : c_tested_r = 0 ∨ c_tested_r = 1) with rfl | rfl <;> rcases (by omega : c_opens_r = 0 ∨ c_opens_r = 1) with rfl | rfl <;>
          rcases (by omega : c_same_r = 0 ∨ c_same_r = 1) with rfl | rfl <;> decide
      rw [h_c_tested, h_c_same, bit_eq_one, bit_eq_one, vec_eq, h_c_num.1] at k
      have o := h_c_opens.2
    · refine Said.no (shown := []) List.nil_prefix ?_ (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
      rw [guard_neg]; rfl
      rintro ⟨-, -, -, -, -, -, y⟩
      obtain ⟨y1, r, y2, y3⟩ := y T
      have c := o.symm.trans y2
      split at c
      · rename_i w
        obtain rfl := Option.some.inj c
        rw [take_toList, slice_slice (by omega)] at y3
        have := k.2 ⟨⟨y1, w⟩, y3⟩
        omega
      · cases c
    · obtain ⟨⟨y1, y2⟩, y3⟩ := k.1 (by omega)
      refine Said.yes (shown := []) List.nil_prefix (by rw [guard_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨y1, _, o.trans (if_pos y2), by rw [take_toList, slice_slice (by omega)]; exact y3⟩⟩]; rfl) ?_
      rw [fin sz_a'_0 sz_a', h_c_sha3.1, h_c_sha3_0.1]; simp
  · vc
    refine Said.yes (shown := []) List.nil_prefix (by rw [guard_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      fun y => absurd (h_c_starts.trans (bit_pos y)) hc⟩]; rfl) ?_
    rw [fin sz_a'_0 sz_a', h_c_sha3.1, h_c_sha3_0.1]; simp
end Threshold.CCode
