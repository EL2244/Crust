import CallerProg.BaseSpecC
/-! The contract of the line of an approval. This module brings in the contracts of all shared procedures. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem word_take {a : Vec} {o n : Nat} (ha : a.size = 700) (h : o + n ≤ 64) :
    (splice a 0 (slice c_words.data o (slice a 0 n).size)).toList.take n = (slice c_words.data o n).toList := by
  rw [size_slice (a := a) (by omega)]
  simpa using take_splice_all (a := a) (n := 0) (l := n) (by omega) (size_slice (by rw [c_words.size]; omega))
theorem c_line.spec (e d other : Nat) (a name h m : Vec) (ha : a.size = 700) (hn : e ≠ 1 → 64 ≤ name.size) (hh : h.size = 192) (hm : m.size = ML)
    (hd : d < 2 ^ 64) (ho : other < 2 ^ 64) (ba : Bnd a 256) (bn : Bnd name 256) (bh : Bnd h 256) (bm : Bnd m 256) :
    c_line.Does O [e, d, other] [a, name, h, m] fun r out => r ≤ 600 ∧ Bnd (out 0) 256 ∧ (slice (out 0) 0 r).toList =
      approval e d other name.toList (slice h 0 64).toList (slice h 64 64).toList (slice h 128 64).toList m.toList := by
  unfold approval
  generalize hw : str (if e = 1 then "keygen" else if e = 3 then "leave" else "join") = w
  generalize hx : (if e = 1 then str "-" else hex (name.toList.take 64)) = x
  simp only [ML] at hm
  vc_start
  vc_step 1
  vc_cut n ≤ 6 ∧ Bnd a 256 ∧ a.toList.take n = w
  · vc
    all_goals refine ⟨by omega, ba.splice c_words.bnd.slice, (word_take ha (by decide)).trans ?_⟩
    · rw [← hw, if_pos hc]; decide
    · rw [← hw, if_neg hc_0, if_pos hc]; decide
    · rw [← hw, if_neg hc_0, if_neg hc]; decide
  obtain ⟨n1, b1, e1⟩ := hcut
  vc_step 3
  obtain ⟨d1, -, d2, -, d3, d4⟩ := h_c_dec
  have b2 := (b1.wr (i := n_0) (v := 32) (by decide)).splice (o := n_0 + 1) d4
  have e2 : (splice (wr a n_0 32) (n_0 + 1) a').toList.take n = w ++ 32 :: dec d := by
    rw [hn, take_splice (by simp; omega) (by omega), take_wr_succ (by omega), e1, d3, List.take_left' d1.symm]; simp
  have s2 : (splice (wr a n_0 32) (n_0 + 1) a').size = 700 := by simp; omega
  have n2 : n ≤ 27 := by omega
  generalize splice (wr a n_0 32) (n_0 + 1) a' = z at *
  clear d1 d2 d3 d4 e1 b1 hn
  vc_step 3
  obtain ⟨d1, -, d2, -, d3, d4⟩ := h_c_dec
  have b3 := (b2.wr (i := n_1) (v := 32) (by decide)).splice (o := n_1 + 1) d4
  have e3 : (splice (wr z n_1 32) (n_1 + 1) a').toList.take n = w ++ 32 :: dec d ++ 32 :: dec other := by
    rw [hn, take_splice (by simp; omega) (by omega), take_wr_succ (by omega), e2, d3, List.take_left' d1.symm]; simp
  have s3 : (splice (wr z n_1 32) (n_1 + 1) a').size = 700 := by simp; omega
  have n3 : n ≤ 48 := by omega
  generalize splice (wr z n_1 32) (n_1 + 1) a' = y at *
  clear d1 d2 d3 d4 e2 b2 hn
  vc_step 1
  vc_cut n ≤ 177 ∧ Bnd a 256 ∧ a.toList.take n = w ++ 32 :: dec d ++ 32 :: dec other ++ 32 :: x
  · vc
    · refine ⟨by omega, (b3.wr (by decide)).wr (by decide), ?_⟩
      rw [hn, take_wr_succ (by simp; omega), take_wr_succ (by omega), e3, ← hx, if_pos hc]; simp; rfl
    · refine ⟨by omega, (b3.wr (by decide)).splice h_c_hex.2, ?_⟩
      rw [hn, show ∀ k, k + 129 = k + 1 + 128 from fun _ => rfl, take_splice_all (by simp; omega) sz_a', take_wr_succ (by omega), e3, ← hx, if_neg hc, h_c_hex.1,
        take_toList]; simp
  obtain ⟨n4, b4, e4⟩ := hcut
  generalize hu : w ++ 32 :: dec d ++ 32 :: dec other ++ 32 :: x = u at e4
  vc_for Bnd a 256 ∧ a.toList.take (n + 129 * i) = u ++ (List.range i).flatMap fun j => 32 :: hex (slice h (64 * j) 64).toList
  · exact ⟨b4, by simpa using e4⟩
  · have := inv.1
    vc
    refine ⟨(inv.1.wr (by decide)).splice h_c_hex.2, ?_⟩
    rw [show n + 129 * (i + 1) = n + 129 * i + 1 + 128 by omega, take_splice_all (by simp; omega) sz_a', take_wr_succ (by omega), inv.2, h_c_hex.1,
      flatMap_range_succ]; simp
  have := inv.1
  vc
  refine ⟨by omega, ((inv.1.wr (by decide)).splice bm).wr (by decide), ?_⟩
  rw [← take_toList, show n + 389 + ML = n + 388 + ML + 1 by omega, take_wr_succ (by simp only [size_splice, size_wr, ML]; omega),
    take_splice_all (by simp only [size_wr, ML]; omega) hm, take_wr_succ (by omega), inv.2, ← hu]
  simp [join, List.intercalate, show str " " = [32] from rfl, List.range_succ]
end Threshold.CCode
