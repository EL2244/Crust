import CallerProg.BaseSpecB
/-! Contracts of the tests on keys, of the secret and of the lines. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem c_key.spec (k : Vec) (h : k.size = EK) (bk : Bnd k 256) : c_key.Does O [] [k] fun r _ => r = bit (KeyOk k.toList) := by
  simp only [EK] at h
  let B (b : Nat) : Prop := (∀ j < 32, coeff k.toList (32 * b + j) < 3329) ∧ ∃ j < 32, coeff k.toList (32 * b + j) ≠ 0
  vc_start
  vc
  vc_for ok = bit (∀ c < b, B c)
  · exact (bit_pos (by simp)).symm
  · vc
    vc_for ok = bit ((∀ c < b, B c) ∧ ∀ i < 2 * j, coeff k.toList (32 * b + i) < 3329) ∧ any < 2 ^ 24 ∧
      (any = 0 ↔ ∀ i < 2 * j, coeff k.toList (32 * b + i) = 0)
    · exact ⟨inv.trans (bit_congr (by simp)), by omega, by simp⟩
    · vc
      have lt : v < 2 ^ 24 := by have := h_c_num.2; rw [size_slice (by omega)] at this; omega
      have c0 : coeff k.toList (32 * b + 2 * j) = v % 4096 := by
        rw [coeff, show 3 * ((32 * b + 2 * j) / 2) = 48 * b + 3 * j by omega, show (32 * b + 2 * j) % 2 = 0 by omega, cut_toList, ← h_c_num.1]; simp
      have c1 : coeff k.toList (32 * b + (2 * j + 1)) = v / 4096 := by
        rw [coeff, show 3 * ((32 * b + (2 * j + 1)) / 2) = 48 * b + 3 * j by omega, show (32 * b + (2 * j + 1)) % 2 = 1 by omega, cut_toList, ← h_c_num.1]; omega
      refine ⟨?_, hany ▸ or_lt rfl inv.2.1 lt, ?_⟩
      · rw [hok, inv.1, bit_and, bit_and]; refine bit_congr ?_
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 from rfl, forall_lt_succ', forall_lt_succ', c0, c1]; simp only [and_assoc]
      · rw [hany, or_eq_zero, inv.2.2, show 2 * (j + 1) = 2 * j + 1 + 1 from rfl, forall_lt_succ', forall_lt_succ', c0, c1, and_assoc]
        exact and_congr_right fun _ => by omega
    · vc
      rw [hok, inv.1, bit_and]; refine bit_congr ?_
      rw [forall_lt_succ' (P := B), and_assoc, Ne, inv.2.2]
      exact and_congr_right fun _ => and_congr_right fun _ => by simp
  · vc
    exact inv.trans (bit_congr ⟨fun e => ⟨by simpa using h, e⟩, fun e => e.2⟩)
theorem keys_succ (b : Vec) (i : Nat) : keys b.toList (i + 1) = keys b.toList i ++ [(slice b (EK * i) EK).toList] := by
  simp [keys, List.range_succ, cut_toList]
theorem c_keys.spec (n : Nat) (b : Vec) (h : EK * n ≤ b.size) (hn : n ≤ 128) (bb : Bnd b 256) :
    c_keys.Does O [n] [b] fun r _ => r = bit (∀ k ∈ keys b.toList n, KeyOk k) := by
  have e := keys_succ b
  simp only [EK] at h e
  vc_start
  vc
  vc_for ok = bit (∀ k ∈ keys b.toList i, KeyOk k)
  · exact (bit_pos (by simp [keys])).symm
  · vc
    rw [hok, inv, h_c_key, bit_and]; exact bit_congr (by simp [e, or_imp, forall_and])
  · vc; exact inv
theorem c_new.spec (n : Nat) (b k : Vec) (h : EK * n ≤ b.size) (hn : n ≤ 128) (hk : k.size = EK) (bb : Bnd b 256) (bk : Bnd k 256) :
    c_new.Does O [n] [b, k] fun r _ => r = bit (k.toList ∉ keys b.toList n) := by
  have e := keys_succ b
  simp only [EK] at h e hk
  vc_start
  vc
  vc_for ok = bit (k.toList ∉ keys b.toList i)
  · exact (bit_pos (by simp [keys])).symm
  · vc
    rw [hok, inv, h_c_same, bit_not, bit_and]; exact bit_congr (by simp [e, Array.toList_inj, eq_comm])
  · vc; exact inv
theorem c_apart.spec (n : Nat) (b : Vec) (h : EK * n ≤ b.size) (hn : n ≤ 128) (bb : Bnd b 256) :
    c_apart.Does O [n] [b] fun r _ => r = bit (keys b.toList n).Nodup := by
  have e := keys_succ b
  simp only [EK] at h e
  vc_start
  vc
  vc_for ok = bit (keys b.toList i).Nodup
  · exact (bit_pos (by simp [keys])).symm
  · vc_call c_new.spec O i b _ (by simp only [EK]; omega) (by omega) (size_slice (by simp only [EK]; omega)) bb bb.slice
    vc
    rw [hok, inv, h_c_new, bit_and]; refine bit_congr ?_
    rw [e, List.nodup_append]; simp only [List.mem_singleton, forall_eq, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and]
    exact and_congr_right fun _ => ⟨fun x a ha e => x (e ▸ ha), fun x y => x _ y rfl⟩
  · vc; exact inv
theorem c_secret.spec (s f m : Vec) (hs : s.size = EK + 65 + ML) (hm : m.size = ML) (bs : Bnd s 256) (bf : Bnd f 256) (bm : Bnd m 256) :
    c_secret.Shows O [] [s, f, m] fun r out ms => ms = (showsSecret f.toList).map .reveal ∧ r ≤ 1 ∧ Bnd (out 0) 256 ∧
      (r = 1 → f.size = EK + SK + 129 + ML) ∧ secret m.toList f.toList = if r = 1 then
        some ⟨(slice (out 0) 0 EK).toList, (slice f EK SK).toList, rd (out 0) EK, (slice (out 0) (EK + 1) 64).toList⟩ else none := by
  unfold showsSecret shows
  rw [length_toList']
  vc_start
  vc
  · have w := bit_eq_one.1 (h_c_whole.symm.trans hc)
    rw [if_neg (by decide)] at w
    have sf : f.size = EK + SK + 129 + ML := hc_0
    refine ⟨?_, h_c_same ▸ bit_le, (bs.splice bf.slice).splice bf.slice, fun _ => hc_0, ?_⟩
    · rw [if_neg (by simp only [EK, SK, ML]; omega), show opened none (EK + SK + 65 + ML) f.toList = _ from w, hc]
      simp only [List.map_cons, List.map_nil]
      rw [cut_take (by decide), cut_take (by decide), cut_toList, cut_toList]; rfl
    · rw [secret, show opened none (EK + SK + 65 + ML) f.toList = _ from w, h_c_same]
      simp only [Option.bind_eq_bind, Option.bind_some, bit_eq_one]
      have e : (f.toList.take (EK + SK + 65 + ML)).drop (EK + SK + 65) = (slice f (EK + SK + 65) ML).toList := by
        rw [toList_slice, List.drop_take, Nat.add_sub_cancel_left]
      have s1 : (slice f 0 EK).size = EK := size_slice (by omega)
      have s2 : (slice f (EK + SK) (65 + ML)).size = 65 + ML := size_slice (by omega)
      change _ = if slice f (EK + SK + 65) ML = m then some (⟨(slice (splice (splice s 0 (slice f 0 EK)) EK (slice f (EK + SK) (65 + ML))) 0 EK).toList, _,
        rd (splice (splice s 0 (slice f 0 EK)) EK (slice f (EK + SK) (65 + ML))) EK,
        (slice (splice (splice s 0 (slice f 0 EK)) EK (slice f (EK + SK) (65 + ML))) (EK + 1) 64).toList⟩ : Secret) else none
      change (guard ((f.toList.take (EK + SK + 65 + ML)).drop (EK + SK + 65) = _) : Option Unit).bind (fun _ => pure (⟨(f.toList.take (EK + SK + 65 + ML)).take EK,
        cut (f.toList.take (EK + SK + 65 + ML)) EK SK, (f.toList.take (EK + SK + 65 + ML)).getD (EK + SK) 0,
        cut (f.toList.take (EK + SK + 65 + ML)) (EK + SK + 1) 64⟩ : Secret)) = _
      split
      · rename_i k
        rw [guard_pos (e.trans (by rw [k])), slice_splice_out (by omega), slice_splice_same s1 (by omega), slice_splice_in (by omega) (by omega) (by simp; omega),
          slice_slice (by omega), rd_splice_in (by omega) (by omega) (by simp; omega), rd_slice_lt (by omega), cut_take (by omega), cut_take (by omega),
          List.take_take, Nat.min_eq_left (by omega), take_toList, cut_toList, cut_toList, take_toList, getD_toList, rd_slice_lt (by omega)]
        simp [Nat.add_assoc]
      · rename_i k
        rw [guard_neg fun y => k (vec_eq.2 (e.symm.trans y))]; rfl
  · have w : opened none (EK + SK + 65 + ML) f.toList = none := Option.eq_none_iff_forall_ne_some.2 fun b hb => hc (by
      rw [h_c_whole, if_neg (by decide)]; exact bit_pos (hb.trans (congrArg some (opened_some hb))))
    have z : c_whole_r = 0 := by have : c_whole_r ≤ 1 := h_c_whole ▸ bit_le; omega
    refine ⟨?_, by omega, bs, fun _ => hc_0, by rw [if_neg hc, secret, w]; rfl⟩
    rw [if_neg (by simp only [EK, SK, ML]; omega), w, z]; rfl
  · have w : f.size ≠ EK + SK + 65 + ML + 64 := hc
    exact ⟨by rw [if_pos w]; rfl, by omega, bs, nofun, by rw [secret, opened_short (by simpa using w)]; rfl⟩
theorem c_tested.spec (d : Nat) (M name text : Vec) (hd : d < 2 ^ 64) (hn : name.size = 64) (ht : text.size = 64) (bM : Bnd M 256) (bn : Bnd name 256)
    (bt : Bnd text 256) : c_tested.Does O [d] [M, name, text] fun r _ => r = bit (M.toList = testLine d name.toList text.toList) := by
  vc_start
  vc
  obtain ⟨e1, -, e2, -, e3, -⟩ := h_c_dec
  refine h_c_equal.trans (bit_congr ?_)
  rw [vec_eq, ← take_toList, show n + 259 = n + 258 + 1 from rfl, take_wr_succ (by simp; omega), show n + 258 = n + 130 + 128 from rfl,
    take_splice_all (by simp; omega) sz_a', show n + 130 = n + 129 + 1 from rfl, take_wr_succ (by simp; omega), show n + 129 = n + 1 + 128 from rfl,
    take_splice_all (by simp; omega) sz_a'_2, take_wr_succ (by simp; omega), hn, Nat.add_comm n_0, take_splice (by simp; omega) (by omega), e3,
    List.take_left' e1.symm, take_wr_succ (i := 15) (by simp), h_c_hex.1, h_c_hex_0.1,
    show (splice (zeros 300) 0 (slice c_words.data 49 (zeros 15).size)).toList.take 15 = str "test of sharing" from
      (take_splice_all (n := 0) (by simp) sz_a'_0).trans (by rw [size_zeros]; decide)]
  simp [testLine, join, List.intercalate, show str " " = [32] from rfl]
end Threshold.CCode
