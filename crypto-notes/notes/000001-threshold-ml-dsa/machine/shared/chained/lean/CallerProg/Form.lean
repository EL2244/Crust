import CallerProg.Request
/-! Contracts of the shape of a store and of the reply that orders a start. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

/-- The side o was read at place p of the sheet. -/
def Has (o : Side) (pub : Vec) (p : Nat) : Prop := o.isSome ∧ rd pub (p + 18) ≤ 128 ∧ descOf o = (slice pub (p + 8) (11 + EK * rd pub (p + 18))).toList ∧
  sizesOf o = ⟨rd pub (p + 16), rd pub (p + 17), rd pub (p + 18)⟩
theorem shape_eq (x : Args) (k : Task) (c : Sizes) : ∃ o : Option Bytes,
    shape x k c = o.bind (fun h => (guard (h.getD 3 0 ≠ 0 ∧ 2 * h.getD 3 0 + 1 ≤ h.getD 7 0) : Option Unit).bind fun _ => pure h) ∧
    (x.entry = 1 → o = some [0, 1, 0, (sizesOf k.own).f, 0, 0, 0, (sizesOf k.own).N, 0]) ∧
    (x.entry = 2 → o = if x.inp.getD 67 0 ≤ c.N ∧ x.inp.getD 64 0 = 32 ∧ 2 ≤ x.inp.getD 65 0 ∧ x.inp.getD 66 0 ≤ x.inp.getD 67 0 ∧
      2 * (c.f + x.inp.getD 65 0) - 1 ≤ x.inp.getD 67 0 then
      some [0, 4, 0, c.f, 0, 32, x.inp.getD 65 0, x.inp.getD 66 0, x.inp.getD 67 0 - x.inp.getD 66 0] else none) ∧
    (x.entry = 3 → o = if x.inp.getD 67 0 ≤ c.N then some [0, 3, 0, c.f, (sizesOf k.other).f, 0, 0, x.inp.getD 67 0, (sizesOf k.other).N] else none) ∧
    (x.entry = 4 → o = some [0, 3, 0, (sizesOf k.other).f, (sizesOf k.own).f, 0, 0, x.inp.getD 67 0, (sizesOf k.own).N]) :=
  ⟨_, rfl, fun h => by rw [h]; rfl, fun h => by rw [h]; rfl, fun h => by rw [h]; rfl, fun h => by rw [h]; rfl⟩
theorem c_shape.spec (e f n : Nat) (s inp pub : Vec) (x : Args) (k : Task) (c : Sizes) (he : x.entry = e) (hi : x.inp = inp.toList) (h0 : s = zeros 9)
    (hs : pub.size = SHEET) (bi : Bnd inp 256) (bp : Bnd pub 256) (hf : f < 256) (hn : n < 256) (hl : e ≠ 1 → 68 ≤ inp.size) (h4 : 1 ≤ e ∧ e ≤ 4)
    (hc : e = 2 ∨ e = 3 → c.f = f ∧ c.N = n) (h1 : e = 1 ∨ e = 4 → Has k.own pub oDesc) (h2 : e = 3 ∨ e = 4 → Has k.other pub oDesc2) :
    c_shape.Does O [e, f, n] [s, inp, pub] fun r out => r ≤ 1 ∧ Bnd (out 0) 256 ∧ (r = 1 → e = 2 → rd (out 0) 7 ≤ rd inp 67) ∧
      shape x k c = if r = 1 then some (out 0).toList else none := by
  subst h0
  obtain ⟨o, e0, e1, e2, e3, e4⟩ := shape_eq x k c
  simp only [he, hi, getD_toList] at e1 e2 e3 e4
  rw [e0]
  unfold Has at h1 h2
  sheet at hs h1 h2
  have b (i : Nat) := And.intro (bi i) (bp i)
  vc_start
  vc_step 1
  vc_cut ok ≤ 1 ∧ Bnd s 256 ∧ (ok = 1 → e = 2 → rd s 7 ≤ rd inp 67) ∧ o = if ok = 1 then some s.toList else none
  · have z := Bnd.zeros (n := 9) (L := 256) (by decide)
    vc_split
    · vc
      subst hc
      refine ⟨by omega, ((z.wr (by decide)).wr (bp _)).wr (bp _), nofun, ?_⟩
      rw [e1 rfl, (h1 (.inl rfl)).2.2.2]; rfl
    vc_split
    · subst hc
      obtain ⟨rfl, rfl⟩ := hc_0 (.inl rfl)
      vc_step 1
      vc_split
      · have k := bit_eq_one.1 hc
        vc
        refine ⟨bit_le, (((((z.wr (by decide)).wr hf).wr (by decide)).wr (bi _)).wr (bi _)).wr (by have := bi 67; omega), fun _ _ => ?_, ?_⟩
        · rw [rd_wr_ne (by decide), rd_wr_same (by simp)]; omega
        · rw [e2 rfl, if_pos hc]; exact if_pos (by omega)
      · vc
        refine ⟨bit_le, z, fun y => absurd y hc, ?_⟩
        rw [e2 rfl, if_neg hc]; exact if_neg fun y => hc (bit_pos (by omega))
    vc_split
    · vc
      subst hc
      obtain ⟨rfl, rfl⟩ := hc_0 (.inr rfl)
      refine ⟨bit_le, ((((z.wr (by decide)).wr hf).wr (bp _)).wr (bi _)).wr (bp _), nofun, ?_⟩
      rw [e3 rfl, (h2 (.inl rfl)).2.2.2]; simp only [bit_eq_one]; rfl
    · vc
      obtain rfl : e = 4 := by omega
      refine ⟨by omega, ((((z.wr (by decide)).wr (bp _)).wr (bp _)).wr (bi _)).wr (bp _), nofun, ?_⟩
      rw [e4 rfl, (h1 (.inr rfl)).2.2.2, (h2 (.inr rfl)).2.2.2]; rfl
  obtain ⟨c1, c2, c3, c4⟩ := hcut
  vc
  subst hg
  rw [Nat.and_assoc, bit_and, @and_bit _ _ _ _ inferInstance c1 Iff.rfl, c4]
  refine ⟨bit_le, c2, fun y => c3 (bit_eq_one.1 y).1, ?_⟩
  simp only [bit_eq_one]
  split
  · rename_i k
    simp only [Option.bind_some, getD_toList, k, true_and]
    exact guard_bind Iff.rfl
  · rename_i k
    rw [if_neg fun y => k y.1]; rfl
theorem c_form.spec (e : Nat) (a pub inp s h fp g : Vec) (sa : a.size = 745 + EK + FP + 2 * DESC) (hs : pub.size = SHEET) (ss : s.size = EK + 65 + ML)
    (sh : h.size = 192) (sf : fp.size = FP) (sg : g.size = 9) (ba : Bnd a 256) (bp : Bnd pub 256) (bi : Bnd inp 256) (bs : Bnd s 256) (bh : Bnd h 256) (bg : Bnd g 256)
    (li : inp.size < 2 ^ 32) (h0 : e = 2 → 68 + rd g 7 ≤ inp.size ∧ rd g 7 ≤ 128) (h1 : e = 1 ∨ e = 4 → rd pub (oDesc + 18) ≤ 128)
    (h2 : e = 3 ∨ e = 4 → rd pub (oDesc2 + 18) ≤ 128) (who : Bytes) (hw : who = if e = 2 then indices (slice inp 68 (rd g 7)).toList else []) :
    c_form.Does O [e] [a, pub, inp, s, h, fp, g] fun r out => r ≤ a.size ∧ (slice (out 0) 0 r).toList =
      1 :: (slice s EK 65).toList ++ g.toList ++ (slice h 0 128).toList ++ le 2 who.length ++ who ++ (slice s 0 EK).toList ++
      (if e = 2 ∨ e = 3 then fp.toList else [rd s EK]) ++ (if e = 1 ∨ e = 4 then (slice pub (oDesc + 8) (11 + EK * rd pub (oDesc + 18))).toList else []) ++
      (if e = 3 ∨ e = 4 then (slice pub (oDesc2 + 8) (11 + EK * rd pub (oDesc2 + 18))).toList else []) := by
  sheet at sa hs ss sf h1 h2 ⊢
  vc_start
  vc_step 5
  have e1 : (splice (splice (splice (wr a 0 1) 1 (slice s EK 65)) 66 g) 75 (slice h 0 128)).toList.take 203 =
      1 :: (slice s EK 65).toList ++ g.toList ++ (slice h 0 128).toList := by
    rw [take_put (by omega) (by simp; omega), take_put (by omega) (by simp; omega), take_put (by simp only [EK]; omega) (by simp; omega),
      take_wr_succ (i := 0) (by omega)]; rfl
  have b1 := (((ba.wr (i := 0) (v := 1) (by decide)).splice (o := 1) (bs.slice (o := EK) (n := 65))).splice (o := 66) bg).splice (o := 75) (bh.slice (o := 0) (n := 128))
  simp only [EK] at e1 b1
  have s1 : (splice (splice (splice (wr a 0 1) 1 (slice s EK 65)) 66 g) 75 (slice h 0 128)).size = a.size := by simp
  simp only [EK] at s1
  rw [sa] at s1 ⊢
  generalize splice (splice (splice (wr a 0 1) 1 _) 66 g) 75 _ = z at e1 b1 s1
  generalize 1 :: _ ++ g.toList ++ _ = u at e1
  vc_cut n = who.length ∧ n ≤ 512 ∧ a.toList.take 203 = u ∧ (slice a 205 n).toList = who
  · have := h0
    vc_split
    · have := size_slice (a := inp) (o := 68) (n := rd g 7) (by omega)
      vc
      obtain ⟨l1, l2, l3, -⟩ := h_c_list
      rw [hw, if_pos hc]
      refine ⟨l1, by omega, by rw [take_toList, slice_splice_out (by omega), ← take_toList, e1], ?_⟩
      rw [slice_splice_in (by omega) (by omega) (by omega), Nat.sub_self, ← take_toList, l3]
    · vc
      rw [hw, if_neg hc]; exact ⟨rfl, by omega, e1, by rw [slice_zero]⟩
  obtain ⟨c1, c2, c3, c4⟩ := hcut
  vc_step 4
  have e2 : (splice (splice a 203 a'_0) n_1 (slice s 0 EK)).toList.take n = u ++ le 2 who.length ++ who ++ (slice s 0 EK).toList := by
    rw [take_put (by simp only [EK]; omega) (by simp; omega), take_toList, hn_0, Nat.add_comm, toList_slice_add, slice_splice_out (p := 0 + 205) (by omega), ← take_toList,
      take_put (by omega) (by omega), c3, h_c_le.1, size_slice (by omega), Nat.zero_add, c4, c1]
  have s2 : (splice (splice a 203 a'_0) n_1 (slice s 0 EK)).size = z.size := by simp only [size_splice]; omega
  have n2 : n ≤ 717 + EK := by simp only [EK]; omega
  simp only [EK] at e2 s2 n2
  generalize splice (splice a 203 a'_0) n_1 _ = y at e2 s2
  generalize u ++ le 2 _ ++ who ++ _ = v at e2
  rw [s1] at s2
  clear hn hn_0 c1 c2 c3 c4 h_c_le e1 b1
  vc_cut n ≤ 717 + EK + FP ∧ a.toList.take n = v ++ if e = 2 ∨ e = 3 then fp.toList else [rd s EK]
  · vc
    · exact ⟨by simp only [EK, FP]; omega, by rw [take_put (by omega) (by omega), e2, if_pos hc]⟩
    · exact ⟨by simp only [EK, FP]; omega, by rw [hn, take_wr_succ (by omega), e2, if_neg hc]⟩
  obtain ⟨n3, e3⟩ := hcut
  simp only [EK, FP] at n3 e3
  rw [← e3]
  clear e3
  vc_cut n ≤ 717 + EK + FP + DESC ∧ a.toList.take n = a₀.toList.take n₀ ++
    if e = 1 ∨ e = 4 then (slice pub (oDesc + 8) (11 + EK * rd pub (oDesc + 18))).toList else []
  · sheet at ⊢
    vc_split
    · have := h1 hc
      vc
      exact ⟨by omega, by rw [take_put (by omega) (by omega), if_pos hc, hl1]⟩
    · vc
      exact ⟨by omega, by rw [if_neg hc, List.append_nil]⟩
  sheet at hcut
  obtain ⟨n4, e4⟩ := hcut
  rw [← e4]
  vc_split
  · have := h2 hc
    vc
    exact ⟨by omega, by rw [← take_toList, take_put (by omega) (by omega), if_pos hc, hl2]⟩
  · vc
    exact ⟨by omega, by rw [← take_toList, if_neg hc, List.append_nil]⟩
end Threshold.CCode
