import MoulinProg.LBytesA
/-! Contracts for words and packed vectors. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Threshold.Code Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

section
variable (hp : Md p) {a s : Vec} {n : Nat} {f : Nat → Zp p}
include hp
theorem ld_spec (ha : a.size = n) (hs : Wd 8 s 0 n f) (bs : Bnd s 256) (hn : n < 2 ^ 40) : j_ld.Does O [] [a, s] fun _ out => IsV (out 0) n f := by
  have h1 := hs.1
  vc_start
  vc_for Fill a a₀ (fun i => (f i).val) i
  · exact Fill.start
  · vc
    exact inv.wr (by omega) (by rw [h_load64.1, le_slice_zero (Nat.le_refl _), ← hs.2 i (by omega), Nat.zero_add])
  · vc; exact inv.is (by omega)
theorem st_spec (ha : IsV a n f) (hs : s.size = 8 * n) (hn : n < 2 ^ 40) :
    j_st.Does O [] [s, a] fun _ out => (out 0).size = 8 * n ∧ Bnd (out 0) 256 ∧ Wd 8 (out 0) 0 n f := by
  have sa := ha.size
  have ba := ha.bnd.mono (Nat.le_of_lt hp.lt44)
  vc_start
  vc_for Wd 8 s 0 i f ∧ ∀ k, k < 8 * i → rd s k < 256
  · exact ⟨⟨by omega, nofun⟩, nofun⟩
  · vc
    exact st_step inv h_j_st8.1 h_j_st8.2.1 (h_j_st8.2.2.trans (ha.get (by omega))) (by omega)
  · vc
    exact ⟨by omega, Bnd.of_lt (by decide) fun k hk => inv.2 k (by omega), inv.1⟩
theorem ld4_spec (ha : a.size = n) (hs : Wd 4 s 0 n f) (bs : Bnd s 256) (hn : n < 2 ^ 40) : j_ld4.Does O [] [a, s] fun _ out => IsV (out 0) n f := by
  have h1 := hs.1
  vc_start
  vc_for Fill a a₀ (fun i => (f i).val) i
  · exact Fill.start
  · vc
    exact inv.wr (by omega) (by rw [h_load32.1, le_slice_zero (Nat.le_refl _), ← hs.2 i (by omega), Nat.zero_add])
  · vc; exact inv.is (by omega)
theorem st4_spec {f : Nat → Fq} (ha : IsV a n f) (hs : s.size = 4 * n) (hn : n < 2 ^ 40) :
    j_st4.Does O [] [s, a] fun _ out => (out 0).size = 4 * n ∧ Bnd (out 0) 256 ∧ Wd 4 (out 0) 0 n f := by
  have sa := ha.size
  have ba : Bnd a (2 ^ 23) := ha.bnd.mono (by decide)
  vc_start
  vc_for Wd 4 s 0 i f ∧ ∀ k, k < 4 * i → rd s k < 256
  · exact ⟨⟨by omega, nofun⟩, nofun⟩
  · vc
    have k := num_le_of (n := 4) h_store32 (by have := ba i; omega)
    exact st_step inv k.1 k.2.1 (k.2.2.trans (ha.get (by omega))) (by omega)
  · vc
    exact ⟨by omega, Bnd.of_lt (by decide) fun k hk => inv.2 k (by omega), inv.1⟩
theorem unpack_spec {l : List (Zp p)} (ha : a.size = n) (hs : s.size = lenZ p n) (hl : n ≤ l.length) (h : s.toList <+: encZ l) (hn : n < 2 ^ 40) :
    j_unpack.Does O [p] [a, s] fun _ out => IsV (out 0) n (l.getD · 0) := by
  have bs : Bnd s 256 := Pf.bnd_of_bytes rfl fun x hx => encZ_bytes l x (h.subset hx)
  have ls : s.toList.length = s.size := length_toList'
  unfold encZ at h
  vc_start; vc_split
  · subst hc
    rw [lenZ, if_pos rfl] at hs
    vc_for Fill a a₀ (fun i => (l.getD i 0).val) i
    · exact Fill.start
    · vc
      have := val_lt (l.getD i 0)
      refine inv.wr (by omega) ?_
      rw [h_j_ld3.1, le_slice_zero (Nat.le_refl _), prefix_le h (by omega), readQ _ _ (by simp; omega), getD_val]; omega
    · vc; exact inv.is (by omega)
  · have hq : p ≠ 8380417 := hc
    have hl' := hp.lt34
    rw [lenZ, if_neg hq, lenP] at hs
    vc_for Fill a a₀ (fun i => (l.getD i 0).val) (2 * i)
    · exact Fill.start
    · have bb := bs (9 * i + 8)
      vc
      have v0 := val_lt (l.getD (2 * i) 0); have v1 := val_lt (l.getD (2 * i + 1) 0)
      have r8 := readP hq i (l.map (·.val)) 8 (by simp; omega) (by rw [if_pos (by simp; omega)]; omega)
      have r9 := readP hq i (l.map (·.val)) 9 (by simp; omega) (by rw [if_pos (by simp; omega)])
      rw [le_split (n := 8) (m := 1), r8, getD_val, getD_val] at r9
      rw [getD_val, getD_val] at r8
      have e1 := h_load64.1; have e2 := (num_one s (9 * i + 8)).symm
      rw [le_slice_zero (Nat.le_refl _), prefix_le h (by omega)] at e1
      rw [prefix_le h (by omega)] at e2
      exact (inv.wr (by omega) (by omega)).wr (by rw [size_wr]; omega) (by omega)
    · have bb := bs (9 * (n / 2) + 4)
      vc
      · have v0 := val_lt (l.getD (2 * (n / 2)) 0)
        have r5 := readP hq (n / 2) (l.map (·.val)) 5 (by simp; omega) (by split <;> omega)
        rw [le_split (n := 4) (m := 1), getD_val, getD_val] at r5
        have eo : o = 9 * (n / 2) := by omega
        have e1 := h_load32.1; have e2 := (num_one s (o + 4)).symm
        rw [le_slice_zero (Nat.le_refl _), prefix_le h (by omega)] at e1
        rw [prefix_le h (by omega)] at e2
        have := h_load32.2
        refine ((inv.cast (show _ = n - 1 by omega)).wr (by omega) ?_).cast (show _ = n by omega) |>.is (by rw [size_wr]; omega)
        rw [show n - 1 = 2 * (n / 2) by omega, e2]
        rw [eo] at e1 ⊢; omega
      · exact (inv.cast (by omega)).is (by omega)
theorem pack_spec (ha : IsV a n f) (hs : s.size = lenZ p n) (hn : n < 2 ^ 40) :
    j_pack.Does O [p] [s, a] fun _ out => (out 0).toList = encZ (tab n f) := by
  have sa := ha.size
  have ba := ha.bnd.mono (Nat.le_of_lt hp.lt34)
  rw [encZ_tab]
  vc_start; vc_split
  · subst hc
    rw [lenZ, if_pos rfl] at hs
    vc_for Has s 0 (encN 8380417 (tab i fun i => (f i).val))
    · exact ⟨by simp [tab, encN], by simp [tab, encN, cut]⟩
    · vc
      have := inv.snoc h_j_st3 (u := 3 * i) (by rw [length_encN, length_tab, lenZ, if_pos rfl]; omega) (by omega)
      rwa [tab_snoc, encN_q, List.flatMap_append, ← encN_q, List.flatMap_singleton, ← ha.get (by omega)]
    · vc
      exact has_all inv (by rw [length_encN, length_tab, lenZ, if_pos rfl]; omega)
  · have hq : p ≠ 8380417 := hc
    have L : ∀ m, (encN p (tab m fun i => (f i).val)).length = lenP m := fun m => by rw [length_encN, length_tab, lenZ, if_neg hq]
    rw [lenZ, if_neg hq, lenP] at hs
    vc_for Has s 0 (encN p (tab (2 * i) fun i => (f i).val))
    · exact ⟨by simp [tab, encN], by simp [tab, encN, cut]⟩
    · have b0 := ba (2 * i); have b1 := ba (2 * i + 1)
      vc_call st8_list O
      vc
      have k := (inv.snoc h_j_st8 (u := 9 * i) (by rw [L, lenP]; omega) (by omega)).snoc1 (u := 9 * i + 8) (v := rd a (2 * i + 1) / 2 ^ 30)
        (by rw [List.length_append, L, lenP, length_le]; omega) (by rw [size_splice]; omega)
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, tab_snoc, tab_snoc, List.append_assoc, encN_append _ _ _ (by rw [length_tab]; omega),
        List.singleton_append, encN_cons2 hq, show encN p [] = [] from rfl, List.append_nil, le_add 8 1, ← ha.get (by omega), ← ha.get (by omega),
        ← List.append_assoc, le_mod (n := 8) (y := rd a (2 * i) + rd a (2 * i + 1) % 2 ^ 30 * 2 ^ 34) (by omega),
        show (rd a (2 * i) + 2 ^ 34 * rd a (2 * i + 1)) / 256 ^ 8 = rd a (2 * i + 1) / 2 ^ 30 by omega]
      exact k
    · vc
      · have k := ((inv.snoc h_j_st3 (u := o) (by rw [L, lenP]; omega) (by omega)).snoc1 (u := o + 3) (v := rd a (n - 1) / 2 ^ 24)
          (by rw [List.length_append, L, lenP, length_le]; omega) (by rw [size_splice]; omega)).snoc1 (u := o + 4) (v := rd a (n - 1) / 2 ^ 32)
          (by rw [List.length_append, List.length_append, L, lenP, length_le, length_le]; omega) (by rw [size_wr, size_splice]; omega)
        refine has_all ?_ (by rw [L, lenP, size_wr, size_wr, size_splice]; omega)
        rw [show n = 2 * (n / 2 ^ 1) + 1 by omega, tab_snoc, encN_append _ _ _ (by rw [length_tab]; omega), show encN p [_] = le 5 _ by simp only [encN, if_neg hq]; rfl,
          le_add 3 2, le_add 1 1, Nat.div_div_eq_div_mul, ← ha.get (by omega), ← List.append_assoc, ← List.append_assoc, show 2 * (n / 2 ^ 1) = n - 1 by omega]
        rwa [show 2 * (n / 2 ^ 1) = n - 1 by omega] at k
      · rw [show 2 * (n / 2 ^ 1) = n by omega] at inv
        exact has_all inv (by rw [L, lenP]; omega)
theorem valid_spec (hs : s.size = lenZ p n) (bs : Bnd s 256) (hn : n < 2 ^ 40) :
    j_valid.Does O [n, p] [s] fun r _ => r = bit (∃ l : List (Zp p), l.length = n ∧ encZ l = s.toList) := by
  have bi : IsBytes s.toList := fun x hx => bs.mem hx
  have ls : s.toList.length = s.size := length_toList'
  vc_start; vc; vc_split
  · subst hc
    rw [lenZ, if_pos rfl] at hs
    rw [show bit (∃ l : List (Zp 8380417), l.length = n ∧ encZ l = s.toList) = bit (∀ i, i < n → Num.le s.toList (3 * i) 3 < 8380417) by
      simp only [validQ bi (ls.trans hs)]]
    vc_for ok = bit (∀ j, j < i → Num.le s.toList (3 * j) 3 < 8380417)
    · exact (bit_pos nofun).symm
    · vc
      all_goals have e := h_j_ld3.1; rw [le_slice_zero (Nat.le_refl _)] at e
      · exact (bit_neg fun h => by have := h i (by omega); omega).symm
      · rw [inv]; congr 1; apply propext; rw [forall_lt_succ']; exact ⟨fun h => ⟨h, by omega⟩, And.left⟩
    · vc; exact inv
  · have hq : p ≠ 8380417 := hc
    have hl' := hp.lt34
    rw [lenZ, if_neg hq] at hs
    simp only [validP hp hq bi (ls.trans hs)]
    rw [lenP] at hs
    vc_for ok = bit (∀ j, j < i → Num.le s.toList (9 * j) 9 % 2 ^ 34 < p ∧ Num.le s.toList (9 * j) 9 / 2 ^ 34 < p)
    · exact (bit_pos nofun).symm
    · have bb := bs (9 * i + 8)
      vc
      all_goals
        have e1 := h_load64
        have r : Num.le s.toList (9 * i) 9 = _ := le_split (n := 8) (m := 1)
        rw [num_one] at r
        rw [le_slice_zero (Nat.le_refl _)] at e1
      · exact (bit_neg fun h => by have := h i (by omega); omega).symm
      · rw [inv]; congr 1; apply propext; rw [forall_lt_succ']; exact ⟨fun h => ⟨h, by omega⟩, And.left⟩
    · vc
      · have e1 := h_load32
        have r : Num.le s.toList o 5 = _ := le_split (n := 4) (m := 1)
        rw [num_one] at r
        rw [le_slice_zero (Nat.le_refl _)] at e1
        exact (bit_neg fun h => by have := h.2 (by omega); rw [← show o = 9 * (n / 2) by omega] at this; omega).symm
      · have e1 := h_load32
        have r : Num.le s.toList o 5 = _ := le_split (n := 4) (m := 1)
        rw [num_one] at r
        rw [le_slice_zero (Nat.le_refl _)] at e1
        rw [inv]; congr 1; apply propext; exact ⟨fun h => ⟨h, fun _ => by rw [← show o = 9 * (n / 2) by omega]; omega⟩, And.left⟩
      · rw [inv]; congr 1; apply propext; exact ⟨fun h => ⟨h, fun _ => by omega⟩, And.left⟩
theorem packw_spec {d o : Nat} (h : Wd 8 a o n f) (ba : Bnd a 256) (hd : d + lenZ p n ≤ a.size) (hx : d + lenZ p n ≤ o ∨ o + 8 * n ≤ d)
    (ha : a.size < 2 ^ 40) : j_packw.Does O [d, o, n, p] [a] fun _ out =>
      Has (out 0) d (encZ (tab n f)) ∧ Keeps a (out 0) d (d + lenZ p n) ∧ Bnd (out 0) 256 := by
  have h1 := h.1
  have mono : ∀ x y, x ≤ y → lenZ p x ≤ lenZ p y := fun x y e => by unfold lenZ lenP; split <;> omega
  vc_start
  vc_for Has a d (encZ (tab (min n (512 * b)) f)) ∧ Keeps a₀ a d (d + lenZ p n) ∧ Bnd a 256
  · exact ⟨⟨by simp [tab, encZ, encN]; omega, by simp [tab, encZ, encN, cut]⟩, ⟨rfl, fun _ _ => rfl⟩, ba⟩
  · vc_step 1
    have hm : m = min 512 (n - 512 * b) := by rw [hm]; split <;> omega
    have e1 := lenZ_add (p := p) (n := 512 * b) (by omega) m
    have e2 := mono (512 * b + m) n (by omega)
    have w : Wd 8 (slice a (o + 4096 * b) (8 * m)) 0 m fun i => f (512 * b + i) := by
      have := ((h.keep inv.2.1.1 fun k k1 k2 => inv.2.1.2 k (by omega)).sub (k := 512 * b) (m := m) (by omega)).slice
        (u := o + 4096 * b) (l := 8 * m) (by omega) (by omega) (by omega)
      rwa [show o + 8 * (512 * b) - (o + 4096 * b) = 0 by omega] at this
    vc_call (fun (v : Vec) (hv : v.size = m) => ld_spec O hp hv w inv.2.2.slice (by omega))
    vc_step 2
    vc_call (fun (v u : Vec) (hu : IsV u m fun i => f (512 * b + i)) (hv : v.size = lenZ p m) => pack_spec O hp hu hv (by omega))
    vc
    have sz := size_of_toList h_j_pack
    rw [length_encZ, length_tab] at sz
    have i1 := inv.1
    have i2 := inv.2.1.1
    rw [show min n (512 * b) = 512 * b by omega] at i1
    refine ⟨?_, ⟨by rw [size_splice]; exact i2, fun k hk => by rw [rd_splice_out (by omega)]; exact inv.2.1.2 k hk⟩,
      inv.2.2.splice (Pf.bnd_of_bytes h_j_pack (encZ_bytes _))⟩
    rw [show min n (512 * (b + 1)) = 512 * b + m by omega, tab_add, encZ_append (by rw [length_tab]; omega)]
    exact i1.snoc h_j_pack (by rw [length_encZ, length_tab]; omega) (by omega)
  · vc
    rwa [show min n (512 * ((n + 511) / 2 ^ 9)) = n by omega] at inv
theorem unpackw_spec {l : List (Zp p)} (ha : a.size = 8 * n) (ba : Bnd a 256) (hs : s.size = lenZ p n) (hl : n ≤ l.length) (h : s.toList <+: encZ l)
    (hn : n < 2 ^ 36) : j_unpackw.Does O [p] [a, s] fun _ out => (out 0).size = 8 * n ∧ Bnd (out 0) 256 ∧ Wd 8 (out 0) 0 n (l.getD · 0) := by
  have mono : ∀ x y, x ≤ y → lenZ p x ≤ lenZ p y := fun x y e => by unfold lenZ lenP; split <;> omega
  vc_start; vc_step 1
  have en : n_0 = n := by omega
  vc_for Wd 8 a 0 (min n (512 * b)) (l.getD · 0) ∧ Bnd a 256
  · exact ⟨⟨by omega, fun i hi => by omega⟩, ba⟩
  · vc_step 3
    have hm : m = min 512 (n - 512 * b) := by rw [hm]; split <;> omega
    have e1 := lenZ_add (p := p) (n := 512 * b) (by omega) m
    have e2 := mono (512 * b + m) n_0 (by omega)
    have pre : (slice s j_bytes_r j_bytes_r_2).toList <+: encZ (l.drop (512 * b)) := by
      rw [toList_slice, show j_bytes_r = lenZ p (512 * b) by omega]
      exact pre_chunk h (by omega) (by omega) (by rw [length_toList']; omega) _
    vc_call (fun (v : Vec) (hv : v.size = m) => unpack_spec O hp hv (by rw [size_slice (by omega)]; omega) (by rw [List.length_drop]; omega) pre (by omega))
    vc_call (fun (v u : Vec) (hu : IsV u m ((l.drop (512 * b)).getD · 0)) (hv : v.size = 8 * m) => st_spec O hp hu hv (by omega))
    vc
    have i1 := inv.1
    have sz := h_j_st.1
    rw [show min n (512 * b) = 512 * b by omega] at i1
    refine ⟨?_, inv.2.splice h_j_st.2.1⟩
    rw [show min n (512 * (b + 1)) = 512 * b + m by omega]
    refine (i1.keep size_splice fun k _ hk => rd_splice_out (by omega)).join ?_
    have := (h_j_st.2.2.splice (a := a) (u := 4096 * b) (by omega)).congr (g := fun i => l.getD (512 * b + i) 0) fun i _ => by
      simp [List.getD_eq_getElem?_getD]
    rwa [show 4096 * b + 0 = 0 + 8 * (512 * b) by omega] at this
  · vc
    have i1 := inv.1
    rw [show min n (512 * ((n + 511) / 2 ^ 9)) = n_0 by omega] at i1
    exact ⟨by omega, inv.2, i1⟩
end
end Threshold.JPf
