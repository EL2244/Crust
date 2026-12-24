import MoulinProg.KDealE
import MoulinProg.KDealG
import MoulinProg.KLAux
import MoulinProg.KLogCode
/-! Writing words and packed values chunk by chunk; masks and opened values. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kl_splice {a b : Vec} {n m o : Nat} {f g : Nat → FP} (h : IsV a n f) (h' : IsV b m g) (ho : o + m ≤ n) :
    IsV (Lang.splice a o b) n fun j => if o ≤ j ∧ j < o + m then g (j - o) else f j :=
  ⟨by rw [size_splice]; exact h.1, fun j hj => by
    rw [rd_splice, h'.1, h.1]; by_cases e : o ≤ j ∧ j < o + m
    · rw [if_pos ⟨e.1, e.2, hj⟩]; simp only [if_pos e]; exact h'.2 _ (by omega)
    · rw [if_neg fun x => e ⟨x.1, x.2.1⟩]; simp only [if_neg e]; exact h.2 j hj⟩
theorem kl_get8 {a : Vec} {o n k m x y : Nat} {f : Nat → FP} (w : W8 a o n f) (h : k + m ≤ n) (hx : x = o + 8 * k) (hy : y = 8 * m) :
    Wd 8 (slice a x y) 0 m fun i => f (k + i) := by
  have e := (Wd.sub (w8_iff.1 w) h).slice (u := x) (l := y) (by omega) (by omega) (by have := w.1; omega)
  rwa [show o + 8 * k - x = 0 by omega] at e
theorem kl_one8 {a : Vec} {o n k x : Nat} {f : Nat → FP} (w : W8 a o n f) (h : k < n) (hx : x = o + 8 * k) :
    Num.le (slice a x 8).toList 0 8 = (f k).val := by rw [le_slice_zero (Nat.le_refl _), hx]; exact w.2 k h
theorem kl_only_splice {a0 a b : Vec} {t e o e' : Nat} (h : Only a0 a [(t, e)]) (bb : Bnd b 256) (h1 : t ≤ o) (h2 : o + b.size ≤ e') (h3 : e ≤ e') :
    Only a0 (splice a o b) [(t, e')] :=
  ⟨by rw [size_splice]; exact h.1, h.2.1.splice bb, fun n hn => by
    have := hn _ (List.mem_singleton.2 rfl)
    dsimp only at this
    rw [rd_splice_out (by omega)]
    exact h.2.2 n fun r hr => by rw [List.mem_singleton.1 hr]; dsimp only; omega⟩
theorem kl_put8 {a0 a b : Vec} {t m l o m' : Nat} {F G : Nat → FP} (h : Only a0 a [(t, t + 8 * m)] ∧ W8 a t m F) (hb : b.size = 8 * l ∧ Bnd b 256 ∧ Wd 8 b 0 l G)
    (e : ∀ i, i < l → G i = F (m + i)) (hs : t + 8 * (m + l) ≤ a0.size) (ho : o = t + 8 * m) (hm : m' = m + l) :
    Only a0 (splice a o b) [(t, t + 8 * m')] ∧ W8 (splice a o b) t m' F := by
  subst ho hm
  have sa := h.1.1
  refine ⟨kl_only_splice h.1 hb.2.1 (by omega) (by omega) (by omega), w8_iff.2 (Wd.join ?_ ?_)⟩
  · exact (w8_iff.1 h.2).keep size_splice fun k _ _ => rd_splice_out (by omega)
  · exact ((hb.2.2.congr e).splice (a := a) (u := t + 8 * m) (by have := hb.1; omega) : Wd 8 _ (t + 8 * m + 0) _ _)
theorem kl_tab_add {α : Type} (m l : Nat) (F : Nat → α) : tab (m + l) F = tab m F ++ tab l fun i => F (m + i) := by
  simp [tab, List.range_add, Function.comp_def]
theorem kl_length_tab' {α : Type} (m : Nat) (F : Nat → α) : (tab m F).length = m := by simp [tab]
theorem kl_tab_congr' {α : Type} {m : Nat} {F G : Nat → α} (h : ∀ i, i < m → F i = G i) : tab m F = tab m G :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem kl_length_encP (l : List FP) : (encP l).length = lenP l.length := by rw [← encZ_P, length_encZ, lenZ_P]
theorem kl_putP {a0 a b : Vec} {t m l o m' : Nat} {F G : Nat → FP} (h : Only a0 a [(t, t + lenP m)] ∧ Has a t (encP (tab m F))) (hm2 : m % 2 = 0)
    (hb : b.toList = encZ (tab l G)) (e : ∀ i, i < l → G i = F (m + i)) (hm : m' = m + l) (hs : t + lenP m' ≤ a0.size) (ho : o = t + lenP m) :
    Only a0 (splice a o b) [(t, t + lenP m')] ∧ Has (splice a o b) t (encP (tab m' F)) := by
  subst ho hm
  have sa := h.1.1
  have sb : b.size = lenP l := by rw [size_of_toList hb, length_encZ, kl_length_tab', lenZ_P]
  have ad : lenP (m + l) = lenP m + lenP l := by rw [← lenZ_P, lenZ_add hm2, lenZ_P, lenZ_P]
  have bb : Bnd b 256 := Pf.bnd_of_bytes hb (encZ_bytes _)
  have lm : (encP (tab m F)).length = lenP m := by rw [kl_length_encP, kl_length_tab']
  refine ⟨kl_only_splice h.1 bb (by omega) (by omega) (by omega), ?_⟩
  rw [kl_tab_add, ← encZ_P, encZ_append (by rw [kl_length_tab']; exact hm2), encZ_P, Has.append, lm, ← kl_tab_congr' e, ← hb]
  exact ⟨h.2.keep size_splice fun k _ _ => rd_splice_out (by omega), Has.splice (by omega)⟩
theorem kl_addPad_tab (st : E2E.Lab → Place → Place → Nat → FP) (l : E2E.Lab) (G : List Place) (i : Place) (n : Nat) (f : Nat → FP) :
    addPad st l G i (tab n f) = tab n fun k => f k + padAt st l G i k := by
  apply List.ext_getElem <;> simp [addPad, tab]
theorem kl_nil {a : Vec} {t : Nat} {F : Nat → FP} (h : t ≤ a.size) : W8 a t 0 F := ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem kl_only1 {a b : Vec} {t e o n : Nat} {f : Nat → FP} (h : Only a b [(t, e)]) (w : W8 a o n f) (d : o + 8 * n ≤ t ∨ e ≤ o) : W8 b o n f :=
  h.w (w8_iff.1 w) fun r hr => by rw [List.mem_singleton.1 hr]; exact d
section
variable {a : Vec} (ba : Bnd a 256) (sa : a.size < 2 ^ 40)
include ba sa
theorem submask_spec {t s n keep : Nat} {f g : Nat → FP} (hs : W8 a s n g) (ht : t + 8 * n ≤ a.size) (hf : keep = 1 → W8 a t n f)
    (hx : t + 8 * n ≤ s ∨ s + 8 * n ≤ t) : j_submask.Does O [t, s, n, keep] [a] fun _ out =>
      Only a (out 0) [(t, t + 8 * n)] ∧ W8 (out 0) t n fun k => (if keep = 1 then f k else 0) - g k := by
  have s1 := hs.1
  vc_start
  vc_for Only a₀ a [(t, t + 8 * min n (512 * b))] ∧ W8 a t (min n (512 * b)) fun k => (if keep = 1 then f k else 0) - g k
  · exact ⟨Only.refl ba _, by omega, fun _ h => absurd h (by omega)⟩
  · have b0 := inv.1.2.1
    have e0 : min n (512 * b) = 512 * b := by omega
    rw [e0] at inv
    vc_step 1
    have m1 : m ≤ 512 ∧ 512 * b + m ≤ n ∧ min n (512 * (b + 1)) = 512 * b + m := by rw [hm]; split <;> omega
    vc_cut IsV (slice u 0 m) m fun k => if keep = 1 then f (512 * b + k) else 0
    · vc_split
      · have w := (w8_iff.1 (hf hc)).sub (k := 512 * b) (m := m) m1.2.1
        have w' := kl_only1 inv.1 w (by omega)
        vc_call fun x y h1 h2 h3 => ld_spec O Md.P (a := x) (s := y) (n := m) (f := fun i => f (512 * b + (0 + i))) h1 h2 h3 (by omega)
        · vc
          rw [slice_splice_same sz_u' (by omega)]
          exact h_j_ld.congr fun i _ => by rw [if_pos hc, Nat.zero_add]
        · exact kl_get8 w' (by omega) (by omega) rfl
      · vc
        rw [slice_zeros (by omega)]
        exact IsV.zeros.congr fun i _ => by rw [if_neg hc]
    · have w' := kl_only1 inv.1 hs (by omega)
      vc_call fun x y h1 h2 h3 => ld_spec O Md.P (a := x) (s := y) (n := m) (f := fun i => g (512 * b + i)) h1 h2 h3 (by omega)
      · vc_call vsub_spec O Md.P hcut h_j_ld
        vc_call fun y h1 => st_spec O Md.P (s := y) h_j_vsub h1 (by omega)
        vc
        exact kl_put8 inv h_j_st (fun _ _ => rfl) (by omega) (by omega) m1.2.2
      · exact kl_get8 w' (by omega) (by omega) rfl
  · vc
    rwa [show min n (512 * ((n + 511) / 2 ^ 9)) = n by omega] at inv
theorem absorb_spec {s : Vec} {n : Nat} {f : Nat → FP} {l : List FP} (ha : a.size = 8 * n) (hf : W8 a 0 n f) (hs : s.toList = encP l)
    (hl : l.length = n) : j_absorb.Does O [] [a, s] fun _ out =>
      (out 0).size = a.size ∧ Bnd (out 0) 256 ∧ W8 (out 0) 0 n fun k => l.getD k 0 - f k := by
  have hh : Has s 0 (encZ l) := ⟨by rw [encZ_P, ← hs]; simp, by rw [encZ_P, ← hs]; exact List.take_of_length_le (Nat.le_refl _)⟩
  have ss : s.size = lenP n := by rw [size_of_toList hs, kl_length_encP, hl]
  vc_start
  vc_step 1
  have en : n = n_0 := by omega
  vc_for Only a₀ a [(0, 0 + 8 * min n (512 * b))] ∧ W8 a 0 (min n (512 * b)) fun k => l.getD k 0 - f k
  · exact ⟨Only.refl ba _, by omega, fun _ h => absurd h (by omega)⟩
  · have b0 := inv.1.2.1
    have e0 : min n (512 * b) = 512 * b := by omega
    rw [e0] at inv
    vc_step 1
    have m1 : m ≤ 512 ∧ 512 * b + m ≤ n ∧ min n (512 * (b + 1)) = 512 * b + m := by rw [hm]; split <;> omega
    have ch := hh.chunk (k := 512 * b) (m := m) (by omega) (by omega)
    have l1 : lenZ Fields.P (512 * b) = 2304 * b := by rw [lenZ_P, lenP]; omega
    rw [l1, Nat.zero_add] at ch
    have c1 : 2304 * b + lenZ 16291530649 m ≤ lenP n_0 := ss ▸ ch.1
    vc_step 1
    obtain ⟨rfl, -⟩ := h_j_bytes
    vc_call fun x h1 h2 => unpack_spec O Md.P (a := x) (n := m) (l := l.drop (512 * b)) h1 h2 (by simp; omega) ch.2 (by omega)
    have w := (w8_iff.1 hf).sub (k := 512 * b) (m := m) (by omega)
    have w' := kl_only1 inv.1 w (by omega)
    vc_call fun x y h1 h2 h3 => ld_spec O Md.P (a := x) (s := y) (n := m) (f := fun i => f (512 * b + (0 + i))) h1 h2 h3 (by omega)
    · vc_call vsub_spec O Md.P h_j_unpack h_j_ld
      vc_call fun y h1 => st_spec O Md.P (s := y) h_j_vsub h1 (by omega)
      vc
      exact kl_put8 inv h_j_st (fun i _ => by simp [List.getD_eq_getElem?_getD]) (by omega) (by omega) m1.2.2
    · exact kl_get8 w' (by omega) (by omega) rfl
  · vc
    rw [show min n (512 * ((n + 511) / 2 ^ 9)) = n by omega, en] at inv
    exact ⟨inv.1.1, inv.1.2.1, inv.2⟩
theorem plus_spec {z : Vec} {t s n : Nat} {f g : Nat → FP} (hz : IsP z n g) (hs : W8 a s n f) (ht : t + 8 * n ≤ a.size)
    (hx : t + 8 * n ≤ s ∨ s + 8 * n ≤ t) : j_plus.Does O [t, s] [a, z] fun _ out =>
      Only a (out 0) [(t, t + 8 * n)] ∧ W8 (out 0) t n fun k => f k + g k := by
  have s1 := hs.1
  have sz := hz.1
  have hp := mdP
  have fp := fpP
  have bz : Bnd z 16291530649 := IsV.bnd (isP_iff.1 hz)
  vc_start
  vc_for Only a₀ a [(t, t + 8 * k)] ∧ W8 a t k fun k => f k + g k
  · exact ⟨Only.refl ba _, kl_nil (t := t) (by omega)⟩
  · have b0 := inv.1.2.1
    have w := kl_one8 (kl_only1 inv.1 hs (by omega)) (k := k) (by omega) rfl
    vc_step 1
    have e1 : load64_r = (f k).val := h_load64.1.trans w
    have b1 : load64_r < 16291530649 := e1 ▸ val_lt _
    vc
    have e2 := val_of h_j_add.1 (h_j_add.2.trans (by rw [e1, nat_val, IsV.nat (isP_iff.1 hz) (by omega)]))
    exact kl_put8 (l := 1) (G := fun _ => f k + g k) inv ⟨h_j_st8.1, h_j_st8.2.1, by have := h_j_st8.1; omega, fun i hi => by
      obtain rfl : i = 0 := by omega
      exact h_j_st8.2.2.trans e2⟩ (fun i hi => by obtain rfl : i = 0 := by omega
                                                  rfl) (by omega) rfl rfl
  · vc
    exact inv
theorem kmove_spec {t s n : Nat} (ht : t + n ≤ a.size) (hs : s + n ≤ a.size) (hx : t + n ≤ s ∨ s + n ≤ t) :
    j_kmove.Does O [t, s, n] [a] fun _ out => Only a (out 0) [(t, t + n)] ∧ ∀ k, k < n → rd (out 0) (t + k) = rd a (s + k) := by
  vc_start
  vc_for Only a₀ a [(t, t + k)] ∧ ∀ j, j < k → rd a (t + j) = rd a₀ (s + j)
  · exact ⟨Only.refl ba _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · have b0 := inv.1.2.1
    have e := inv.1.2.2 (s + k) fun r hr => by rw [List.mem_singleton.1 hr]; dsimp only; omega
    vc
    refine ⟨⟨by rw [size_wr]; exact inv.1.1, b0.wr (b0 _), fun x h => ?_⟩, fun j hj => ?_⟩
    · have := h _ (List.mem_singleton.2 rfl)
      dsimp only at this
      rw [rd_wr_ne (by omega)]
      exact inv.1.2.2 x fun r hr => by rw [List.mem_singleton.1 hr]; dsimp only; omega
    · by_cases c : j = k
      · rw [c, rd_wr_same (by omega), e]
      · rw [rd_wr_ne (by omega)]; exact inv.2 j (by omega)
  · vc; exact inv
end
end Threshold.JPf
