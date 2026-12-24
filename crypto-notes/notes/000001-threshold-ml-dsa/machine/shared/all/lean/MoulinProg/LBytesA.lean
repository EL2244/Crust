import MoulinProg.LField
import MoulinProg.LBytesCode
/-! Single words, and lemmas for packed vectors. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Threshold.Code Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem _root_.Threshold.JCode.j_bytes.spec (n m : Nat) (h : n < 2 ^ 56) : j_bytes.Does O [n, m] [] fun r _ => r = lenZ m n ∧ r ≤ 6 * n := by
  vc_start; vc; vc_split
  · vc; unfold lenZ lenP; rw [if_neg (by omega)]; omega
  · vc; unfold lenZ; rw [if_pos (by omega)]; omega
theorem st8_list (s : Vec) (x : Nat) (hs : s.size = 8) : j_st8.Does O [x] [s] fun _ out => (out 0).toList = le 8 x := by
  vc_start; vc
  refine toList_of_rd (by simp [length_le, hs]) fun i hi => ?_
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by simp only [size_wr, hs] at hi; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rd_wr, hs, le, tab]
theorem _root_.Threshold.JCode.j_st3.spec (s : Vec) (x : Nat) (hs : s.size = 3) : j_st3.Does O [x] [s] fun _ out => (out 0).toList = le 3 x := by
  vc_start; vc
  refine toList_of_rd (by simp [length_le, hs]) fun i hi => ?_
  have : i = 0 ∨ i = 1 ∨ i = 2 := by simp only [size_wr, hs] at hi; omega
  rcases this with rfl | rfl | rfl <;> simp [rd_wr, hs, le, tab]
theorem _root_.Threshold.JCode.j_ld3.spec (s : Vec) (hs : s.size = 3) (hb : Bnd s 256) :
    j_ld3.Does O [] [s] fun r _ => r = Num.le s.toList 0 3 ∧ r < 2 ^ 24 := by
  vc_start; vc
  have := hb 0; have := hb 1; have := hb 2
  have e : Num.le s.toList 0 3 = rd s 0 + rd s 1 * 256 + rd s 2 * 65536 := by simp [Num.le, rd_eq]
  omega
theorem num_le_of {a : Vec} {n x : Nat} (h : a.toList = le n x) (hx : x < 256 ^ n) : a.size = n ∧ Bnd a 256 ∧ Num.le a.toList 0 n = x := by
  refine ⟨by rw [size_of_toList h, length_le], Pf.bnd_of_bytes h (le_bytes _ _), ?_⟩
  have := num_le_le x [] (Nat.le_refl n)
  rw [h, ← List.append_nil (le n x), this, Nat.mod_eq_of_lt hx]
theorem Md.lt44 (hp : Md p) : p < 2 ^ 44 := by rcases hp with rfl | rfl <;> decide
theorem Md.lt34 (hp : Md p) : p < 2 ^ 34 := by rcases hp with rfl | rfl <;> decide
theorem num_one (s : Vec) (o : Nat) : Num.le s.toList o 1 = rd s o := by simp [Num.le, rd_eq]
theorem st_step {s b : Vec} {w i : Nat} {f : Nat → Zp p} (h : Wd w s 0 i f ∧ ∀ k, k < w * i → rd s k < 256) (hb : b.size = w) (bb : Bnd b 256)
    (e : Num.le b.toList 0 w = (f i).val) (hs : w * i + w ≤ s.size) :
    Wd w (splice s (w * i) b) 0 (i + 1) f ∧ ∀ k, k < w * (i + 1) → rd (splice s (w * i) b) k < 256 := by
  refine ⟨(h.1.keep size_splice fun k _ hk => rd_splice_out (by omega)).join ?_, fun k hk => ?_⟩
  · have := Wd.splice (a := s) (u := w * i) (s := w) (b := b) (o := 0) (n := 1) (f := fun j => f (i + j))
      ⟨by omega, fun j hj => by rw [show j = 0 by omega]; exact e⟩ (by omega)
    rwa [Nat.add_comm] at this
  · rw [rd_splice]; split
    · exact bb _
    · exact h.2 k (by rw [Nat.mul_add] at hk; omega)
theorem Has.snoc {a b : Vec} {o u : Nat} {x y : Bytes} (h : Has a o x) (hb : b.toList = y) (e : u = o + x.length) (hs : u + b.size ≤ a.size) :
    Has (Lang.splice a u b) o (x ++ y) :=
  Has.append.2 ⟨h.keep size_splice fun k _ hk => rd_splice_out (by omega), by rw [← e, ← hb]; exact Has.splice hs⟩
theorem Has.snoc1 {a : Vec} {o u v : Nat} {x : Bytes} (h : Has a o x) (e : u = o + x.length) (hs : u < a.size) :
    Has (wr a u (v % 2 ^ 8)) o (x ++ le 1 v) :=
  Has.append.2 ⟨h.keep size_wr fun k _ hk => rd_wr_ne (by omega), by
    have l : (Lang.slice (wr a u (v % 2 ^ 8)) u 1).size = 1 := size_slice (by rw [size_wr]; omega)
    rw [← e]
    refine Has.of_slice (n := 1) (toList_of_rd (by rw [l, length_le]) fun i hi => ?_) (by rw [size_wr]; omega)
    obtain rfl : i = 0 := by omega
    rw [rd_slice_lt (by omega), Nat.add_zero, rd_wr, if_pos ⟨rfl, hs⟩]; simp [le, tab]⟩
theorem le_add (n m x : Nat) : le (n + m) x = le n x ++ le m (x / 256 ^ n) := by
  simp only [le, tab, List.range_add, List.map_append, List.map_map]
  congr 2; funext i; simp only [Function.comp, Nat.pow_add, Nat.div_div_eq_div_mul]
theorem le_mod {n x y : Nat} (h : x % 256 ^ n = y % 256 ^ n) : le n x = le n y := by
  have a := le_num (le_bytes n x) (Nat.le_of_eq (length_le n x).symm)
  have b := le_num (le_bytes n y) (Nat.le_of_eq (length_le n y).symm)
  have c := num_le_le x [] (Nat.le_refl n)
  have d := num_le_le y [] (Nat.le_refl n)
  rw [List.append_nil] at c d
  rw [List.take_of_length_le (Nat.le_of_eq (length_le ..))] at a b
  rw [← a, ← b, c, d, h]
theorem tab_snoc {α : Type} (n : Nat) (g : Nat → α) : tab (n + 1) g = tab n g ++ [g n] := by simp [tab, List.range_succ]
theorem length_tab {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem encZ_tab (n : Nat) (f : Nat → Zp p) : encZ (tab n f) = encN p (tab n fun i => (f i).val) := by simp [encZ, tab, Function.comp_def]
theorem prefix_le {s t : Bytes} (h : s <+: t) {o m : Nat} (hm : o + m ≤ s.length) : Num.le s o m = Num.le t o m := by
  rw [List.prefix_iff_eq_take.1 h, le_take hm]
theorem has_all {a : Vec} {x : Bytes} (h : Has a 0 x) (hs : a.size = x.length) : a.toList = x := by rw [← h.slice, slice_all hs]
theorem _root_.Threshold.JCode.j_st8.spec (s : Vec) (x : Nat) (hs : s.size = 8) (hx : x < 2 ^ 64) :
    j_st8.Does O [x] [s] fun _ out => (out 0).size = 8 ∧ Bnd (out 0) 256 ∧ Num.le (out 0).toList 0 8 = x := (st8_list O s x hs).mono fun _ _ h => num_le_of h hx
theorem tab_add {α : Type} (n m : Nat) (g : Nat → α) : tab (n + m) g = tab n g ++ tab m fun i => g (n + i) := by
  simp [tab, List.range_add, Function.comp_def]
theorem pre_chunk {s : Bytes} {l : List (Zp p)} {k : Nat} (h : s <+: encZ l) (hk : k % 2 = 0) (hl : k ≤ l.length) (hs : lenZ p k ≤ s.length) (m : Nat) :
    (s.drop (lenZ p k)).take m <+: encZ (l.drop k) := by
  have e : encZ l = encZ (l.take k) ++ encZ (l.drop k) := by
    rw [← encZ_append (by rw [List.length_take, Nat.min_eq_left hl]; exact hk), List.take_append_drop]
  obtain ⟨r, hr⟩ := h
  have := congrArg (List.drop (lenZ p k)) (hr.trans e)
  rw [List.drop_append_of_le_length hs, List.drop_left' (by rw [length_encZ, List.length_take, Nat.min_eq_left hl])] at this
  exact (List.take_prefix _ _).trans ⟨r, this⟩
theorem getD_tab {n i : Nat} (g : Nat → Nat) (h : i < n) : (tab n g).getD i 0 = g i := by simp [tab, List.getD_eq_getElem?_getD, h]
theorem of_vals {n : Nat} {b : Bytes} (g : Nat → Nat) (hg : ∀ i, i < n → g i < p) (h : b = encN p (tab n g)) :
    ∃ l : List (Zp p), l.length = n ∧ encZ l = b :=
  ⟨tab n fun i => nat (g i), length_tab .., by
    rw [encZ_tab, h]; congr 1; exact List.map_congr_left fun i hi => val_nat (hg i (List.mem_range.1 hi))⟩
theorem validQ {n : Nat} {b : Bytes} [FermatPrime 8380417] (hb : IsBytes b) (hl : b.length = 3 * n) :
    (∃ l : List (Zp 8380417), l.length = n ∧ encZ l = b) ↔ ∀ i, i < n → Num.le b (3 * i) 3 < 8380417 := by
  constructor
  · rintro ⟨l, rfl, rfl⟩ i hi
    have := val_lt (l.getD i 0)
    rw [encZ, readQ _ _ (by simpa using hi), getD_val]; omega
  · exact fun h => of_vals _ h (ofQ _ _ hb (by rw [length_tab, hl]) fun i hi => (getD_tab (fun i => Num.le b (3 * i) 3) (by simpa [length_tab] using hi)).symm)
theorem validP {n : Nat} {b : Bytes} (hp : Md p) (hq : p ≠ 8380417) (hb : IsBytes b) (hl : b.length = lenP n) :
    (∃ l : List (Zp p), l.length = n ∧ encZ l = b) ↔ (∀ i, i < n / 2 → Num.le b (9 * i) 9 % 2 ^ 34 < p ∧ Num.le b (9 * i) 9 / 2 ^ 34 < p) ∧
      (n % 2 = 1 → Num.le b (9 * (n / 2)) 5 < p) := by
  have hl' := hp.lt34
  constructor
  · rintro ⟨l, rfl, rfl⟩
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · have := val_lt (l.getD (2 * i) 0); have := val_lt (l.getD (2 * i + 1) 0)
      rw [encZ, readP hq i _ 9 (by simp; omega) (by rw [if_pos (by simp; omega)]), getD_val, getD_val]; omega
    · have := val_lt (l.getD (2 * (l.length / 2)) 0)
      rw [encZ, readP hq _ _ 5 (by simp; omega) (by split <;> omega), getD_val,
        show (l.map (·.val)).getD (2 * (l.length / 2) + 1) 0 = 0 by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl]; omega
  · intro ⟨h1, h2⟩
    refine of_vals (fun t => if t % 2 = 1 then Num.le b (9 * (t / 2)) 9 / 2 ^ 34 else if t + 1 < n then Num.le b (9 * (t / 2)) 9 % 2 ^ 34
      else Num.le b (9 * (t / 2)) 5) (fun t ht => ?_) (ofP hq _ _ hb (by rw [length_tab, hl]) (fun i hi => ?_) fun h => ?_)
    · split
      · exact (h1 _ (by omega)).2
      · split
        · exact (h1 _ (by omega)).1
        · rw [show t / 2 = n / 2 by omega]; exact h2 (by omega)
    · rw [length_tab] at hi
      rw [getD_tab _ (by omega), getD_tab _ hi, if_neg (by omega), if_pos hi, if_pos (by omega), show 2 * i / 2 = i by omega,
        show (2 * i + 1) / 2 = i by omega, Nat.mod_add_div]
    · rw [length_tab] at h ⊢
      rw [getD_tab _ (by omega), if_neg (by omega), if_neg (by omega), show (n - 1) / 2 = n / 2 by omega]
end Threshold.JPf
