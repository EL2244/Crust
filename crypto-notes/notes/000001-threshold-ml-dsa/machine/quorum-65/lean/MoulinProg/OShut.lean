import MoulinProg.OTests1
import MoulinProg.OFormD
/-! Streams under keys. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {e x t : Nat}

theorem packP_eq : ∀ l : List FP, packP l = encP l
  | a :: b :: l => by rw [packP, encP, packP_eq l]; rfl
  | [_] => rfl
  | [] => rfl
theorem flat_get (g : Nat → Y) (n k : Nat) (hk : k < 64 * n) :
    ((tab n g).flatMap bytesOf).getD k 0 = (bytesOf (g (k / 64))).getD (k % 64) 0 := by
  have l : ∀ m, ((tab m g).flatMap bytesOf).length = 64 * m := fun m => by
    rw [length_rows bytesOf 64 fun _ => by simp [bytesOf], tab_len]
  induction n with
  | zero => omega
  | succ n ih =>
    have e : tab (n + 1) g = tab n g ++ [g n] := by simp [tab, List.range_succ]
    rw [e, List.flatMap_append, List.flatMap_singleton, List.getD_eq_getElem?_getD]
    by_cases c : k < 64 * n
    · rw [List.getElem?_append_left (by rw [l]; exact c), ← List.getD_eq_getElem?_getD, ih c]
    · rw [List.getElem?_append_right (by rw [l]; omega), l, ← List.getD_eq_getElem?_getD, show k / 64 = n by omega,
        show k - 64 * n = k % 64 by omega]
/-- The string s under the stream of the key with the first byte a. -/
def xorS (H : Bytes → Y) (a : Nat) (key : List FP) (s : Bytes) : Bytes :=
  List.zipWith (· ^^^ ·) s ((tab ((s.length + 63) / 64) fun c => H ((a - c / 256) :: six key ++ [c % 256])).flatMap bytesOf)
def strS (H : Bytes → Y) (a : Nat) (key : List FP) (n : Nat) : Nat := (bytesOf (H ((a - n / 64 / 256) :: six key ++ [n / 64 % 256]))).getD (n % 64) 0
theorem xorS_facts (H : Bytes → Y) (a : Nat) (key : List FP) (s : Bytes) :
    (xorS H a key s).length = s.length ∧ ∀ n, n < s.length → (xorS H a key s).getD n 0 = s.getD n 0 ^^^ strS H a key n := by
  have lf : ((tab ((s.length + 63) / 64) fun c => H ((a - c / 256) :: six key ++ [c % 256])).flatMap bytesOf).length = 64 * ((s.length + 63) / 64) := by
    rw [length_rows bytesOf 64 fun _ => by simp [bytesOf], tab_len]
  refine ⟨by rw [xorS, List.length_zipWith, lf]; omega, fun n hn => ?_⟩
  have g := flat_get (fun c => H ((a - c / 256) :: six key ++ [c % 256])) ((s.length + 63) / 64) n (by omega)
  rw [strS, ← g, xorS]
  generalize List.flatMap _ _ = u at lf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (show n < u.length by omega)]
  rfl
theorem xorS_take (H : Bytes → Y) (a : Nat) (key : List FP) (s : Bytes) (m : Nat) : xorS H a key (s.take m) = (xorS H a key s).take m := by
  have x := xorS_facts H a key s
  have y := xorS_facts H a key (s.take m)
  have t : ∀ (l : Bytes) n, n < m → (l.take m).getD n 0 = l.getD n 0 := fun l n h => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
  refine List.ext_getElem (by rw [y.1, List.length_take, List.length_take, x.1]) fun n h1 h2 => ?_
  have h3 : n < (s.take m).length := y.1 ▸ h1
  have h4 := h3
  rw [List.length_take] at h4
  have e := (y.2 n h3).trans ((congrArg (· ^^^ strS H a key n) (t s n (by omega))).trans ((x.2 n (by omega)).symm.trans (t _ n (by omega)).symm))
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at e
theorem pt_list {b : Vec} {l : Bytes} {u n : Nat} (hb : b.size = 52) (hl : l.length = 50) (h : ∀ z, z < 50 → rd b (1 + z) = l.getD z 0) :
    (wr (wr b 0 u) 51 n).toList = u :: l ++ [n] := by
  refine toList_of_rd (by simp [hb, hl]) fun i hi => ?_
  have hi' : i < 52 := by simpa [hb, hl] using hi
  rw [rd_wr, rd_wr, size_wr, hb, List.cons_append]
  cases i with
  | zero => simp
  | succ z =>
    rw [List.getD_cons_succ, List.getD_eq_getElem?_getD]
    by_cases c : z < 50
    · rw [if_neg (by omega), if_neg (by omega), Nat.add_comm, h z c, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
    · rw [if_pos (by omega), List.getElem?_append_right (by omega), show z - l.length = 0 by omega]; rfl
theorem shut_spec (T : Tied O o) {s k : Vec} {key : List FP} {a : Nat} (hs : s.size ≤ 17152 ∧ Bnd s 256) (hk : key.length = 10 ∧ IsV k 10 (key.getD · 0))
    (ha : 1 ≤ a ∧ a < 256) : j_shut.Does O [a] [s, k] fun _ out => (out 0).size = s.size ∧ Bnd (out 0) 256 ∧ (out 0).toList =
      List.zipWith (· ^^^ ·) s.toList ((tab ((s.size + 63) / 64) fun c => o.H ((a - c / 256) :: six key ++ [c % 256])).flatMap bytesOf) := by
  have sk := hk.2.size
  obtain ⟨z1, b1⟩ := hs
  obtain ⟨a1, a2⟩ := ha
  have l6 : (six key).length = 50 := by rw [six, length_rows _ 5 fun _ => tab_len .., hk.1]
  have xf := xorS_facts o.H a key s.toList
  rw [xorS, show s.toList.length = s.size from length_toList'] at xf
  obtain ⟨s1, e1⟩ : ∃ s1, s1 = s := ⟨_, rfl⟩
  obtain ⟨N, eN⟩ : ∃ N, N = s.size := ⟨_, rfl⟩
  vc_start
  vc_call six_spec O (b := zeros 52) (c := a) ⟨size_zeros, Bnd.zeros (by decide)⟩ a2 hk.1 hk.2
  have s52 := h_j_six.1
  vc_for Bnd b 256 ∧ (∀ z, z < 50 → rd b (1 + z) = (six key).getD z 0) ∧ Bnd s 256 ∧
    ∀ n, n < N → rd s n = if n < 64 * c then rd s1 n ^^^ strS o.H a key n else rd s1 n
  · refine ⟨h_j_six.2.1, fun z hz => ?_, b1, fun n _ => by rw [if_neg (by omega), e1]⟩
    have g := rd_of_toList (i := 1 + z) (h_j_six.2.2 0 (by decide))
    rw [rd_wr, if_neg (by omega), List.cons_append, Nat.add_comm 1 z, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD] at g
    rw [Nat.add_comm, g]
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have sN : s.size = N := by omega
    have sb : b.size = 52 := by omega
    vc_split
    · vc
      have ey : ∀ t, t < 64 → rd y t = strS o.H a key (64 * c + t) := fun t ht => by
        rw [pt_list sb l6 i2, Pf.stream_64, T.H _ (by simp [l6])] at xof_y
        rw [rd_of_toList xof_y, strS, show (64 * c + t) / 64 = c by omega, show (64 * c + t) % 64 = t by omega]
      obtain ⟨m, em⟩ : ∃ m, (if N - 64 * c < 64 then N - 64 * c else 64) = m := ⟨_, rfl⟩
      have m1 : m = min 64 (N - 64 * c) := by rw [← em]; split <;> omega
      vc_for Bnd s 256 ∧ ∀ n, rd s n = if 64 * c ≤ n ∧ n < 64 * c + i then rd s₀ n ^^^ rd y (n - 64 * c) else rd s₀ n
      · exact ⟨i3, fun n => by rw [if_neg (by omega)]⟩
      · obtain ⟨j1, j2⟩ := inv
        have b3 : rd s (64 * c + i) ^^^ rd y i < 256 := Nat.xor_lt_two_pow (n := 8) (j1 _) (bnd_y i)
        rw [← eN, em] at hi_i
        vc
        refine ⟨j1.wr b3, fun n => ?_⟩
        rw [rd_wr]
        by_cases d : n = 64 * c + i
        · rw [if_pos ⟨d, by omega⟩, if_pos (by omega), j2, if_neg (by omega), d, Nat.add_sub_cancel_left]
        · rw [if_neg (fun g => d g.1), j2]
          by_cases g : 64 * c ≤ n ∧ n < 64 * c + i
          · rw [if_pos g, if_pos (by omega)]
          · rw [if_neg g, if_neg (by omega)]
      · vc
        rw [← eN, em] at inv
        refine ⟨(i1.wr (by omega)).wr (by omega), fun z hz => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i2 z hz, inv.1, fun n hn => ?_⟩
        rw [inv.2, i4 n hn]
        by_cases g : 64 * c ≤ n ∧ n < 64 * c + m
        · rw [if_pos g, if_neg (by omega), if_pos (by omega), ey _ (by omega), show 64 * c + (n - 64 * c) = n by omega]
        · rw [if_neg g]
          by_cases e : n < 64 * c
          · rw [if_pos e, if_pos (by omega)]
          · rw [if_neg e, if_neg (by omega)]
    · vc
      exact ⟨i1, i2, i3, fun n hn => by rw [i4 n hn, if_pos (by omega), if_pos (by omega)]⟩
  · vc
    obtain ⟨-, -, i3, i4⟩ := inv
    refine ⟨by omega, i3, toList_of_rd (by rw [xf.1]; omega) fun n hn => ?_⟩
    have hn' : n < N := by first | omega | (rw [xf.1] at hn; omega)
    rw [i4 n hn', if_pos (by omega), xf.2 n (by omega), getD_toList, e1]
theorem part_eval (H : Bytes → Y) (j : Nat) (key v : List FP) : evalH H (partProg j key v) = let s := List.replicate 64 0 ++ encP v
    List.zipWith (· ^^^ ·) s ((tab ((s.length + 63) / 64) fun c => H ((250 - 2 * j - c / 256) :: six key ++ [c % 256])).flatMap bytesOf) := by
  show evalH H ((askAll (tab _ (partPt j key))).bind fun ys => .ret (List.zipWith (· ^^^ ·) (List.replicate 64 0 ++ packP v) (ys.flatMap bytesOf))) = _
  rw [evalH_bind H _ _ (ask_all H _).1, (ask_all H _).2, packP_eq]
  dsimp only
  rw [tab, tab, List.map_map]; rfl
theorem encResp_eval (H : Bytes → Y) (g : Nat) (key : List FP) {z : List Fq} (hz : z.length = 1280) :
    evalH H (encRespProg g key z) = xorS H (254 - g) key (List.replicate 64 0 ++ encQ z) := by
  show evalH H ((askAll (tab 61 (encRespPt g key))).bind fun ys => .ret (List.zipWith (· ^^^ ·) (encRespText z) (ys.flatMap bytesOf))) = _
  have e : (tab 61 (encRespPt g key)).map H = tab 61 fun c => H ((254 - g - c / 256) :: six key ++ [c % 256]) := by
    rw [tab, tab, List.map_map]
    refine List.map_congr_left fun c hc => ?_
    have := List.mem_range.1 hc
    rw [show c / 256 = 0 by omega, show c % 256 = c by omega]; rfl
  rw [evalH_bind H _ _ (ask_all H _).1, (ask_all H _).2, e, xorS, List.length_append, length_encQ, hz, List.length_replicate]; rfl
end Threshold.JPf
