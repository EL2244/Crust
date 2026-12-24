import MoulinProg.SBase
/-! The view tag and the stream over a text. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
namespace Seal

theorem octs_of {a : Vec} {n : Nat} (h : a.size = n) (b : Bnd a 256) : Octs n a.toList := ⟨by simpa using h, fun _ hx => b.mem hx⟩
theorem size_y {th : Vec} {y : Y} (h : th.toList = bytesOf y) : th.size = 64 := by rw [size_of_toList h]; simp [bytesOf]
theorem wtByte_le (w : Wt) : wtByte w ≤ 2 := by rcases w with _ | _ | _ <;> decide
theorem le2 {b : Nat} (h : b < 8192) : le 2 b = [b % 2 ^ 8, b / 2 ^ 8] := by
  show [b / 256 ^ 0 % 256, b / 256 ^ 1 % 256] = _
  rw [show b / 256 ^ 0 % 256 = b % 2 ^ 8 by omega, show b / 256 ^ 1 % 256 = b / 2 ^ 8 by omega]
theorem slice2 {a : Vec} {p : Nat} (h : p + 2 ≤ a.size) : (slice a p 2).toList = [rd a p, rd a (p + 1)] := by rw [toList_slice_map h]; rfl
theorem slice3 {a : Vec} {p : Nat} (h : p + 3 ≤ a.size) : (slice a p 3).toList = [rd a p, rd a (p + 1), rd a (p + 2)] := by
  rw [toList_slice_map h]; rfl
theorem vtag_run {o : Ops} (T : Tied O o) (y : Y) (a b : Place) (w : Wt) (t key th : Vec) (x1 x2 x3 : Nat) (e1 : x1 = a.val) (e2 : x2 = b.val)
    (e3 : x3 = wtByte w) (ht : t.size = 48) (hk : key.size = 64) (bk : Bnd key 256) (hh : th.toList = bytesOf y) :
    j_vtag.Does O [x1, x2, x3] [t, key, th] fun _ out => (out 0).toList = derive o key.toList (.vtag a b y w) ∧ Bnd (out 0) 256 := by
  have ha := a.isLt
  have hb := b.isLt
  have hw : wtByte w ≤ 2 := wtByte_le w
  have st := size_y hh
  vc_start
  vc
  refine ⟨?_, bnd_t⟩
  rw [xof_t, derive, show (KCall.vtag (K := K) a b y w).len = 48 from rfl,
    ← Tied.take T (c := .key key.toList (.vtag a b y w)) (octs_of hk bk) rfl (by decide), slice3 (by simp), slice3 (by simp), hh]
  congr 1
  simp [rd_wr, input, encKeyed, le2, e1, e2, e3]
theorem xor_lt {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb
theorem cover_run {o : Ops} (T : Tied O o) (y : Y) (i : Place) (w : Wt) (text : Bytes) (sx sk th : Vec) (me v x l : Nat) (e1 : me = i.val)
    (e2 : v = wtByte w) (e3 : l = text.length) (ssk : sk.size = 48) (bk : Bnd sk 256) (hh : th.toList = bytesOf y) (ht : Has sx x text)
    (hl : l ≤ 2 ^ 25) (bs : Bnd sx 256) (hs : sx.size < 2 ^ 40) :
    j_cover.Does O [me, v, x, l] [sx, sk, th] fun _ out => (out 0).size = sx.size ∧ Bnd (out 0) 256 ∧
      Has (out 0) x (xorB text ((o.ro (.key sk.toList (.stream y i w))).take text.length)) ∧ ∀ k, k < x ∨ x + text.length ≤ k → rd (out 0) k = rd sx k := by
  have hi : me < 256 := e1 ▸ i.isLt
  have hw : v ≤ 2 := e2 ▸ wtByte_le w
  have st := size_y hh
  have hx : x + l ≤ sx.size := e3 ▸ ht.1
  obtain ⟨F, hF⟩ : ∃ F, F = (o.ro (.key sk.toList (.stream y i w))).byte := ⟨_, rfl⟩
  have blk : ∀ b, b < 8192 → stream O .cshake ([82, b % 2 ^ 8, b / 2 ^ 8] ++ (sk.toList ++ (th.toList ++ [me, v]))) 4096 =
      tab 4096 fun t => F (4096 * b + t) := fun b hb => by
    rw [hF, ← Tied.block T (c := .key sk.toList (.stream y i w)) (octs_of ssk bk) rfl hb (by decide), hh]
    congr 1
    simp [input, encKeyed, le2 hb, e1, e2]
  obtain ⟨M, hM⟩ : ∃ M, M = me := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = v := ⟨_, rfl⟩
  vc_start
  vc
  vc_for rd h 0 = 82 ∧ rd h 3 = M ∧ rd h 4 = V ∧ Bnd h 256 ∧ Bnd sx 256 ∧
    ∀ k, rd sx k = if x ≤ k ∧ k < x + l ∧ k < x + 4096 * b then rd sx₀ k ^^^ F (k - x) else rd sx₀ k
  · refine ⟨by simp [rd_wr], by simp [rd_wr, hM], by simp [rd_wr, hV], (((Bnd.zeros (by decide)).wr (by decide)).wr hi).wr (by omega), bs,
      fun k => by rw [if_neg (by omega)]⟩
  · obtain ⟨i2, i3, i4, i5, i6, i7⟩ := inv
    vc_split
    · vc
      have ez : ∀ t, t < 4096 → rd z t = F (4096 * b + t) := fun t ht => by
        rw [slice3 (by simp [sz_h]), slice2 (by omega), i3, i4, hM, hV] at xof_z
        simp only [rd_wr, size_wr, sz_h] at xof_z
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT, and_self, and_true, false_and, if_true, if_false, i2, Nat.zero_add] at xof_z
        rw [blk b hi_b] at xof_z
        rw [rd_of_toList xof_z, tab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]; rfl
      vc_cut m = min 4096 (l - 4096 * b)
      · vc_split
        · vc; omega
        · vc; omega
      vc_for Bnd sx 256 ∧ ∀ k, rd sx k = if x + 4096 * b ≤ k ∧ k < x + 4096 * b + i then rd sx₀ k ^^^ rd z (k - (x + 4096 * b)) else rd sx₀ k
      · exact ⟨i6, fun k => by rw [if_neg (by omega)]⟩
      · obtain ⟨j1, j2⟩ := inv
        have b1 := j1 (x + 4096 * b + i)
        have b2 := bnd_z i
        have b3 := xor_lt b1 b2
        vc
        refine ⟨j1.wr b3, fun k => ?_⟩
        rw [rd_wr]
        by_cases c : k = x + 4096 * b + i
        · rw [if_pos ⟨c, by omega⟩, if_pos (by omega), j2, if_neg (by omega), c, Nat.add_sub_cancel_left]
        · rw [if_neg (fun d => c d.1), j2]
          by_cases d : x + 4096 * b ≤ k ∧ k < x + 4096 * b + i
          · rw [if_pos d, if_pos (by omega)]
          · rw [if_neg d, if_neg (by omega)]
      · vc
        refine ⟨by simp [rd_wr, i2], by simp [rd_wr, i3], by simp [rd_wr, i4], (i5.wr (by omega)).wr (by omega), inv.1, fun k => ?_⟩
        rw [inv.2, i7]
        by_cases d : x + 4096 * b ≤ k ∧ k < x + 4096 * b + m
        · rw [if_pos d, if_neg (by omega), if_pos (by omega), ez _ (by omega), show 4096 * b + (k - (x + 4096 * b)) = k - x by omega]
        · rw [if_neg d]
          by_cases e : x ≤ k ∧ k < x + l ∧ k < x + 4096 * b
          · rw [if_pos e, if_pos (by omega)]
          · rw [if_neg e, if_neg (by omega)]
    · vc
      refine ⟨i2, i3, i4, i5, i6, fun k => ?_⟩
      rw [i7]
      by_cases e : x ≤ k ∧ k < x + l ∧ k < x + 4096 * b
      · rw [if_pos e, if_pos (by omega)]
      · rw [if_neg e, if_neg (by omega)]
  · vc
    obtain ⟨-, -, -, -, i6, i7⟩ := inv
    have ln : (xorB text ((o.ro (.key sk.toList (.stream y i w))).take text.length)).length = l := by simp [xorB, Big.take, tab, e3]
    refine ⟨sz_sx, i6, Has.of_slice' (n := l) (by omega) ?_, fun k hk => by rw [i7, if_neg (by omega)]⟩
    have hs := ht.slice
    rw [← e3, toList_slice_map hx] at hs
    rw [toList_slice_map (by omega), ← e3, ← hs, Big.take, ← hF, xorB, tab, List.zipWith_map, List.zipWith_self]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [i7, if_pos (by omega), Nat.add_sub_cancel_left]

theorem xorB_assoc (a b c : Bytes) : xorB a (xorB b c) = xorB (xorB a b) c := by
  induction a generalizing b c with
  | nil => simp [xorB]
  | cons x a ih => cases b <;> cases c <;> simp_all [xorB, Nat.xor_assoc]
theorem xorB_comm (a b : Bytes) : xorB a b = xorB b a := by
  induction a generalizing b with
  | nil => simp [xorB]
  | cons x a ih => cases b <;> simp_all [xorB, Nat.xor_comm]
theorem sumOf_snoc (l : List Bytes) (t : Bytes) : sumOf (l ++ [t]) = xorB (sumOf l) t := by
  induction l with
  | nil => exact xorB_comm ..
  | cons b l ih => show xorB b (sumOf (l ++ [t])) = xorB (xorB b (sumOf l)) t; rw [ih, xorB_assoc]
theorem span_succ (R : Par) {a k : Nat} (h : a + k < R.places.length) : span R a (k + 1) = span R a k ++ [R.places[a + k]] := by
  unfold span
  rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h]; rfl
theorem span_len (R : Par) (i : Place) (a : Nat) {k n : Nat} (h : k ≤ n) :
    ((span R a k).filter (· ≠ i)).length ≤ ((span R a n).filter (· ≠ i)).length :=
  ((List.take_sublist_take_left h).filter _).length_le
theorem len_take (b : Big) (n : Nat) : (b.take n).length = n := by simp [Big.take, tab]
theorem len_flat {α : Type} (l : List α) (f : α → Bytes) (n : Nat) (h : ∀ a, (f a).length = n) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons, Nat.mul_succ, Nat.add_comm]
/-- A string grows by a slice that is written at its end. -/
theorem grow {a t : Vec} {x y : Nat} {b : Bytes} (h : Has a x b) (e : y = x + b.length) (ht : y + t.size ≤ a.size) :
    Has (splice a y t) x (b ++ t.toList) :=
  Has.append.2 ⟨h.keep size_splice fun _ _ _ => rd_splice_out (by omega), e ▸ Has.of_slice' (n := t.size) (by simpa using ht)
    (by rw [slice_splice_same rfl ht])⟩
end Seal
end Threshold.JPf
