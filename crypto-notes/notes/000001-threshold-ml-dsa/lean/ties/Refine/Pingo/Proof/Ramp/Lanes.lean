import Refine.Pingo.Proof.Ramp.Sample
/-! # Four streams at a time -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Rp
open Dr Rn Sq
abbrev Input := Std.Array Lanes 17#usize
def column (x : Input) (l : ℕ) : Bytes := x.val.flatMap fun w => le 8 (w.val[l]!).val
def cell (x : Input) (w l : ℕ) : ℕ := ((x.val[w]!).val[l]!).val

theorem put_cell (x : Input) (w l : Usize) (hw : w.val < 17) (hl : l.val < 4) (v : U64) (i m : ℕ) :
    cell (x.set w ((x.val[w.val]'(by simpa using hw)).set l v)) i m = if i = w.val ∧ m = l.val then v.val else cell x i m := by
  have l1 : x.val.length = 17 := x.property
  have l2 : (x.val[w.val]'(by simpa using hw)).val.length = 4 := (x.val[w.val]'(by simpa using hw)).property
  unfold cell
  simp only [Array.set_val_eq]
  by_cases c : i = w.val
  · subst c
    rw [getElem!_pos (List.set _ _ _) _ (by simp; omega), List.getElem_set_self, Array.set_val_eq, getElem!_pos x.val _ (by omega)]
    by_cases c : m = l.val
    · subst c; rw [getElem!_pos (List.set _ _ _) _ (by simp; omega), List.getElem_set_self]; simp
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]; simp [c]
  · rw [List.getElem!_eq_getElem?_getD (l := List.set _ _ _), List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]; simp [c]
theorem or_byte (a : Digest) (i b : ℕ) (hi : i < 8) (hb : b < 8) (s x : U64) (y : U8) (hs : s.val = number (((bytes a.val).drop (8 * i)).take b))
    (hy : y = a.val[8 * i + b]'(by simp; omega)) (hx : x.val = (UScalar.cast .U64 y).val <<< (8 * b) % U64.size) :
    (s ||| x).val = number (((bytes a.val).drop (8 * i)).take (b + 1)) := by
  have la : (bytes a.val).length = 64 := by simp
  have y8 : y.val < 256 := by scalar_tac
  have c : (UScalar.cast .U64 y).val = y.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have lt := number_lt (((bytes a.val).drop (8 * i)).take b)
  have ln : (((bytes a.val).drop (8 * i)).take b).length = b := by simp; omega
  have p : 2 ^ (8 * b) = 256 ^ b := by rw [pow_mul]; rfl
  have q : 256 ^ b * y.val < 2 ^ 64 := by
    have : 256 ^ b ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  rw [ln] at lt
  rw [UScalar.val_or, hs, hx, c, Nat.shiftLeft_eq, p, mul_comm y.val, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using q), Nat.or_comm, ← p,
    ← Nat.two_pow_add_eq_or_of_lt (by rwa [p]), List.take_succ_eq_append_getElem (by simp; omega), number, number, List.map_append, Nat.ofDigits_append]
  simp [p, hy, bytes, byte_val, add_comm, show b ≤ 64 - 8 * i by omega]
theorem words_loop (salt root : Digest) (i : Usize) (hi : i.val < 8) : ramp.lay_loop0_loop0 ⟨0#usize, 8#usize⟩ salt root i 0#u64 0#u64 ⦃ x y =>
    x.val = number (((bytes salt.val).drop (8 * i.val)).take 8) ∧ y.val = number (((bytes root.val).drop (8 * i.val)).take 8) ⦄ := by
  unfold ramp.lay_loop0_loop0
  refine index_loop _ (fun b (s : U64 × U64) => s.1.val = number (((bytes salt.val).drop (8 * i.val)).take b) ∧
    s.2.val = number (((bytes root.val).drop (8 * i.val)).take b)) _ _ _ _ (by simp) (by simp [number]) ?_ ?_
  · rintro b it it' ⟨x, y⟩ hb e ⟨h1, h2⟩
    have hb : b.val < 8 := hb
    simp only [ramp.lay_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    exact ⟨_, rfl, or_byte salt _ _ hi hb x i6 i3 h1 (by simp [e3, e2, e1]) (by rw [e6, e5]),
      or_byte root _ _ hi hb y i12 i9 h2 (by simp [e9, e8, e7]) (by rw [e12, e11])⟩
  · rintro it it' ⟨x, y⟩ e h
    simp only [ramp.lay_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem chunks (b : Bytes) (h : b.length = 64) : (List.range 8).flatMap (fun i => le 8 (number ((b.drop (8 * i)).take 8))) = b := by
  have e (i : ℕ) (hi : i ∈ List.range 8) : le 8 (number ((b.drop (8 * i)).take 8)) = (b.drop (8 * i)).take 8 := by
    have := le_number ((b.drop (8 * i)).take 8)
    rwa [show ((b.drop (8 * i)).take 8).length = 8 by simp at hi ⊢; omega] at this
  rw [List.flatMap_congr e]
  have key (k : ℕ) : (List.range k).flatMap (fun i => (b.drop (8 * i)).take 8) = b.take (8 * k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]; simp
  rw [key, List.take_of_length_le (by omega)]
theorem column_eq (x : Input) (l : ℕ) : column x l = (List.range 17).flatMap fun w => le 8 (cell x w l) := by
  have l1 : x.val.length = 17 := x.property
  have : x.val = (List.range 17).map (x.val[·]!) := List.ext_getElem (by simp) fun i h1 h2 => by rw [List.getElem_map, List.getElem_range, getElem!_pos x.val i h1]
  rw [column, this, List.flatMap_map]; rfl
theorem lay_spec (x : Input) (l : Usize) (hl : l.val < 4) (salt root : Digest) (set : U64) : ramp.lay x l salt set root ⦃ y =>
    column y l.val = bytes salt.val ++ le 8 set.val ++ bytes root.val ∧ ∀ m ≠ l.val, column y m = column x m ⦄ := by
  unfold ramp.lay ramp.lay_loop0
  refine spec_bind (Pₘ := fun y : Input => (∀ i < 8, cell y i l.val = number (((bytes salt.val).drop (8 * i)).take 8) ∧
    cell y (9 + i) l.val = number (((bytes root.val).drop (8 * i)).take 8)) ∧ ∀ w, ∀ m ≠ l.val, cell y w m = cell x w m) ?_ ?_
  · refine index_loop _ (fun k (y : Input) => (∀ i < k, cell y i l.val = number (((bytes salt.val).drop (8 * i)).take 8) ∧
      cell y (9 + i) l.val = number (((bytes root.val).drop (8 * i)).take 8)) ∧ ∀ w, ∀ m ≠ l.val, cell y w m = cell x w m) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' y hi e ⟨h1, h2⟩
      have hi : i.val < 8 := hi
      simp only [ramp.lay_loop0.body, e, bind_tc_ok]
      step with words_loop salt root i hi as ⟨u, v, hu, hv⟩
      step as ⟨a, back, ea, eb⟩
      step with upd_spec a l u hl as ⟨a1, e1⟩
      step as ⟨i1, e2⟩
      step as ⟨a2, back1, ea2, eb1⟩
      step with upd_spec a2 l v hl as ⟨a3, e3⟩
      have p1 := put_cell y i l (by omega) hl u
      have p2 := put_cell (back a1) i1 l (by omega) hl v
      rw [← ea2, ← e3, ← eb1] at p2
      rw [← ea, ← e1, ← eb] at p1
      refine ⟨_, rfl, fun j hj => ?_, fun w m hm => by rw [p2, p1, h2 w m hm]; simp [hm]⟩
      rw [p2, p2, p1, p1, e2]
      by_cases c : j = i.val
      · subst c; simp [hu, hv]
      · have := h1 j (by omega)
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact this
    · rintro it it' y e h
      simp only [ramp.lay_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  · rintro y ⟨h1, h2⟩
    step as ⟨a, back, ea, eb⟩
    step with upd_spec a l set hl as ⟨a1, e1⟩
    have p (i m : ℕ) : cell (back a1) i m = if i = 8 ∧ m = l.val then set.val else cell y i m := by
      rw [eb, e1, ea]; exact put_cell y 8#usize l (by simp) hl set i m
    refine ⟨?_, fun m hm => by rw [column_eq, column_eq]; exact List.flatMap_congr fun w _ => by rw [p, h2 w m hm]; simp [hm]⟩
    rw [column_eq, show List.range 17 = List.range 8 ++ [8] ++ (List.range 8).map (9 + ·) by decide, List.flatMap_append, List.flatMap_append,
      List.flatMap_map, ← chunks (bytes salt.val) (by simp), ← chunks (bytes root.val) (by simp)]
    congr 1; congr 1
    · exact List.flatMap_congr fun w hw => by simp at hw; rw [p, if_neg (by simp; omega), (h1 w hw).1]
    · simp [p]
    · exact List.flatMap_congr fun w hw => by simp at hw; rw [p, if_neg (by simp; omega), (h1 w hw).2]

abbrev Rows := Slice (Std.Array U8 136#usize)
theorem block_fill (n t l : Usize) (hn : n.val = 320) (ht : t.val < 320) (hl : l.val < 4) (w : Slice Lanes) (lw : w.length = 17) (b : Rows) (lb : b.val.length = 1280)
    (f : ℕ → Flow) (hw : WordsOf w.val f (17 * t.val)) :
    ramp.squeeze_loop0_loop0_loop0 ⟨0#usize, stream.WORDS⟩ n b t w l ⦃ r => r.val.length = 1280 ∧
      bytes (r.val[320 * l.val + t.val]!).val = read (f l.val) (136 * t.val) 136 ∧ ∀ k ≠ 320 * l.val + t.val, r.val[k]! = b.val[k]! ⦄ := by
  have W : stream.WORDS.val = 17 := by simp [stream.WORDS]
  unfold ramp.squeeze_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Rows) => r.val.length = 1280 ∧
    (bytes (r.val[320 * l.val + t.val]!).val).take (8 * k) = read (f l.val) (136 * t.val) (8 * k) ∧
    ∀ k ≠ 320 * l.val + t.val, r.val[k]! = b.val[k]!) _ _ _ _ (by simp) ⟨lb, by simp [Mldsa.read], fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    rw [W] at hi
    simp only [ramp.squeeze_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i0, e0⟩
    have n0 : i0.val = 320 * l.val := by rw [e0, hn, mul_comm]
    step as ⟨i1, e1⟩
    have n1 : i1.val = 320 * l.val + t.val := by rw [e1, n0]
    step as ⟨a, back, ea, eb⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s, back1, es, ls, eb1⟩
    step with Rn.slice_get w i (by scalar_tac) as ⟨x, ex⟩
    step with get_spec x l hl as ⟨v, ev⟩
    step as ⟨s2, e5⟩
    have la : a.val.length = 136 := a.property
    refine ⟨_, rfl, by simpa [eb] using h1, ?_, fun n hn => ?_⟩
    · have vv : v.val = number (read (f l.val) (136 * t.val + 8 * i.val) 8) := by
        rw [ev, ex, hw l.val hl i.val (by scalar_tac)]; congr 2; omega
      have b8 : bytes s2.val = read (f l.val) (136 * t.val + 8 * i.val) 8 := by
        rw [e5, to_slice_val, u64_to_le, vv]
        have := le_number (read (f l.val) (136 * t.val + 8 * i.val) 8)
        rwa [show (read (f l.val) (136 * t.val + 8 * i.val) 8).length = 8 by simp [Mldsa.read]] at this
      have l2 : s2.val.length = 8 := by simp [e5]
      have add : read (f l.val) (136 * t.val) (8 * (i.val + 1)) = read (f l.val) (136 * t.val) (8 * i.val) ++ read (f l.val) (136 * t.val + 8 * i.val) 8 := by
        rw [Nat.mul_succ]; unfold Mldsa.read; rw [List.ofFn_add]; simp [Nat.add_assoc]
      rw [add, ← h2, ← b8, ← n1]
      simp only [eb, Slice.set_val_eq]
      rw [getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; scalar_tac), List.getElem_set_self, eb1, getElem!_pos r.val _ (by scalar_tac), ← ea, e2]
      simp only [bytes, ← List.map_take, ← List.map_append]
      congr 1
      refine List.ext_getElem (by simp; omega) fun j j1 j2 => ?_
      have j3 : j < 8 * (i.val + 1) := by simp at j1; omega
      rw [List.getElem_take]
      by_cases c : j < 8 * i.val
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_setSlice!_prefix _ _ _ _ ⟨c, by omega⟩]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_setSlice!_middle _ _ _ _ (by omega)]
        simp [show min (8 * i.val) 136 = 8 * i.val by omega]
    · simp only [eb, Slice.set_val_eq]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD, h3 n hn]
  · rintro it it' r e ⟨h1, h2, h3⟩
    simp only [ramp.squeeze_loop0_loop0_loop0.body, e, bind_tc_ok]
    rw [W, List.take_of_length_le (by simp [bytes])] at h2
    exact ⟨_, rfl, h1, h2, h3⟩
theorem squeeze_spec (hx : Laws) (n : Usize) (hn : n.val = 320) (b : Rows) (lb : b.val.length = 1280) (x f) (h : Ahead x f 0) :
    ramp.squeeze x n b ⦃ _ r => r.val.length = 1280 ∧ ∀ l < 4, ∀ k < 320, bytes (r.val[320 * l + k]!).val = read (f l) (136 * k) 136 ⦄ := by
  unfold ramp.squeeze ramp.squeeze_loop0
  refine index_loop _ (fun t (s : stream.Four × Rows) => s.2.val.length = 1280 ∧ Ahead s.1 f t ∧
    ∀ l < 4, ∀ k < t, bytes (s.2.val[320 * l + k]!).val = read (f l) (136 * k) 136) _ _ _ _ (by simp) ⟨lb, h, by simp⟩ ?_ ?_
  · rintro t it it' ⟨y, r⟩ ht e ⟨h1, h2, h3⟩
    simp only [ramp.squeeze_loop0.body, e, bind_tc_ok]
    step with block_spec hx h2 as ⟨w, y', g1, g2, g3⟩
    have inner : ramp.squeeze_loop0_loop0 ⟨0#usize, stream.LANES⟩ n r t w ⦃ r' => r'.val.length = 1280 ∧
        ∀ l < 4, ∀ k < t.val + 1, bytes (r'.val[320 * l + k]!).val = read (f l) (136 * k) 136 ⦄ := by
      unfold ramp.squeeze_loop0_loop0
      refine index_loop _ (fun j (s : Rows) => s.val.length = 1280 ∧
        ∀ l < 4, ∀ k, k < t.val ∨ k = t.val ∧ l < j → bytes (s.val[320 * l + k]!).val = read (f l) (136 * k) 136) _ _ _ _ (by simp)
        ⟨h1, fun l hl k hk => h3 l hl k (by simpa using hk)⟩ ?_ ?_
      · rintro j it it' s hj e ⟨k1, k2⟩
        rw [LANES_val] at hj
        simp only [ramp.squeeze_loop0_loop0.body, e, bind_tc_ok]
        step with block_fill n t j hn (by omega) hj w g1 s k1 f g2 as ⟨s', m1, m2, m3⟩
        refine ⟨_, rfl, m1, fun l hl k hk => ?_⟩
        by_cases c : k = t.val ∧ l = j.val
        · rw [c.1, c.2, m2]
        · rw [m3 _ (by omega)]; exact k2 l hl k (by omega)
      · rintro it it' s e k
        simp only [ramp.squeeze_loop0_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, k.1, fun l hl j hj => k.2 l hl j (by rw [LANES_val]; omega)⟩
    step with inner as ⟨r', m1, m2⟩
    exact ⟨_, rfl, m1, g3, m2⟩
  · rintro it it' ⟨y, r⟩ e ⟨h1, _, h3⟩
    simp only [ramp.squeeze_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, fun l hl k hk => h3 l hl k (by omega)⟩
end Rp

end Refine.Pingo
