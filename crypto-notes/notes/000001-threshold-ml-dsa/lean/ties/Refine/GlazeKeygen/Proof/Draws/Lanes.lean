import Refine.GlazeKeygen.Proof.Class
/-! # Four streams at a time -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (Ahead WordsOf Lanes)
open Refine.Pingo.Rp (Input column cell put_cell or_byte chunks column_eq Rows)
open pingo (stream.Four)
namespace Dw
variable [pingo.Keys]
theorem lanes4 : pingo.stream.LANES.val = 4 := by simp [pingo.stream.LANES]
theorem words17 : pingo.stream.WORDS.val = 17 := by simp [pingo.stream.WORDS]
theorem upd {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize) (v : T) (h : i.val < N.val) : Array.update a i v ⦃ r => r = a.set i v ⦄ := by
  rw [Pingo.Four.upd a i v h]; exact (spec_ok _).2 rfl

theorem word_spec (a : Digest) (s : Slice U8) (hs : s.val = a.val) (i : Usize) (hi : i.val < 8) :
    draws.word s i ⦃ x => x.val = number (((bytes a.val).drop (8 * i.val)).take 8) ⦄ := by
  have ls : s.val.length = 64 := by rw [hs]; simp
  unfold draws.word draws.word_loop
  refine index_loop _ (fun b (x : U64) => x.val = number (((bytes a.val).drop (8 * i.val)).take b)) _ _ _ _ (by simp) (by simp [Rust.number]) ?_ ?_
  · rintro b it it' x hb e h
    have hb : b.val < 8 := hb
    simp only [draws.word_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    exact ⟨_, rfl, or_byte a _ _ hi hb x i6 i3 h (by simp [e3, e2, e1, hs]) (by rw [e6, e5])⟩
  · rintro it it' x e h
    simp only [draws.word_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem name_loop (x : Input) (l : Usize) (hl : l.val < 4) (salt : Digest) (root : Z Digest) :
    draws.Source.name_loop ⟨0#usize, 8#usize⟩ salt l x root ⦃ y => (∀ i < 8, cell y i l.val = number (((bytes salt.val).drop (8 * i)).take 8) ∧
      cell y (9 + i) l.val = number (((bytes root.val.val).drop (8 * i)).take 8)) ∧ ∀ w, ∀ m ≠ l.val, cell y w m = cell x w m ⦄ := by
  unfold draws.Source.name_loop
  refine index_loop _ (fun k (y : Input) => (∀ i < k, cell y i l.val = number (((bytes salt.val).drop (8 * i)).take 8) ∧
    cell y (9 + i) l.val = number (((bytes root.val.val).drop (8 * i)).take 8)) ∧ ∀ w, ∀ m ≠ l.val, cell y w m = cell x w m) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < 8 := hi
    simp only [draws.Source.name_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Pingo.Nm.full_index]
    step with word_spec salt salt.to_slice (to_slice_val _) i hi as ⟨u, hu⟩
    step as ⟨a, back, ea, eb⟩
    step with upd a l u hl as ⟨a1, e1⟩
    step with word_spec root.val root.val.to_slice (to_slice_val _) i hi as ⟨v, hv⟩
    step as ⟨i1, e2⟩
    step as ⟨a2, back1, ea2, eb1⟩
    step with upd a2 l v hl as ⟨a3, e3⟩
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
    simp only [draws.Source.name_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem column_of {x y : Input} {l : ℕ} {salt root : Digest} {set : ℕ} (h1 : ∀ i < 8, cell x i l = number (((bytes salt.val).drop (8 * i)).take 8) ∧
    cell x (9 + i) l = number (((bytes root.val).drop (8 * i)).take 8)) (p : ∀ i m, cell y i m = if i = 8 ∧ m = l then set else cell x i m) :
    column y l = bytes salt.val ++ le 8 set ++ bytes root.val := by
  rw [column_eq, show List.range 17 = List.range 8 ++ [8] ++ (List.range 8).map (9 + ·) by decide, List.flatMap_append, List.flatMap_append,
    List.flatMap_map, ← chunks (bytes salt.val) (by simp), ← chunks (bytes root.val) (by simp)]
  congr 1; congr 1
  · exact List.flatMap_congr fun w hw => by simp at hw; rw [p, if_neg (by simp; omega), (h1 w hw).1]
  · simp [p]
  · exact List.flatMap_congr fun w hw => by simp at hw; rw [p, if_neg (by simp; omega), (h1 w hw).2]

theorem spot_lt {n l t : ℕ} (hl : l < 4) (ht : t < n) : n * l + t < 4 * n := by nlinarith
theorem spot_inj {n l t j k : ℕ} (ht : t < n) (hk : k < n) (h : n * j + k = n * l + t) : j = l ∧ k = t := by
  have a := congrArg (· / n) h
  have b := congrArg (· % n) h
  simp only [Nat.mul_add_div (show 0 < n by omega), Nat.div_eq_of_lt ht, Nat.div_eq_of_lt hk, Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk] at a b
  exact ⟨by omega, b⟩
theorem block_fill (n t l : Usize) (hn : n.val ≤ 448) (ht : t.val < n.val) (hl : l.val < 4) (w : Slice Lanes) (lw : w.length = 17) (b : Rows)
    (lb : b.val.length = 4 * n.val) (f : ℕ → Flow) (hw : WordsOf w.val f (17 * t.val)) :
    draws.spread_loop0_loop0 ⟨0#usize, pingo.stream.WORDS⟩ w n t b l ⦃ r => r.val.length = 4 * n.val ∧
      bytes (r.val[n.val * l.val + t.val]!).val = read (f l.val) (136 * t.val) 136 ∧ ∀ k ≠ n.val * l.val + t.val, r.val[k]! = b.val[k]! ⦄ := by
  have W := words17
  have lt := spot_lt hl ht
  have big := usize_big
  unfold draws.spread_loop0_loop0
  refine index_loop _ (fun k (r : Rows) => r.val.length = 4 * n.val ∧
    (bytes (r.val[n.val * l.val + t.val]!).val).take (8 * k) = read (f l.val) (136 * t.val) (8 * k) ∧
    ∀ k ≠ n.val * l.val + t.val, r.val[k]! = b.val[k]!) _ _ _ _ (by simp) ⟨lb, by simp [Mldsa.read], fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    rw [W] at hi
    simp only [draws.spread_loop0_loop0.body, e, bind_tc_ok, lift]
    step with Usize.mul_spec (x := l) (y := n) (by rw [mul_comm]; omega) as ⟨i0, e0⟩
    have n0 : i0.val = n.val * l.val := by rw [e0, mul_comm]
    step as ⟨i1, e1⟩
    have n1 : i1.val = n.val * l.val + t.val := by rw [e1, n0]
    step as ⟨a, back, ea, eb⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s, back1, es, ls, eb1⟩
    step with Pingo.Sto.sget w i (by scalar_tac) as ⟨x, ex⟩
    step with Pingo.Sto.aget x l hl as ⟨v, ev⟩
    step as ⟨s2, e5⟩
    have la : a.val.length = 136 := a.property
    refine ⟨_, rfl, by simpa [eb] using h1, ?_, fun n hn => ?_⟩
    · have vv : v.val = number (read (f l.val) (136 * t.val + 8 * i.val) 8) := by
        rw [ev, ex, hw l.val hl i.val (by scalar_tac)]; congr 2; omega
      have b8 : bytes s2.val = read (f l.val) (136 * t.val + 8 * i.val) 8 := by
        rw [e5, to_slice_val, u64_to_le, vv]
        have := Pingo.le_number (read (f l.val) (136 * t.val + 8 * i.val) 8)
        rwa [show (read (f l.val) (136 * t.val + 8 * i.val) 8).length = 8 by simp [Mldsa.read]] at this
      have l2 : s2.val.length = 8 := by simp [e5]
      have add : read (f l.val) (136 * t.val) (8 * (i.val + 1)) = read (f l.val) (136 * t.val) (8 * i.val) ++ read (f l.val) (136 * t.val + 8 * i.val) 8 := by
        rw [Nat.mul_succ]; unfold Mldsa.read; rw [List.ofFn_add]; simp [Nat.add_assoc]
      rw [add, ← h2, ← b8, ← n1]
      simp only [eb, Slice.set_val_eq]
      rw [getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; omega), List.getElem_set_self, eb1, getElem!_pos r.val _ (by omega), ← ea, e2]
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
    simp only [draws.spread_loop0_loop0.body, e, bind_tc_ok]
    rw [W, List.take_of_length_le (by simp [bytes])] at h2
    exact ⟨_, rfl, h1, h2, h3⟩
abbrev Blocks := Z (Vec (Std.Array U8 136#usize))
theorem squeeze_spec (hw : Words64) (n : Usize) (hn : n.val ≤ 448) (b : Blocks) (lb : b.val.val.length = 4 * n.val) (x f) (h : Ahead x f 0) :
    draws.Source.four_loop1 ⟨0#usize, n⟩ b n x ⦃ r => r.val.val.length = 4 * n.val ∧
      ∀ l < 4, ∀ k < n.val, bytes (r.val.val[n.val * l + k]!).val = read (f l) (136 * k) 136 ⦄ := by
  unfold draws.Source.four_loop1
  refine index_loop _ (fun t (s : Blocks × stream.Four) => s.1.val.val.length = 4 * n.val ∧ Ahead s.2 f t ∧
    ∀ l < 4, ∀ k < t, bytes (s.1.val.val[n.val * l + k]!).val = read (f l) (136 * k) 136) _ _ _ _ (by simp) ⟨lb, h, by simp⟩ ?_ ?_
  · rintro t it it' ⟨r, y⟩ ht e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [draws.Source.four_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
      alloc.vec.Vec.deref_mut]
    step with Pingo.block_spec (Pingo.laws hw) h2 as ⟨w, y', g1, g2, g3⟩
    have inner (s : Rows) (hs : s.val = r.val.val) : draws.spread w n t s ⦃ r' => r'.val.length = 4 * n.val ∧
        ∀ l < 4, ∀ k < t.val + 1, bytes (r'.val[n.val * l + k]!).val = read (f l) (136 * k) 136 ⦄ := by
      unfold draws.spread draws.spread_loop0
      refine index_loop _ (fun j (s : Rows) => s.val.length = 4 * n.val ∧
        ∀ l < 4, ∀ k, k < t.val ∨ k = t.val ∧ l < j → bytes (s.val[n.val * l + k]!).val = read (f l) (136 * k) 136) _ _ _ _ (by simp)
        ⟨hs ▸ h1, fun l hl k hk => hs ▸ h3 l hl k (by simpa using hk)⟩ ?_ ?_
      · rintro j it it' s hj e ⟨k1, k2⟩
        rw [lanes4] at hj
        simp only [draws.spread_loop0.body, e, bind_tc_ok]
        step with block_fill n t j hn ht hj w g1 s k1 f g2 as ⟨s', m1, m2, m3⟩
        refine ⟨_, rfl, m1, fun l hl k hk => ?_⟩
        by_cases c : k = t.val ∧ l = j.val
        · rw [c.1, c.2, m2]
        · rw [m3 _ fun q => c (spot_inj ht (by omega) q).symm]; exact k2 l hl k (by omega)
      · rintro it it' s e k
        simp only [draws.spread_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, k.1, fun l hl j hj => k.2 l hl j (by rw [lanes4]; omega)⟩
    step with inner _ rfl as ⟨r', m1, m2⟩
    exact ⟨_, rfl, m1, g3, m2⟩
  · rintro it it' ⟨r, y⟩ e ⟨h1, _, h3⟩
    simp only [draws.Source.four_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h3⟩
end Dw

end Refine.GlazeKeygen
