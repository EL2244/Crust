import Refine.GlazeJoined.Proof.Cap.Permute
/-! # Four sponges on words -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Round

def V (x : List U64) (i : ℕ) : Lane := (x[i]!).bv
/-- The n words of x from place a on. -/
def seg (x : List U64) (a n : ℕ) : List Lane := (List.range n).map fun i => V x (a + i)
/-- One word goes into the state at its place, and a full block is permuted. -/
def feed (s : State × ℕ) (w : Lane) : State × ℕ :=
  let A := s.1.setIfInBounds s.2 (lane s.1 s.2 ^^^ w); if s.2 + 1 = 17 then (keccakP 24 A, 0) else (A, s.2 + 1)
def close (s : State × ℕ) : State := keccakP 24 (xorByte (xorByte s.1 (8 * s.2) 4) 135 0x80)
/-- The state from which the digest of the words w is read. -/
def squeezed (A : State) (w : List Lane) : State := close (w.foldl feed (A, 0))

theorem V_set (x : List U64) (i : ℕ) (v : U64) (hi : i < x.length) (m : ℕ) : V (x.set i v) m = if m = i then v.bv else V x m := by
  unfold V
  by_cases h : m = i
  · subst h; rw [if_pos rfl, getElem!_pos _ _ (by simpa using hi)]; simp
  · rw [if_neg h]; simp [List.getElem!_eq_getElem?_getD, Ne.symm h]
theorem get_V (a : Slice U64) (i : Usize) (h : i.val < a.length) : Slice.index_usize a i ⦃ x => x.bv = V a.val i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, V, getElem!_pos a.val i.val h]
theorem put_V (a : Slice U64) (i : Usize) (v : U64) (h : i.val < a.length) :
    Slice.update a i v ⦃ r => r.length = a.length ∧ ∀ m, V r.val m = if m = i.val then v.bv else V a.val m ⦄ := by
  step as ⟨x, hx⟩
  rw [hx]; exact ⟨by simp, by rw [Slice.set_val_eq]; exact V_set _ _ _ h⟩
theorem seg_succ (x : List U64) (a n : ℕ) : seg x a (n + 1) = seg x a n ++ [V x (a + n)] := by simp [seg, List.range_succ]
theorem quad_ext {a : Four} {l : ℕ} {A : State} (h : ∀ w < 25, W a (4 * w + l) = lane A w) : quad a l = A :=
  Round.lane_ext fun w hw => by rw [lane_quad _ _ _ hw, h w hw]


theorem load_spec (s : tree.Sponges) (start : Std.Array U64 25#usize) : tree.Sponges.hash_loop0 ⟨0#usize, 25#usize⟩ s start ⦃ r =>
    r.words = s.words ∧ ∀ l < 4, quad r.state.val l = st start ⦄ := by
  unfold tree.Sponges.hash_loop0
  refine index_loop _ (fun k (q : tree.Sponges) => q.words = s.words ∧ ∀ m < 4 * k, W q.state.val m = W start (m / 4)) _ _ _ _ (by simp)
    ⟨rfl, fun m h => by simp at h⟩ ?_ ?_
  · rintro w it it' q hw e ⟨h1, h2⟩
    have hw' : w.val < 25 := by simpa using hw
    simp only [tree.Sponges.hash_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun (r : tree.Sponges) => r.words = s.words ∧ ∀ m < 4 * w.val + 4, W r.state.val m = W start (m / 4)) ?_
      fun r hr => (spec_ok _).2 ⟨r, rfl, hr⟩
    unfold tree.Sponges.hash_loop0_loop0
    refine index_loop _ (fun k (q : tree.Sponges) => q.words = s.words ∧ ∀ m < 4 * w.val + k, W q.state.val m = W start (m / 4)) _ _ _ _ (by simp)
      ⟨h1, h2⟩ ?_ ?_
    · rintro l it it' q hl e ⟨h1, h2⟩
      have hl' : l.val < 4 := by simpa using hl
      simp only [tree.Sponges.hash_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step with get_W start w (by simpa using hw') as ⟨u, hu⟩
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step with put_W q.state.val j u (by simp; omega) as ⟨a, ha⟩
      refine ⟨_, rfl, h1, fun m hm => ?_⟩
      rw [ha]
      split_ifs with c
      · rw [hu, show m / 4 = w.val by omega]
      · exact h2 m (by omega)
    · rintro it it' q e h
      simp only [tree.Sponges.hash_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨q, rfl, h⟩
  · rintro it it' q e ⟨h1, h2⟩
    simp only [tree.Sponges.hash_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨q, rfl, h1, fun l hl => quad_ext fun w hw => ?_⟩
    rw [h2 _ (by simp; omega), show (4 * w + l) / 4 = w by omega, Round.lane_st _ _ hw]; rfl

theorem xor_spec (s : tree.Sponges) (x : Slice U64) (len p i : Usize) (hp : p.val < 17) (hi : i.val < len.val) (hx : 4 * len.val ≤ x.length) :
    tree.Sponges.hash_loop1_loop0 ⟨0#usize, 4#usize⟩ s x len p i ⦃ r => r.words = s.words ∧ ∀ l < 4,
      quad r.state.val l = (quad s.state.val l).setIfInBounds p.val (lane (quad s.state.val l) p.val ^^^ V x.val (l * len.val + i.val)) ⦄ := by
  unfold tree.Sponges.hash_loop1_loop0
  have top : x.length ≤ Usize.max := x.property
  refine index_loop _ (fun k (q : tree.Sponges) => q.words = s.words ∧ ∀ m, W q.state.val m = if m / 4 = p.val ∧ m % 4 < k then
    W s.state.val m ^^^ V x.val (m % 4 * len.val + i.val) else W s.state.val m) _ _ _ _ (by simp) ⟨rfl, fun m => by simp⟩ ?_ ?_
  · rintro l it it' q hl e ⟨h1, h2⟩
    have hl' : l.val < 4 := by simpa using hl
    have b : l.val * len.val ≤ 3 * len.val := Nat.mul_le_mul_right _ (by omega)
    simp only [tree.Sponges.hash_loop1_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
    step as ⟨i1, h1'⟩
    step as ⟨i2, h2'⟩
    step with get_V x i2 (by omega) as ⟨u, hu⟩
    step as ⟨i4, h4⟩
    step as ⟨j, hj⟩
    step with get_W q.state.val j (by simp; omega) as ⟨v, hv⟩
    step with put_W q.state.val j (v ^^^ u) (by simp; omega) as ⟨a, ha⟩
    refine ⟨_, rfl, h1, fun m => ?_⟩
    rw [ha]
    by_cases c : m = j.val
    · rw [if_pos c, if_pos (by omega), show m % 4 = l.val by omega]
      show v.bv ^^^ u.bv = _
      rw [hv, hu, h2, if_neg (by omega), c, h2', h1']
    · rw [if_neg c, h2]
      split_ifs <;> first | rfl | omega
  · rintro it it' q e ⟨h1, h2⟩
    simp only [tree.Sponges.hash_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨q, rfl, h1, fun l hl => quad_ext fun w hw => ?_⟩
    rw [h2, Round.lane_set, show (4 * w + l) / 4 = w by omega, show (4 * w + l) % 4 = l by omega]
    by_cases c : w = p.val
    · rw [if_pos ⟨c, by simpa using hl⟩, if_pos ⟨c.symm, hw⟩, lane_quad _ _ _ (by omega), c]
    · rw [if_neg (fun h => c h.1), if_neg (fun h => c h.1.symm), lane_quad _ _ _ hw]

theorem absorb_spec (s : tree.Sponges) (x : Slice U64) (len : Usize) (hx : 4 * len.val ≤ x.length) :
    tree.Sponges.hash_loop1 ⟨0#usize, len⟩ s x len 0#usize ⦃ r p => r.words = s.words ∧ p.val < 17 ∧ ∀ l < 4,
      (quad r.state.val l, p.val) = (seg x.val (l * len.val) len.val).foldl feed (quad s.state.val l, 0) ⦄ := by
  unfold tree.Sponges.hash_loop1
  refine index_loop _ (fun k (q : tree.Sponges × Usize) => q.1.words = s.words ∧ q.2.val < 17 ∧ ∀ l < 4,
    (quad q.1.state.val l, q.2.val) = (seg x.val (l * len.val) k).foldl feed (quad s.state.val l, 0)) _ _ _ _ (by simp)
    ⟨rfl, by simp, fun l _ => rfl⟩ ?_ ?_
  · rintro i it it' ⟨q, p⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [tree.Sponges.hash_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (xor_spec q x len p i h2 hi hx) fun r ⟨r1, r2⟩ => ?_
    step as ⟨p1, hp1⟩
    have rate : tree.RATE.val = 17 := by unfold tree.RATE; rfl
    split
    · rename_i c
      have c' : p.val + 1 = 17 := by rw [← hp1, c, rate]
      step with permute_spec r.state.val r.between.val as ⟨a, b, ha⟩
      refine ⟨_, rfl, r1.trans h1, by simp, fun l hl => ?_⟩
      rw [seg_succ, List.foldl_append, ← h3 l hl, List.foldl_cons, List.foldl_nil, feed, if_pos c', ← r2 l hl]
      exact congrArg (·, 0) (ha l hl)
    · rename_i c
      have c' : p.val + 1 ≠ 17 := fun h => c (UScalar.eq_of_val_eq (by rw [hp1, h, rate]))
      refine (spec_ok _).2 ⟨_, rfl, r1.trans h1, by dsimp only; omega, fun l hl => ?_⟩
      rw [seg_succ, List.foldl_append, ← h3 l hl, List.foldl_cons, List.foldl_nil, feed, if_neg c', ← r2 l hl, ← hp1]
  · rintro it it' ⟨q, p⟩ e h
    simp only [tree.Sponges.hash_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem pad_spec (s : tree.Sponges) (p : Usize) (hp : p.val < 17) : tree.Sponges.hash_loop2 ⟨0#usize, 4#usize⟩ s p ⦃ r =>
    r.words = s.words ∧ ∀ l < 4, quad r.state.val l = xorByte (xorByte (quad s.state.val l) (8 * p.val) 4) 135 0x80 ⦄ := by
  unfold tree.Sponges.hash_loop2
  refine index_loop _ (fun k (q : tree.Sponges) => q.words = s.words ∧ ∀ m, W q.state.val m = if m % 4 < k then
    W s.state.val m ^^^ (if m / 4 = p.val then 4#64 else 0#64) ^^^ (if m / 4 = 16 then 128#64 <<< 56 else 0#64) else W s.state.val m) _ _ _ _ (by simp)
    ⟨rfl, fun m => by simp⟩ ?_ ?_
  · rintro l it it' q hl e ⟨h1, h2⟩
    have hl' : l.val < 4 := by simpa using hl
    have rate : tree.RATE.val = 17 := by unfold tree.RATE; rfl
    simp only [tree.Sponges.hash_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with get_W q.state.val j (by simp; omega) as ⟨v, hv⟩
    step with put_W q.state.val j (v ^^^ 4#u64) (by simp; omega) as ⟨a, ha⟩
    step as ⟨t, _, ht⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨k, hk⟩
    step with get_W a k (by simp; omega) as ⟨u, hu⟩
    step with put_W a k (u ^^^ t) (by simp; omega) as ⟨b, hb⟩
    refine ⟨_, rfl, h1, fun m => ?_⟩
    have e1 : U64.bv (u ^^^ t) = W a k.val ^^^ 128#64 <<< 56 := by rw [← hu]; exact congrArg (u.bv ^^^ ·) ht
    have e2 : U64.bv (v ^^^ 4#u64) = W s.state.val j.val ^^^ 4#64 := by rw [← (h2 j.val).trans (if_neg (by omega)), ← hv]; rfl
    have a' : ∀ m, m % 4 = l.val → W a m = W s.state.val m ^^^ (if m / 4 = p.val then 4#64 else 0#64) := fun m hm => by
      rw [ha]
      by_cases c : m = j.val
      · rw [if_pos c, if_pos (by omega), e2, c]
      · rw [if_neg c, if_neg (by omega), h2, if_neg (by omega)]; simp
    show W b m = _
    rw [hb]
    by_cases c : m = k.val
    · rw [if_pos c, e1, a' _ (by omega), if_pos (show m % 4 < l.val + 1 by omega), if_pos (show m / 4 = 16 by omega), c]
    · rw [if_neg c]
      by_cases d : m % 4 = l.val
      · rw [a' m d, if_pos (show m % 4 < l.val + 1 by omega), if_neg (show m / 4 ≠ 16 by omega)]; simp
      · rw [ha, if_neg (by omega), h2]
        exact if_congr (by omega) rfl rfl
  · rintro it it' q e ⟨h1, h2⟩
    simp only [tree.Sponges.hash_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨q, rfl, h1, fun l hl => quad_ext fun w hw => ?_⟩
    rw [h2, if_pos (by simp; omega), show (4 * w + l) / 4 = w by omega, ← lane_quad _ _ _ hw]
    simp only [xorByte, Round.lane_set, show 8 * p.val / 8 = p.val by omega, show 8 * p.val % 8 = 0 by omega]
    generalize quad s.state.val l = A
    have k4 : BitVec.ofNat 64 (4 : Fin 256) <<< (8 * 0) = 4#64 := by decide
    have k8 : BitVec.ofNat 64 (0x80 : Fin 256) <<< (8 * (135 % 8)) = 128#64 <<< 56 := by decide
    rw [k4, k8, show 135 / 8 = 16 from rfl]
    by_cases c : w = p.val <;> by_cases d : w = 16
    · rw [if_pos c, if_pos d, if_pos ⟨d.symm, hw⟩, if_pos ⟨c.symm.trans d, by omega⟩, ← c]
    · rw [if_pos c, if_neg d, if_neg (fun h => d h.1.symm), if_pos ⟨c.symm, hw⟩, ← c, BitVec.xor_zero]
    · rw [if_neg c, if_pos d, if_pos ⟨d.symm, hw⟩, if_neg (fun h => c (d.trans h.1.symm)), d, BitVec.xor_zero]
    · rw [if_neg c, if_neg d, if_neg (fun h => d h.1.symm), if_neg (fun h => c h.1.symm), BitVec.xor_zero, BitVec.xor_zero]

theorem out_spec (z : zeroize.Zeroizing Four) (n : Usize) (hn : n.val ≤ 8) (out : Slice U64) (ho : 4 * n.val ≤ out.length) :
    tree.Sponges.hash_loop3 ⟨0#usize, 4#usize⟩ z n out ⦃ r => r.length = out.length ∧ (∀ m, 4 * n.val ≤ m → V r.val m = V out.val m) ∧
      ∀ l < 4, ∀ w < n.val, V r.val (l * n.val + w) = lane (quad z.val l) w ⦄ := by
  unfold tree.Sponges.hash_loop3
  have top : out.length ≤ Usize.max := out.property
  refine index_loop _ (fun k (r : Slice U64) => r.length = out.length ∧ (∀ m, k * n.val ≤ m → V r.val m = V out.val m) ∧
    ∀ l < k, ∀ w < n.val, V r.val (l * n.val + w) = lane (quad z.val l) w) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, fun l h => by simp at h⟩ ?_ ?_
  · rintro l it it' q hl e ⟨h1, h2, h3⟩
    have hl' : l.val < 4 := by simpa using hl
    have b : l.val * n.val ≤ 3 * n.val := Nat.mul_le_mul_right _ (by omega)
    simp only [tree.Sponges.hash_loop3.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun (r : Slice U64) => r.length = out.length ∧ (∀ m, m < l.val * n.val ∨ l.val * n.val + n.val ≤ m → V r.val m = V q.val m) ∧
      ∀ w < n.val, V r.val (l.val * n.val + w) = lane (quad z.val l.val) w) ?_ fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ⟨r, rfl, r1, fun m hm => ?_, fun k hk w hw => ?_⟩
    · unfold tree.Sponges.hash_loop3_loop0
      refine index_loop _ (fun k (r : Slice U64) => r.length = out.length ∧ (∀ m, m < l.val * n.val ∨ l.val * n.val + k ≤ m → V r.val m = V q.val m) ∧
        ∀ w < k, V r.val (l.val * n.val + w) = lane (quad z.val l.val) w) _ _ _ _ (by simp) ⟨h1, fun _ _ => rfl, fun w h => by simp at h⟩ ?_ ?_
      · rintro w it it' r hw e ⟨r1, r2, r3⟩
        simp only [tree.Sponges.hash_loop3_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        step with get_W z.val j (by simp; omega) as ⟨v, hv⟩
        step as ⟨i4, h4⟩
        step as ⟨k, hk⟩
        step with put_V r k v (by omega) as ⟨b, b1, b2⟩
        refine ⟨_, rfl, b1.trans r1, fun m hm => ?_, fun u hu => ?_⟩
        · rw [b2, if_neg (by omega), r2 m (by omega)]
        · rw [b2]
          split_ifs with c
          · rw [hv, lane_quad _ _ _ (by omega), hj, hi, show u = w.val by omega]
          · exact r3 u (by omega)
      · rintro it it' r e h
        simp only [tree.Sponges.hash_loop3_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨r, rfl, h⟩
    · rw [Nat.succ_mul] at hm
      rw [r2 m (.inr hm), h2 m (by omega)]
    · by_cases c : k = l.val
      · rw [c, r3 w hw]
      · have : (k + 1) * n.val ≤ l.val * n.val := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        rw [r2 _ (.inl (by omega)), h3 k (by omega) w hw]
  · rintro it it' r e h
    simp only [tree.Sponges.hash_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h⟩

/-- Four strings of len words are hashed, each after the state start. -/
theorem hash_spec (s : tree.Sponges) (start : Std.Array U64 25#usize) (x : Slice U64) (len : Usize) (out : Slice U64) (hn : s.words.val ≤ 8)
    (hx : 4 * len.val ≤ x.length) (ho : 4 * s.words.val ≤ out.length) : tree.Sponges.hash s start x len out ⦃ s' r =>
      s'.words = s.words ∧ r.length = out.length ∧ (∀ m, 4 * s.words.val ≤ m → V r.val m = V out.val m) ∧ ∀ l < 4, ∀ w < s.words.val,
        V r.val (l * s.words.val + w) = lane (squeezed (st start) (seg x.val (l * len.val) len.val)) w ⦄ := by
  unfold tree.Sponges.hash
  refine spec_bind (load_spec s start) fun s1 ⟨a1, a2⟩ => ?_
  step with absorb_spec s1 x len hx as ⟨s2, p, b1, b2, b3⟩
  refine spec_bind (pad_spec s2 p b2) fun s3 ⟨c1, c2⟩ => ?_
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
  step with permute_spec s3.state.val s3.between.val as ⟨a, b, ha⟩
  have e : s3.words = s.words := c1.trans (b1.trans a1)
  refine spec_bind (out_spec ⟨a⟩ s3.words (e ▸ hn) out (e ▸ ho)) fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ?_
  rw [e] at r2 r3
  refine ⟨e, r1, r2, fun l hl w hw => ?_⟩
  rw [r3 l hl w hw, squeezed, ← a2 l hl, ← b3 l hl, close, ← c2 l hl]
  exact congrArg (lane · w) (ha l hl)

end Refine.GlazeJoined.Tree
