import Refine.SeedEngine.Proof.Dot.PickSpread
/-! # Picks -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- The point whose planes a byte holds. -/
def held (m n : ℕ) (b : U8) : K := ∑ c ∈ range n, bitK (b.val.testBit c) * zeta m ^ c
theorem held_zero (m n : ℕ) : held m n 0#u8 = 0 := by simp [held]
theorem planes_getD {m n c l x} (h : Planes m n c l x) {i : ℕ} (hi : i < 64 * ((c + 63) / 64)) : pt m n ((c + 63) / 64) l i = x.getD i 0 := by
  by_cases a : i < c
  · rw [h.eq]; simp [List.getD_eq_getElem?_getD, a]
  · rw [List.getD_eq_default _ _ (by rw [h.length]; omega)]
    exact sum_eq_zero fun e he => by rw [h.2.1 e (mem_range.1 he) i (by omega) hi]; simp

section
variable {P : Plan} {of : Slice store.Data} {wires : Slice Wire} {planes : Usize} {m : ℕ} {x : ℕ → List K}
/-- The lanes of the first k wires. -/
def joint (wires : Slice Wire) (x : ℕ → List K) (k : ℕ) : List K := (wires.val.take k).flatMap fun a => x a.val
theorem joint_succ {k : ℕ} (h : k < wires.val.length) : joint wires x (k + 1) = joint wires x k ++ x wires.val[k].val := by
  rw [joint, joint, List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_singleton]
theorem joint_all : joint wires x wires.val.length = wires.val.flatMap fun a => x a.val := by simp [joint]
theorem joint_le (k : ℕ) : (joint wires x k).length ≤ (wires.val.flatMap fun a => x a.val).length := by
  conv_rhs => rw [← List.take_append_drop k wires.val, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _
/-- Each wire is there. -/
def Ready (P : Plan) (of : Slice store.Data) (wires : Slice Wire) (planes m : ℕ) (x : ℕ → List K) : Prop :=
  ∀ a ∈ wires.val, a.val < P.nodes.val.length ∧ ∃ l, of.val[a.val]? = some (.Words l) ∧ Planes m planes (node P a.val).count.val l.val (x a.val)

theorem total_spec (W : Words64) (hc : (wires.val.flatMap fun a => x a.val).length < cap) (h : Ready P of wires planes.val m x) :
    pick.lanes_loop0 ⟨0#usize, wires.len⟩ P wires 0#usize ⦃ r => r.1 = P ∧ r.2.val = (wires.val.flatMap fun a => x a.val).length ⦄ := by
  have big := umax W
  rw [cap_eq] at hc
  unfold pick.lanes_loop0
  refine index_loop _ (fun k (t : Usize) => t.val = (joint wires x k).length) _ _ _ _ (by simp) (by simp [joint]) ?_ ?_
  · rintro k it it' t hk e I
    have hk : k.val < wires.val.length := by simpa using hk
    simp only [pick.lanes_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    obtain ⟨h1, l, -, pl⟩ := h a (ha ▸ List.getElem_mem hk)
    refine spec_bind (node_at a h1) fun n hn => ?_
    have := joint_le (wires := wires) (x := x) (k.val + 1)
    rw [joint_succ hk, List.length_append, ← ha, pl.length, ← hn] at this
    step as ⟨t', ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [joint_succ hk, List.length_append, ← ha, pl.length, ← hn, ht, I]
  · rintro it it' t e I
    simp only [pick.lanes_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, rfl, by rw [← joint_all]; simpa using I⟩

theorem pickJoin_spec (W : Words64) (h1 : 1 ≤ planes.val) (h8 : planes.val ≤ 8) (hc : (wires.val.flatMap fun a => x a.val).length < cap)
    (h : Ready P of wires planes.val m x) (b : alloc.vec.Vec U8)
    (hb : b.val = List.replicate ((wires.val.flatMap fun a => x a.val).length + 64) 0#u8) :
    pick.lanes_loop1 ⟨0#usize, wires.len⟩ P of wires planes b 0#usize ⦃ r => r.val.length = b.val.length ∧
      ∀ p, held m planes.val r.val[p]! = (wires.val.flatMap fun a => x a.val).getD p 0 ⦄ := by
  have big := umax W
  rw [cap_eq] at hc
  have lb : b.val.length = (wires.val.flatMap fun a => x a.val).length + 64 := by rw [hb, List.length_replicate]
  unfold pick.lanes_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Usize) => s.1.val.length = b.val.length ∧ s.2.val = (joint wires x k).length ∧
    ∀ p, held m planes.val s.1.val[p]! = (joint wires x k).getD p 0) _ _ _ _ (by simp) ⟨rfl, by simp [joint], fun p => ?_⟩ ?_ ?_
  · have : b.val[p]! = 0#u8 := by
      rw [hb, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    dsimp only
    rw [this, held_zero]; simp [joint]
  · rintro k it it' ⟨s, t⟩ hk e ⟨l0, l1, I⟩
    dsimp only at l0 l1 I
    have hk : k.val < wires.val.length := by simpa using hk
    simp only [pick.lanes_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    obtain ⟨g1, l, g2, pl⟩ := h a (ha ▸ List.getElem_mem hk)
    obtain ⟨g3, g2⟩ := List.getElem?_eq_some_iff.1 g2
    step as ⟨d, hd⟩
    rw [hd, g2]
    simp only [store.Data.words, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have le := joint_le (wires := wires) (x := x) (k.val + 1)
    rw [joint_succ hk, List.length_append, ← ha, pl.length] at le
    have ls : s.slice.val.length = b.val.length := l0
    refine spec_bind (spread_spec _ planes _ t (((node P a.val).count.val + 63) / 64) h1 h8 (by simpa using pl.1) (by omega)) fun r ⟨r0, r1, r2⟩ => ?_
    step as ⟨a', ha'⟩
    obtain rfl : a' = a := ha'.trans ha.symm
    refine spec_bind (node_at a' g1) fun n hn => ?_
    subst hn
    step as ⟨t', ht⟩
    refine ⟨_, rfl, r0.trans ls, by rw [joint_succ hk, List.length_append, ← ha, pl.length, ht, l1], fun p => ?_⟩
    show held m planes.val r.val[p]! = _
    rw [joint_succ hk, ← ha]
    by_cases c : p < t.val
    · rw [r2 p (.inl c), List.getD_append _ _ _ _ (by omega)]; exact I p
    rw [List.getD_append_right _ _ _ _ (by omega), ← l1]
    by_cases c' : t.val + 64 * (((node P a'.val).count.val + 63) / 64) ≤ p
    · rw [r2 p (.inr c'), List.getD_eq_default _ _ (by rw [pl.length]; omega)]
      exact (I p).trans (List.getD_eq_default _ _ (by omega))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      rw [Nat.add_sub_cancel_left, ← planes_getD pl (by omega), held, pt]
      refine sum_congr rfl fun c hc => ?_
      have := mem_range.1 hc
      rw [r1 i (by omega) c (by omega)]; simp [this]
  · rintro it it' ⟨s, t⟩ e ⟨l0, -, I⟩
    simp only [pick.lanes_loop1.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, l0, by rw [← joint_all]; simpa using I⟩
end

theorem pickRun_spec (W : Words64) (total : Usize) (source : Slice U8) (these : Slice U32) (hs : total.val < source.val.length)
    (ht : these.val.length ≤ 64) : pick.lanes_loop2_loop0 ⟨0#usize, these.len⟩ total source (Array.repeat 64#usize 0#u8) these ⦃ r =>
      ∀ l < 64, r.val[l]! = if l < these.val.length then source.val[min (these.val[l]!).val total.val]! else 0#u8 ⦄ := by
  have big := umax W
  unfold pick.lanes_loop2_loop0
  refine spec_mono (fill_loop _ (fun l v => v = source.val[min (these.val[l]!).val total.val]!) _ _ _ (by simp) (by simpa using ht) ?_ ?_) ?_
  · rintro l it it' x - hl e - -
    have hl : l.val < these.val.length := by simpa using hl
    simp only [pick.lanes_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨i1, h1⟩
    have h1 : i1.val = u.val := by scalar_tac
    have g : (these.val[l.val]!).val = u.val := by rw [hu, getElem!_pos these.val _ hl]
    have pick : (if i1 < total then do
          let i2 ← Slice.index_usize these l
          ok (UScalar.cast .Usize i2) else ok total : Result Usize) ⦃ j => j.val = min u.val total.val ⦄ := by
      split
      · step as ⟨u', hu'⟩
        rw [hu', ← hu]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    refine spec_bind pick fun j hj => ?_
    step as ⟨y, hy⟩
    step as ⟨a, ha⟩
    rw [ha, hy, g, ← hj, getElem!_pos source.val _ (by omega)]
  · rintro it it' x e
    simp [pick.lanes_loop2_loop0.body, e]
  · rintro r ⟨p, q⟩ l hl
    split
    · exact p l (by simp) (by simpa)
    · rw [q l (.inr (by simp; omega)), Array.repeat_val, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate]

theorem pickWords_spec (run : Array U8 64#usize) (v : Array U64 8#usize) : pick.lanes_loop2_loop1 ⟨0#usize, 8#usize⟩ run v ⦃ r =>
    ∀ k < 8, ∀ i < 64, tb r k i = (run.val[8 * k + i % 8]!).val.testBit (i / 8) ⦄ := by
  unfold pick.lanes_loop2_loop1
  refine spec_mono (fill_loop _ (fun k (u : U64) => ∀ i < 64, u.val.testBit i = (run.val[8 * k + i % 8]!).val.testBit (i / 8))
    _ _ _ (by simp) (by simp) ?_ ?_) fun r h k hk => h.1 k (by simp) hk
  · rintro k it it' x - hk e - -
    have hk : k.val < 8 := hk
    simp only [pick.lanes_loop2_loop1.body, e, lift, bind_tc_ok]
    refine spec_bind (word_bit _ k (by simp; omega)) fun u hu => ?_
    refine spec_bind (turn_spec u) fun t ht => ?_
    step as ⟨a, ha⟩
    refine ⟨t, fun i hi => ?_, by rw [ha]⟩
    rw [ht i hi, hu _ (by omega), show (8 * (i % 8) + i / 8) / 8 = i % 8 by omega, show (8 * (i % 8) + i / 8) % 8 = i / 8 by omega]
    simp
  · rintro it it' x e
    simp [pick.lanes_loop2_loop1.body, e]

theorem put_spec (m words w : Usize) (out : alloc.vec.Vec U64) (v : Array U64 8#usize) (h8 : m.val ≤ 8)
    (ho : out.val.length = m.val * words.val) (hw : w.val < words.val) :
    pick.lanes_loop2_loop2 ⟨0#usize, m⟩ words out v w ⦃ r => r.val.length = out.val.length ∧
      (∀ c < m.val, r.val[c * words.val + w.val]! = v.val[c]!) ∧ ∀ p, p % words.val ≠ w.val → r.val[p]! = out.val[p]! ⦄ := by
  unfold pick.lanes_loop2_loop2
  have big : m.val * words.val ≤ Usize.max := ho ▸ out.property
  have md : ∀ c, (c * words.val + w.val) % words.val = w.val := fun c => by rw [Nat.mul_add_mod_of_lt hw]
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = out.val.length ∧
      (∀ c < k, r.val[c * words.val + w.val]! = v.val[c]!) ∧ ∀ p, p % words.val ≠ w.val → r.val[p]! = out.val[p]!)
    _ _ _ out (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro c it it' s hc e ⟨l, p, q⟩
    have := plane_le (w := words.val) hc
    have lv : v.val.length = 8 := by simp
    simp only [pick.lanes_loop2_loop2.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨y, back, hy, hb⟩
    have hs : (back u).val = s.val.set i2.val u := by rw [hb]; simp
    refine ⟨_, rfl, by rw [hs, List.length_set, l], fun j hj => ?_, fun j hj => ?_⟩
    · rw [hs]
      by_cases a : j = c.val
      · subst a
        rw [← h1, ← h2, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hu, getElem!_pos v.val _ (by omega)]
      · have := plane_le (w := words.val) (show j < c.val by omega)
        rw [← p j (by omega)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show i2.val ≠ j * words.val + w.val by omega)]
    · rw [hs, ← q j hj]
      have : i2.val ≠ j := fun e => hj (by rw [← e, h2, h1, md])
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne this]
  · rintro it it' s e h
    simp only [pick.lanes_loop2_loop2.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

/-- The byte of lane l. -/
def picked (list : List U32) (source : List U8) (total l : ℕ) : U8 :=
  if l < list.length then source[min (list[l]!).val total]! else 0#u8
theorem all_spec (W : Words64) (list : Slice U32) (m total words : Usize) (source : Slice U8) (out : alloc.vec.Vec U64) (run v)
    (h8 : m.val ≤ 8) (hl : list.val.length < cap) (hw : words.val = (list.val.length + 63) / 64) (hs : total.val < source.val.length)
    (ho : out.val.length = m.val * words.val) :
    pick.lanes_loop2 ⟨0#usize, words⟩ list m total words source out run v ⦃ r => r.1.val.length = out.val.length ∧
      ∀ c < m.val, ∀ l < 64 * words.val, bit r.1.val (64 * (c * words.val) + l) = (picked list.val source.val total.val l).val.testBit c ⦄ := by
  have big := umax W
  rw [cap_eq] at hl
  unfold pick.lanes_loop2
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Array U8 64#usize × Array U64 8#usize) => s.1.val.length = out.val.length ∧
      ∀ c < m.val, ∀ l < 64 * k, bit s.1.val (64 * (c * words.val) + l) = (picked list.val source.val total.val l).val.testBit c)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro w it it' ⟨o, r0, v0⟩ hk e ⟨l, I⟩
    dsimp only at l I
    have ll : list.len.val = list.val.length := by simp
    simp only [pick.lanes_loop2.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have stop : (if list.len < i3 then ok list.len else do
        let i5 ← w + 1#usize
        64#usize * i5 : Result Usize) ⦃ j => j.val = min list.val.length (64 * (w.val + 1)) ⦄ := by
      split
      · simp only [spec_ok]; scalar_tac
      · step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        scalar_tac
    refine spec_bind stop fun j hj => ?_
    step as ⟨these, g1, g2⟩
    have lt : these.val.length = j.val - i.val := g2
    refine spec_bind (pickRun_spec W total source these hs (by omega)) fun r3 hr => ?_
    refine spec_bind (pickWords_spec r3 v0) fun v1 hv1 => ?_
    refine spec_bind (turn_bytes_spec v1) fun v2 hv2 => ?_
    refine spec_bind (put_spec m words w o v2 h8 (l.trans ho) hk) fun o1 ⟨p0, p1, p2⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, rfl, p0.trans l, fun c hc n hn => ?_⟩
    dsimp only
    have dv : (64 * (c * words.val) + n) / 64 = c * words.val + n / 64 := by omega
    by_cases a : n < 64 * w.val
    · rw [← I c hc n a, bit_eq, bit_eq, p2 _ (by rw [dv, Nat.mul_add_mod_of_lt (by omega)]; omega)]
    · rw [bit_eq, dv, show n / 64 = w.val by omega, p1 c hc, show (64 * (c * words.val) + n) % 64 = n % 64 by omega]
      have := hv2 c (by omega) (n % 64) (by omega)
      rw [hv1 _ (by omega) _ (by omega), show 8 * (n % 64 / 8) + (8 * c + n % 64 % 8) % 8 = n % 64 by omega,
        show (8 * c + n % 64 % 8) / 8 = c by omega, hr _ (by omega)] at this
      rw [tb] at this
      rw [this, picked]
      by_cases b : n < list.val.length
      · rw [if_pos b, if_pos (by omega), g1, List.getElem!_slice _ _ _ _ (by omega), show i.val + n % 64 = n by omega]
      · rw [if_neg b, if_neg (by omega)]
  · rintro it it' ⟨o, r0, v0⟩ e h
    simp only [pick.lanes_loop2.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h⟩

theorem picksLanes_holds : PicksLanes := by
  intro W P of wires list planes m x h1 h8 hl hc h
  have big := umax W
  have hc' := hc
  have hl' := hl
  rw [cap_eq] at hc' hl'
  unfold pick.lanes
  refine spec_bind (total_spec W hc h) ?_
  rintro ⟨_, total⟩ ⟨rfl, ht⟩
  dsimp only at ht ⊢
  step as ⟨i1, e1⟩
  refine spec_bind (fromElem_spec _ _ rfl i1) fun b hb => ?_
  step as ⟨words, hw⟩
  have hw : words.val = (list.val.length + 63) / 64 := by scalar_tac
  refine spec_bind (pickJoin_spec W h1 h8 hc h b (by rw [hb, e1, ht])) fun b1 ⟨l1, hb1⟩ => ?_
  have lb : b1.val.length = total.val + 64 := by rw [l1, hb, List.length_replicate, e1]
  step as ⟨i4, e4⟩
  step as ⟨source, g1, g2⟩
  have ls : source.val.length = i4.val := g2
  have := Nat.mul_le_mul_right words.val h8
  step as ⟨i5, e5⟩
  refine spec_bind (fromElem_spec _ _ rfl i5) fun out ho => ?_
  have lo : out.val.length = planes.val * words.val := by rw [ho, List.length_replicate, e5]
  refine spec_bind (all_spec W list planes total words source out _ _ h8 hl hw (by omega) lo) ?_
  rintro ⟨r, run, v⟩ ⟨r0, r1⟩
  dsimp only at r0 r1 ⊢
  obtain ⟨y, hy⟩ := Refine.Mldsa.each_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) b1.val
  obtain ⟨z, hz⟩ := Refine.Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) run
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hy, bind_tc_ok]
  refine spec_bind (show _ ⦃ _ => True ⦄ from hz ▸ (spec_ok _).2 trivial) fun _ _ => ?_
  refine spec_bind (Refine.Mldsa.zeroize_u64_spec v) fun _ _ => (spec_ok _).2 ?_
  rw [hw] at r1 lo
  refine ⟨r0.trans lo, fun c hc i a b => ?_, List.ext_getElem (by simp) fun i a b => ?_⟩
  · rw [r1 c hc i b, picked, if_neg (by omega)]; simp
  · have hi : i < list.val.length := by simpa using a
    rw [List.getElem_map, List.getElem_map, List.getElem_range,
      sum_congr rfl fun c hc => by rw [r1 c (mem_range.1 hc) i (by omega)]]
    show _ = held m planes.val _
    rw [picked, if_pos hi, getElem!_pos list.val _ hi, g1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add, hb1]
    by_cases d : list.val[i].val < total.val
    · rw [min_eq_left d.le]
    · rw [min_eq_right (not_lt.1 d), List.getD_eq_default _ _ (ht.symm.le.trans (not_lt.1 d)), List.getD_eq_default _ _ ht.symm.le]

end Refine.SeedEngine.Batch.Proof.Dots
