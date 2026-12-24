import Refine.Pingo.Proof.Seeds.Lanes
import Refine.Pingo.Proof.Seeds.Acc
/-! # One pass over the streams of all sets -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem nats_bang {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [nats]
theorem slice_array_eq {N : Usize} (a : Slice U8) (b : Std.Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) _ _
  · rename_i c
    have : a.val ≠ b.val := fun e => c (by rw [e])
    simp [this]
theorem first_spec (m : Slice U8) (hl : m.length < 2 ^ 16) : seeds.Seeds.sums_loop0 m 0#usize ⦃ r =>
    ∃ q, r.val = 8 * q ∧ 8 * q ≤ m.length ∧ ∀ e < 8 * q, (nats m.val)[e]! = 9 ⦄ := by
  unfold seeds.Seeds.sums_loop0
  have big := @usize_big
  refine loop.spec_decr_nat (fun x => m.length - x.val) (fun r => ∃ q, r.val = 8 * q ∧ 8 * q ≤ m.length ∧ ∀ e < 8 * q, (nats m.val)[e]! = 9)
    _ _ _ ?_ ⟨0, rfl, by simp, by simp⟩
  rintro x ⟨q, h1, h2, h3⟩
  unfold seeds.Seeds.sums_loop0.body
  step as ⟨i, hi⟩
  split
  · step as ⟨i2, hi2⟩
    step as ⟨s, hs, hs'⟩
    rw [slice_array_eq, bind_tc_ok]
    split
    · rename_i c
      step as ⟨y, hy⟩
      refine ⟨⟨q + 1, by omega, by scalar_tac, fun e he => ?_⟩, by scalar_tac⟩
      by_cases d : e < 8 * q
      · exact h3 e d
      · have c : s.val = List.replicate 8 seeds.EVEN := by simpa using c
        have e1 : e < m.val.length := by scalar_tac
        have : s.val[e - 8 * q]? = m.val[e]? := by
          rw [hs, List.slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop]; congr 1; omega
        rw [c, List.getElem?_replicate, if_pos (by omega), List.getElem?_eq_getElem e1, Option.some.injEq] at this
        rw [nats_bang _ _ e1, ← this]; simp [seeds.EVEN]
    · exact (spec_ok _).2 ⟨q, h1, h2, h3⟩
  · exact (spec_ok _).2 ⟨q, h1, h2, h3⟩

/-- v holds the sums of the pieces over the sets that p admits, times the factors c. -/
def Summed (v : List I128) (s : seeds.Seeds) (p : ℕ → Prop) (c : ℕ → ℤ) (st : ℕ → Masks.Stream) (m : List ℕ) (n : ℕ) : Prop :=
  v.length = extentOf m n ∧
  (∀ e < m.length, intAt (sumAt v) m e = ∑ i ∈ range s.sets.length with p i, c i * Masks.read (m[e]! + 43) (st i) (place m e)) ∧
  ∀ k < n, elAt (sumAt v) m k = ∑ i ∈ range s.sets.length with p i, c i * Masks.number (st i) (64 * span m k) 255
theorem Acc.summed {v : List I128} {s p bs c st m n} (h : Acc (sumAt v) bs c st m n) (hb : Batched s p bs) (hl : v.length = extentOf m n) :
    Summed v s p c st m n := ⟨hl, fun e he => (h.2.1 e he).trans (hb.2 _), fun k hk => (h.2.2 k hk).trans (hb.2 _)⟩

theorem even_loop (hx : Laws) (hw : Words64) (r : seeds.Room) (s : seeds.Sums) {f} (h : Ahead r.four f 0) (q : Usize)
    (hq : 8 * q.val ≤ s.limbs.length) : seeds.Seeds.sums_loop1_loop0 ⟨0#usize, q⟩ r s ⦃ r' s' =>
      r'.start = r.start ∧ r'.words = r.words ∧ Ahead r'.four f q.val ∧ s'.weighed = s.weighed ∧ s'.plain = s.plain ∧
      s'.limbs.length = s.limbs.length ∧ ∀ l < 4, ∀ e < 8 * q.val, limbs s'.limbs.val l e = Masks.read 52 (bitsOf (f l)) (136 * e) ⦄ := by
  unfold seeds.Seeds.sums_loop1_loop0
  refine index_loop _ (fun k (x : seeds.Room × seeds.Sums) => x.1.start = r.start ∧ x.1.words = r.words ∧ Ahead x.1.four f k ∧
    x.2.weighed = s.weighed ∧ x.2.plain = s.plain ∧ x.2.limbs.length = s.limbs.length ∧
    ∀ l < 4, ∀ e < 8 * k, limbs x.2.limbs.val l e = Masks.read 52 (bitsOf (f l)) (136 * e)) _ _ _ _ (by simp)
    ⟨rfl, rfl, h, rfl, rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨r1, s1⟩ hi e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [seeds.Seeds.sums_loop1_loop0.body, e, bind_tc_ok] at *
    step with next_spec hx h3 as ⟨w, y, w1, w2⟩
    have := s.limbs.property
    step as ⟨j, hj⟩
    have hb := Bits.of_words w1
    rw [show w.val.length = 17 by simp] at hb
    step with cut_even_spec hw s1 w hb j (by omega) as ⟨s2, c1, c2, c3, c4, c5⟩
    refine ⟨_, rfl, h1, h2, w2, c1.trans h4, c2.trans h5, c3.trans h6, fun l hl e he => ?_⟩
    by_cases c : e < 8 * i.val
    · rw [← h7 l hl e c, limbs, limbs, c4 e (by omega)]
    · have := c5 l hl (e - 8 * i.val) (by omega)
      rwa [read_shift, hj, show 8 * i.val + (e - 8 * i.val) = e by omega,
        show 64 * (17 * i.val) + 136 * (e - 8 * i.val) = 136 * e by omega] at this
  · rintro it it' ⟨r1, s1⟩ e h
    simp only [seeds.Seeds.sums_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem sums_spec (hx : Laws) (hw : Words64) (s : seeds.Seeds) (hs : Wf s) (plain : Bool) (o : U32) {t l} (ht : Named t l) (x m : Slice U8)
    (n : Usize) (hi : x.length ≤ 95) (hm : ∀ k ∈ m.val, k.val ≤ 63) (hl : m.length < 2 ^ 16) (hn : n.val < 2 ^ 16) :
    seeds.Seeds.sums s plain o t x m n ⦃ r =>
      let p i := setOf s i &&& o.val = 0
      let st i := bitsOf (flowOf s l (bytes x.val) i)
      Summed r.weighed.val s p (weightOf s) st (nats m.val) n.val ∧ (plain = true → Summed r.plain.val s p (fun _ => 1) st (nats m.val) n.val) ⦄ := by
  unfold seeds.Seeds.sums
  have big := hw.max
  step with first_spec m hl as ⟨q, u, u1, u2, u3⟩
  step as ⟨m1, hm1, hm1'⟩
  have e1 : nats m1.val = (nats m.val).drop (8 * q) := by rw [hm1, u1]; simp [nats]
  have l1 : m1.length = m.length - 8 * q := by simp [hm1, u1]
  have k1 : ∀ k ∈ m1.val, k.val ≤ 63 := fun k hk => hm k (List.mem_of_mem_drop (hm1 ▸ hk))
  step with extent_spec hw m1 n k1 (by omega) hn as ⟨w, c, hw1, hc⟩
  step with batches_spec s hs o as ⟨bs, hbs⟩
  have s1 := slot_le (nats m1.val) m1.length (by simp)
  have p1 := place_le (nats m1.val) (by simpa [nats] using k1) m1.length (by simp)
  have ub : u.val + c.val ≤ Usize.max := by omega
  step as ⟨N, hN⟩
  have eN : N.val = extentOf (nats m.val) n.val := by
    have := (split_at (nats m.val) (8 * q) m1.length).1
    rw [(prefix_even (by simpa using u2) u3 _ le_rfl).1, ← e1, show 8 * q + m1.length = (nats m.val).length by
      rw [nats_length, l1]; exact Nat.add_sub_cancel' u2] at this
    unfold extentOf; omega
  have wb : w.val < 2 ^ 40 := by rw [hw1, span, nats_length]; scalar_tac
  step with room_new_spec hw ht x hi w wb as ⟨r0, r1, r2⟩
  step with sums_new_spec N as ⟨z, z1, z2, z3, z4⟩
  unfold seeds.Seeds.sums_loop1
  refine index_loop _ (fun k (y : Bool × seeds.Room × seeds.Sums) => y.1 = plain ∧ Starts y.2.1.start l (bytes x.val) ∧
    y.2.1.words.length = 17 * ((w.val + 16) / 17) + 1 ∧ y.2.2.weighed.length = N.val ∧ y.2.2.plain.length = N.val ∧ y.2.2.limbs.length = N.val ∧
    Acc (sumAt y.2.2.weighed.val) (bs.val.take k) (weightOf s) (fun i => bitsOf (flowOf s l (bytes x.val) i)) (nats m.val) n.val ∧
    (plain = true → Acc (sumAt y.2.2.plain.val) (bs.val.take k) (fun _ => 1) (fun i => bitsOf (flowOf s l (bytes x.val) i)) (nats m.val) n.val))
    _ _ _ _ (by simp) ⟨rfl, r1, r2, z1, z2, z3, Acc.nil fun a => (z4 a).1, fun _ => Acc.nil fun a => (z4 a).2⟩ ?_ ?_
  · rintro i it it' ⟨pl, r, a⟩ hi e ⟨rfl, h2, h3, h4, h5, h6, h7, h8⟩
    have hi : i.val < bs.val.length := by simpa using hi
    simp only [seeds.Seeds.sums_loop1.body, e, bind_tc_ok] at *
    step as ⟨b, hb⟩
    have fb : Fine s b := hbs.1 b (hb ▸ List.getElem_mem hi)
    have tk : bs.val.take (i.val + 1) = bs.val.take i.val ++ [b] := by rw [hb, List.take_succ_eq_append_getElem hi]
    step with start_spec hx s hs b fb r h2 as ⟨ra, a1, a2, a3⟩
    step as ⟨q', hq'⟩
    have eq : q'.val = q := by omega
    step with even_loop hx hw ra a a3 q' (by omega) as ⟨rb, sb, b1, b2, b3, b4, b5, b6, b7⟩
    step with fill_spec hx rb b3 (c := (w.val + 16) / 17) (by rw [b2, a2, h3]) as ⟨rc, c1, c2, c3⟩
    step as ⟨m2, hm2, _⟩
    obtain rfl : m2 = m1 := Slice.ext _ _ (hm2.trans hm1.symm)
    have len : rc.words.length = 17 * ((w.val + 16) / 17) + 1 := by rw [c2, b2, a2, h3]
    step with cut_spec hw sb (alloc.vec.Vec.deref rc.words) (by simpa using c3) (by rw [Slice.length, deref_val]; exact (Nat.lt_succ_self _).trans_eq len.symm) m2 n u k1 (by omega) hn (by omega) (by omega)
      as ⟨sc, d1, d2, d3, d4, d5⟩
    have cuts : ∀ l' < 4, Cuts (limbs sc.limbs.val l') (bitsOf (flowOf s l (bytes x.val) (idx b l'))) (nats m.val) n.val := fun l' hl' => by
      refine Cuts.join (q := q) (by simpa using u2) u3 (fun e he => ?_) ?_
      · rw [← b7 l' hl' e (by omega), limbs, limbs, d4 e (by omega)]
      · have := d5 l' hl'
        rwa [e1, u1, eq] at this
    step as ⟨b', hb'⟩
    obtain rfl : b' = b := hb'.trans hb.symm
    have wl := hbs.weight_le hs (i.val + 1)
    rw [tk, across_snoc, ← sum_congr rfl fun l hl => fb.abs l (mem_range.1 hl)] at wl
    step with weigh_spec sc 0#usize N b'.weights (by simp) (by rw [d1, b4]; omega) (by omega) (fun j _ _ => by
      have := h7.1 j
      rw [d1, b4]; simp only [wt] at wl; omega) as ⟨sd, g1, g2, g3, g4⟩
    have acc : Acc (sumAt sd.weighed.val) (bs.val.take (i.val + 1)) (weightOf s) (fun i => bitsOf (flowOf s l (bytes x.val) i)) (nats m.val) n.val := by
      rw [tk]
      refine h7.snoc (limbs sc.limbs.val) (limbs_abs _) cuts fb.pos fun j => ?_
      rw [g4, d1, b4, ← eN]
      simp only [Nat.zero_le, true_and]
      exact congrArg _ (ite_congr rfl (fun _ => sum_congr rfl fun l hl => by rw [← fb.wt l (mem_range.1 hl), wt]) fun _ => rfl)
    have st : Starts rc.start l (bytes x.val) := by rw [c1, b1, a1]; exact h2
    split
    · rename_i hp
      step as ⟨b9, hb9⟩
      obtain rfl : b9 = b' := hb9.trans hb.symm
      have cl := hbs.count_le hs i.val
      step with add_lanes_spec sd 0#usize N b9.live (by simp) (by rw [g1, d2, b5]; omega) (by rw [g2]; omega)
        (fun l hl => by rcases (fb l hl).2 with e | e; exacts [.inl e.1, .inr e.1]) (fun j _ _ => by
        have := ((h8 hp).1 j).trans (mul_le_mul_of_nonneg_left cl (by norm_num))
        rw [g1, d2, b5]; omega) as ⟨se, f1, f2, f3, f4⟩
      refine ⟨_, rfl, hp.symm, st, len, by rw [f1, g3, d1, b4, h4], by rw [f3, g1, d2, b5, h5], by rw [f2, g2, d3, b6, h6], f1 ▸ acc, fun _ => ?_⟩
      rw [tk]
      refine (h8 hp).snoc (limbs sc.limbs.val) (limbs_abs _) cuts fb.pos fun j => ?_
      rw [f4, g1, d2, b5, g2, ← eN]
      simp [live]
    · rename_i hp
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hp, st, len, by rw [g3, d1, b4, h4], by rw [g1, d2, b5, h5], by rw [g2, d3, b6, h6], acc,
        fun c => absurd c hp⟩
  · rintro it it' ⟨pl, r, a⟩ e ⟨-, -, -, h4, h5, -, h7, h8⟩
    simp only [seeds.Seeds.sums_loop1.body, e, bind_tc_ok] at *
    rw [List.take_of_length_le (by simp)] at h7 h8
    exact (spec_ok _).2 ⟨_, rfl, h7.summed hbs (h4.trans eN), fun c => (h8 c).summed hbs (h5.trans eN)⟩

end Sd
end Refine.Pingo
