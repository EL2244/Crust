import Refine.Yedoma.Proof.Deal.Turn
import Refine.Mldsa.Proof.Wipe
/-! # Planes of bits from values, and values from planes -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open Refine.SeedEngine (bit)
open Refine.SeedEngine.Proof (bit_eq)

theorem sum_bits (f : ℕ → Bool) (n : ℕ) : (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ i) < 2 ^ n ∧
    ∀ j, (∑ i ∈ Finset.range n, (f i).toNat * 2 ^ i).testBit j = (decide (j < n) && f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine ⟨by have := ih.1; cases f n <;> simp [pow_succ] <;> omega, fun j => ?_⟩
    rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ ih.1, ih.2]
    rcases lt_trichotomy j n with h | rfl | h
    · simp [h, h.le]
    · cases f j <;> simp
    · have : ¬ j < n + 1 := by omega
      have e : j - n = (j - n - 1) + 1 := by omega
      rw [if_neg (by omega), e]
      cases f n <;> simp [this, Nat.testBit_succ]
@[simp] theorem packed_length (n : ℕ) (f : ℕ → Bool) : (packed n f).length = n := by simp [packed]
theorem packed_bit {n w : ℕ} (f : ℕ → Bool) (h : w < n) {j : ℕ} (hj : j < 64) : ((packed n f)[w]!).val.testBit j = f (64 * w + j) := by
  have := sum_bits (fun i => f (64 * w + i)) 64
  rw [getElem!_pos _ _ (by simpa using h)]
  simp only [packed, List.getElem_map, List.getElem_range]
  show (BitVec.ofNat 64 _).toNat.testBit j = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this.1, this.2]; simp [hj]
/-- The bits of packed words. -/
theorem bit_packed (n : ℕ) (f : ℕ → Bool) (i : ℕ) : bit (packed n f) i = (decide (i < 64 * n) && f i) := by
  rw [bit_eq]
  by_cases h : i / 64 < n
  · rw [packed_bit f h (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]; simp; omega
  · rw [getElem!_neg _ _ (by simpa using h)]
    have : ¬ i < 64 * n := by omega
    simp [this, default]
theorem word_ext {a b : U64} (h : ∀ j < 64, a.val.testBit j = b.val.testBit j) : a = b := by
  refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases c : j < 64
  · exact h j c
  · have k : ∀ x : U64, x.val.testBit j = false := fun x =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))
    rw [k, k]

theorem square_spec (v : Slice U32) (w : Usize) (x : Square) (hv : v.val.length < lanes) (hw : 64 * w.val ≤ v.val.length) :
    deal.square v w x ⦃ r => ∀ b < 32, ∀ j < 64, at' r (b, j) = ((nats v.val).getD (64 * w.val + j) 0).testBit b ⦄ := by
  unfold deal.square
  have big := usize_big
  have hl : lanes = 2 ^ 24 := rfl
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  have : ∃ e : Usize, e.val = min v.val.length (64 * w.val + 64) ∧ (if v.len < c then ok v.len else do
      let i3 ← w + 1#usize
      64#usize * i3) = ok e := by
    split
    · exact ⟨_, by scalar_tac, rfl⟩
    · obtain ⟨z, e, hz⟩ := spec_imp_exists (show (do let i3 ← w + 1#usize; 64#usize * i3) ⦃ z => z.val = 64 * w.val + 64 ⦄ by
        step as ⟨p, hp⟩; step as ⟨z, hz⟩; omega)
      exact ⟨z, by scalar_tac, e⟩
  obtain ⟨e, he, run⟩ := this
  simp only [run, bind_tc_ok]
  step as ⟨s, hs⟩
  have loop : deal.square_loop ⟨s, e⟩ v (Array.repeat 32#usize 0#u64) ⦃ y => ∀ r < 32, ∀ c < 64,
      at' y (r, c) = ((nats v.val).getD (s.val + r + c / 32 * 32) 0).testBit (c % 32) ⦄ := by
    unfold deal.square_loop
    refine index_loop _ (fun k y => s.val ≤ k ∧ ∀ r < 32, ∀ c < 64, at' y (r, c) =
      (decide (s.val + r + c / 32 * 32 < k) && ((nats v.val).getD (s.val + r + c / 32 * 32) 0).testBit (c % 32))) _ s e _ (by omega)
      ⟨le_rfl, fun r hr c hc => ?_⟩ ?_ ?_
    · have : ¬ s.val + r + c / 32 * 32 < s.val := by omega
      simp only [at', this, Array.repeat_val]
      rw [getElem!_pos _ r (by simpa using hr), List.getElem_replicate]; simp
    · rintro i it it' y h2 e' ⟨h1, hy⟩
      simp only [deal.square_loop.body, e', bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨u', hu'⟩
      step as ⟨k, hk⟩
      have ek : k.val = (i.val - s.val) / 32 * 32 := by
        have : ∀ d < 64, ∀ m, (64 * m + d) &&& 32 = d / 32 * 32 := fun d hd m => by
          have h := Nat.and_two_pow (64 * m + d) 5
          rw [show (32 : ℕ) = 2 ^ 5 from rfl, h, Nat.testBit_eq_decide_div_mod_eq]
          by_cases c : d < 32
          · have : (64 * m + d) / 2 ^ 5 % 2 = 0 := by omega
            rw [this]; simp; omega
          · have : (64 * m + d) / 2 ^ 5 % 2 = 1 := by omega
            rw [this]; simp; omega
        rw [hk, UScalar.val_and, ← this (i.val - s.val) (by omega) w.val, show 64 * w.val + (i.val - s.val) = i.val by omega]; rfl
      step as ⟨t, ht⟩
      step as ⟨p, hp⟩
      step as ⟨o, ho⟩
      step as ⟨n, hn⟩
      step as ⟨z, hz⟩
      refine ⟨z, rfl, by omega, fun r hr c hc => ?_⟩
      have len : y.val.length = 32 := by simp
      by_cases c1 : r = p.val
      · have e1 : z.val[r]! = n := by rw [hz, c1]; simp only [Array.set_val_eq]; simp_lists
        have e2 : o = y.val[r]! := by rw [ho, c1]; simp_lists
        have old := hy r hr c hc
        rw [at'] at old
        rw [at', e1, hn, UScalar.val_or, Nat.testBit_or, SeedEngine.Proof.Copy.shl_bit ht c hc, e2, old]
        have eu : u'.val = (nats v.val).getD i.val 0 := by
          rw [hu', UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_trans u.hBounds (by norm_num)), hu]
          simp [nats, List.getD_eq_getElem?_getD, show i.val < v.val.length by omega]
        have small : ∀ j, 32 ≤ j → u'.val.testBit j = false := fun j hj => Nat.testBit_lt_two_pow (by
          rw [hu', UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_trans u.hBounds (by norm_num))]
          exact lt_of_lt_of_le u.hBounds (Nat.pow_le_pow_right (by norm_num) hj))
        by_cases c2 : s.val + r + c / 32 * 32 = i.val
        · have : k.val ≤ c ∧ c - k.val = c % 32 := by omega
          simp [c2, this.1, this.2, eu]
        · have : (decide (k.val ≤ c) && u'.val.testBit (c - k.val)) = false := by
            by_cases c3 : k.val ≤ c
            · rw [small _ (by omega)]; simp
            · simp [c3]
          rw [this, Bool.or_false]
          congr 1; simp only [decide_eq_decide]; omega
      · have e1 : z.val[r]! = y.val[r]! := by rw [hz]; simp only [Array.set_val_eq]; simp_lists
        rw [at', e1]
        refine (hy r hr c hc).trans ?_
        congr 1; simp only [decide_eq_decide]; omega
    · rintro it it' y e' ⟨-, hy⟩
      simp only [deal.square_loop.body, e', bind_tc_ok]
      refine (spec_ok _).2 ⟨y, rfl, fun r hr c hc => (hy r hr c hc).trans ?_⟩
      by_cases c1 : s.val + r + c / 32 * 32 < e.val
      · simp [c1]
      · rw [List.getD_eq_default _ _ (by simp; omega)]; simp
  step with loop as ⟨y, hy⟩
  refine spec_mono (transpose_spec y) fun r hr b hb j hj => ?_
  rw [hr b hb j hj, hy _ (by omega) _ (by omega)]
  congr 2 <;> omega

theorem planes_spec (v : Slice U32) (n : Usize) (hv : v.val.length < lanes) (hn : n.val ≤ 32) :
    deal.planes v n ⦃ r => columnsOf r.val = (List.range n.val).map (plane (nats v.val)) ⦄ := by
  unfold deal.planes
  step as ⟨m, hm⟩
  have em : m.val = upto (nats v.val).length 64 := by simp [hm, upto]
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 m rfl as ⟨z, hz, hz'⟩
  have cl : (core.clone.CloneallocvecVec core.clone.CloneU64).clone z = ok z := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := z.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  step with alloc.vec.from_elem_spec _ z n cl as ⟨out, ho, ho'⟩
  let P (k : ℕ) (o : alloc.vec.Vec (alloc.vec.Vec U64)) (c : ℕ) : Prop := o.val.length = n.val ∧ ∀ b < n.val, (o.val[b]!).val.length = m.val ∧
    ∀ w, w < k ∨ w = k ∧ b < c → (o.val[b]!).val[w]! = (plane (nats v.val) b)[w]!
  have loop : deal.planes_loop0 ⟨0#usize, m⟩ v n (Array.repeat 32#usize 0#u64) out ⦃ x o => P m.val o 0 ⦄ := by
    unfold deal.planes_loop0
    refine index_loop _ (fun k (s : Square × _) => P k s.2 0) _ 0#usize m _ (by simp) ⟨by simp [ho], fun b hb => ⟨?_, by simp⟩⟩ ?_ ?_
    · rw [ho, getElem!_pos _ _ (by simpa using hb)]; simp [hz]
    · rintro w it it' ⟨x, o⟩ hw e h
      simp only [deal.planes_loop0.body, e, bind_tc_ok]
      step with square_spec v w x hv (by simp only [upto, nats_length] at em; omega) as ⟨y, hy⟩
      have inner : deal.planes_loop0_loop0 ⟨0#usize, n⟩ y o w ⦃ o' => P (w.val + 1) o' 0 ⦄ := by
        unfold deal.planes_loop0_loop0
        refine index_loop _ (fun c o' => P w.val o' c) _ 0#usize n o (by simp) h ?_ ?_
        · rintro b it it' o hb e ⟨h1, h2⟩
          simp only [deal.planes_loop0_loop0.body, e, bind_tc_ok]
          step as ⟨u, hu⟩
          step as ⟨a, back, ha, hback⟩
          have ea : a = o.val[b.val]! := by rw [ha]; simp_lists
          have la := (h2 b.val hb).1
          rw [← ea] at la
          step as ⟨a', back', ha', hback'⟩
          refine ⟨_, rfl, by simp [hback, h1], fun c hc => ?_⟩
          by_cases e1 : c = b.val
          · subst e1
            have : (back (back' u)).val[b.val]! = back' u := by rw [hback]; simp only [alloc.vec.Vec.set_val_eq]; simp_lists
            rw [this, hback']
            refine ⟨by simp [la], fun k hk => ?_⟩
            by_cases e2 : k = w.val
            · subst e2
              simp only [alloc.vec.Vec.set_val_eq]; simp_lists
              refine word_ext fun j hj => ?_
              rw [plane, packed_bit _ (by omega) hj, ← hy b.val (by omega) j hj, hu, at']; simp_lists
            · have : (a.set w u).val[k]! = a.val[k]! := by simp only [alloc.vec.Vec.set_val_eq]; simp_lists
              rw [this, ea]; exact (h2 b.val hb).2 k (by omega)
          · have : (back (back' u)).val[c]! = o.val[c]! := by rw [hback]; simp only [alloc.vec.Vec.set_val_eq]; simp_lists
            rw [this]
            exact ⟨(h2 c hc).1, fun k hk => (h2 c hc).2 k (by omega)⟩
        · rintro it it' o e ⟨h1, h2⟩
          simp only [deal.planes_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨o, rfl, h1, fun b hb => ⟨(h2 b hb).1, fun k hk => (h2 b hb).2 k (by omega)⟩⟩
      step with inner as ⟨o', ho', ho''⟩
      exact ⟨_, rfl, ho', ho''⟩
    · rintro it it' ⟨x, o⟩ e h
      simp only [deal.planes_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨x, o, h1, h2⟩
  step
  refine List.ext_getElem (by simp [columnsOf, h1]) fun b hb hb' => ?_
  have hb : b < n.val := by simpa using hb'
  have := h2 b hb
  rw [getElem!_pos _ _ (by omega)] at this
  simp only [columnsOf, List.getElem_map, List.getElem_range]
  refine List.ext_getElem (by simp [this.1, plane, em]) fun k hk hk' => ?_
  have := this.2 k (by omega)
  rwa [getElem!_pos (o.val[b]).val k hk, getElem!_pos (plane _ b) k hk'] at this

theorem add_half_spec (p : Slice U32) (half k : U32) : deal.add_half p half k ⦃ r => r.val.length = p.val.length ∧ ∀ i < p.val.length,
    (r.val[i]!).val = if i < 32 then ((p.val[i]!).val + if half.val.testBit i then k.val else 0) % 2 ^ 32 else (p.val[i]!).val ⦄ := by
  unfold deal.add_half
  have : ∃ e : Usize, e.val = min p.val.length 32 ∧ (if p.len < 32#usize then ok p.len else ok 32#usize) = ok e := by
    split
    · exact ⟨_, by scalar_tac, rfl⟩
    · exact ⟨_, by scalar_tac, rfl⟩
  obtain ⟨e, he, run⟩ := this
  simp only [run, bind_tc_ok, deal.add_half_loop]
  refine index_loop _ (fun c (r : Slice U32) => r.val.length = p.val.length ∧ ∀ i < p.val.length,
    (r.val[i]!).val = if i < c then ((p.val[i]!).val + if half.val.testBit i then k.val else 0) % 2 ^ 32 else (p.val[i]!).val) _
    0#usize e p (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' r hi e' ⟨h1, h2⟩
    simp only [deal.add_half_loop.body, e', bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨s, hs⟩
    have eb : b.val = if half.val.testBit i.val then 1 else 0 := by
      rw [hb, UScalar.val_and, ha, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      have := Nat.mod_two_eq_zero_or_one (half.val / 2 ^ i.val)
      rcases this with h | h <;> simp [h]
    have mask : Scalar.Mask c (half.val.testBit i.val) := .of_val (by rw [hc, eb]; split <;> rfl)
    refine ⟨s, rfl, by simp [hs, h1], fun j hj => ?_⟩
    by_cases c1 : j = i.val
    · subst c1
      have old := h2 _ hj
      rw [if_neg (by omega)] at old
      have : s.val[i.val]! = f := by rw [hs]; simp only [Slice.set_val_eq]; simp_lists
      rw [this, if_pos (by omega), hf, core.num.U32.wrapping_add_val_eq, hd, mask.and_right, ← old, hu, Scalar.size_eq]; simp_lists; rfl
    · have : s.val[j]! = r.val[j]! := by rw [hs]; simp only [Slice.set_val_eq]; simp_lists
      rw [this, h2 j hj]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e' ⟨h1, h2⟩
    simp only [deal.add_half_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, h1, fun i hi => (h2 i hi).trans (if_congr (by omega) rfl rfl)⟩

theorem add_plane_spec (v : Slice U32) (b : Slice U64) (k : U32) (hv : v.val.length < lanes) (hb : upto v.val.length 64 ≤ b.val.length) :
    deal.add_plane v b k ⦃ r => nats r.val = addPlane (nats v.val) b.val k.val ⦄ := by
  unfold deal.add_plane deal.add_plane_loop
  have big := usize_big
  have hl : lanes = 2 ^ 24 := rfl
  simp only [upto] at hb
  step as ⟨m, hm⟩
  simp only [Slice.len_val, Slice.length] at hm
  refine index_loop _ (fun c (r : Slice U32) => r.val.length = v.val.length ∧ ∀ i < v.val.length,
    (r.val[i]!).val = if i < 32 * c then ((v.val[i]!).val + if bit b.val i then k.val else 0) % 2 ^ 32 else (v.val[i]!).val) _
    0#usize m v (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro h it it' r hi e' ⟨h1, h2⟩
    simp only [deal.add_plane_loop.body, e', bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨s, back, hs, hs', hback⟩
    step as ⟨c, hc⟩
    step as ⟨u, hu⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨half, hh⟩
    step with add_half_spec s half k as ⟨t, t1, t2⟩
    have ls : s.val.length = v.val.length - a.val := by rw [hs, List.length_drop, h1]
    refine ⟨_, rfl, by rw [hback, List.length_setSlice!, h1], fun i hi' => ?_⟩
    rw [hback]
    by_cases c1 : i < a.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c1, h2 i hi']; exact if_congr (by omega) rfl rfl
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, t2 _ (by omega), hs, List.getElem!_drop,
        show a.val + (i - a.val) = i by omega, h2 i hi', if_neg (show ¬ i < 32 * h.val by omega)]
      by_cases c2 : i - a.val < 32
      · have : half.val.testBit (i - a.val) = bit b.val i := by
          rw [hh, UScalar.cast_val_eq, hg, bit_eq, show UScalarTy.U32.numBits = 32 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
            show i / 64 = c.val by omega, show i % 64 = f.val + (i - a.val) by omega, hu, getElem!_pos b.val c.val (by omega)]
          simp [c2]
        rw [if_pos c2, if_pos (show i < 32 * (h.val + 1) by omega), this]
      · rw [if_neg c2, if_neg (by omega)]
  · rintro it it' r e' ⟨h1, h2⟩
    simp only [deal.add_plane_loop.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, List.ext_getElem (by simp [addPlane, h1]) fun i hi hi' => ?_⟩
    have hi : i < v.val.length := by simpa [addPlane] using hi'
    have := h2 i hi
    rw [if_pos (by omega), getElem!_pos r.val i (by omega), getElem!_pos v.val i hi] at this
    simpa [addPlane, nats] using this

end Refine.Yedoma.Deal
