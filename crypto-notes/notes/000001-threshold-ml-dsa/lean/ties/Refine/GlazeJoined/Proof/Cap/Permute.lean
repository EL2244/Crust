import Refine.GlazeJoined.Proof.Cap.Constants
/-! # The permutation on four states -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Round

/-- The parity of one column. -/
theorem parity_part {β : Type} (a : Four) (c l : Usize) (hc : c.val < 5) (hl : l.val < 4) (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ v : U64, v.bv = parity (quad a l.val) c.val → k v ⦃ post ⦄) :
    (do let i ← 4#usize * c
        let i1 ← i + l
        let i2 ← Array.index_usize a i1
        let i3 ← 4#usize * c
        let i4 ← i3 + 20#usize
        let i5 ← i4 + l
        let i6 ← Array.index_usize a i5
        let i7 ← lift (i2 ^^^ i6)
        let i8 ← 4#usize * c
        let i9 ← i8 + 40#usize
        let i10 ← i9 + l
        let i11 ← Array.index_usize a i10
        let i12 ← lift (i7 ^^^ i11)
        let i13 ← 4#usize * c
        let i14 ← i13 + 60#usize
        let i15 ← i14 + l
        let i16 ← Array.index_usize a i15
        let i17 ← lift (i12 ^^^ i16)
        let i18 ← 4#usize * c
        let i19 ← i18 + 80#usize
        let i20 ← i19 + l
        let i21 ← Array.index_usize a i20
        let i22 ← lift (i17 ^^^ i21)
        k i22) ⦃ post ⦄ := by
  simp only [lift, bind_tc_ok]
  step as ⟨i, h⟩
  step as ⟨i1, h1⟩
  step with get_W a i1 (by simp; omega) as ⟨u0, e0⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with get_W a i5 (by simp; omega) as ⟨u1, e1⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step with get_W a i10 (by simp; omega) as ⟨u2, e2⟩
  step as ⟨i13, h13⟩
  step as ⟨i14, h14⟩
  step as ⟨i15, h15⟩
  step with get_W a i15 (by simp; omega) as ⟨u3, e3⟩
  step as ⟨i18, h18⟩
  step as ⟨i19, h19⟩
  step as ⟨i20, h20⟩
  step with get_W a i20 (by simp; omega) as ⟨u4, e4⟩
  refine hk _ ?_
  show u0.bv ^^^ u1.bv ^^^ u2.bv ^^^ u3.bv ^^^ u4.bv = _
  rw [parity_lt _ _ hc, lane_quad _ _ _ (by omega), lane_quad _ _ _ (by omega), lane_quad _ _ _ (by omega), lane_quad _ _ _ (by omega),
    lane_quad _ _ _ (by omega), e0, e1, e2, e3, e4, show i1.val = 4 * c.val + l.val by omega,
    show i5.val = 4 * (c.val + 5) + l.val by omega, show i10.val = 4 * (c.val + 10) + l.val by omega,
    show i15.val = 4 * (c.val + 15) + l.val by omega, show i20.val = 4 * (c.val + 20) + l.val by omega]
theorem d_part {β : Type} (A : State) (c0 c1 c2 c3 c4 : U64) (c : Usize) (hc : c.val < 5)
    (hb : ∀ x < 5, ([c0, c1, c2, c3, c4][x]!).bv = parity A x) (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ v : U64, v.bv = dcol A c.val → k v ⦃ post ⦄) :
    (do let i115 ← c + 4#usize
        let i116 ← i115 % 5#usize
        let i117 ← Array.index_usize (Array.make 5#usize [c0, c1, c2, c3, c4]) i116
        let i118 ← c + 1#usize
        let i119 ← i118 % 5#usize
        let i120 ← Array.index_usize (Array.make 5#usize [c0, c1, c2, c3, c4]) i119
        let i121 ← lift (core.num.U64.rotate_left i120 1#u32)
        let i122 ← lift (i117 ^^^ i121)
        k i122) ⦃ post ⦄ := by
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with five_get c0 c1 c2 c3 c4 i2 ((c.val + 4) % 5) (by omega) (by omega) as ⟨u, hu⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step with five_get c0 c1 c2 c3 c4 i6 ((c.val + 1) % 5) (by omega) (by omega) as ⟨v, hv⟩
  refine hk _ ?_
  rw [dcol, ← hb _ (by omega), ← hb _ (by omega), ← hu, ← hv]
  rfl

set_option maxRecDepth 20000 in
theorem round_spec (a next : Four) (c : U64) : tree.round a next c ⦃ r => ∀ l < 4, quad r l = Keccak.round (quad a l) c.bv ⦄ := by
  unfold tree.round tree.round_loop
  refine index_loop _ (fun k s => ∀ m < 100, m % 4 < k → W s m = lane (Keccak.round (quad a (m % 4)) c.bv) (m / 4)) _ _ _ _ (by simp)
    (fun m _ h => by simp at h) ?_ ?_
  · intro l it it' s hl e hs
    have hl' : l.val < 4 := by simpa using hl
    simp only [tree.round_loop.body, e, bind_tc_ok]
    refine parity_part a 0#usize l (by simp) hl' _ _ fun c0 e0 => ?_
    refine parity_part a 1#usize l (by simp) hl' _ _ fun c1 e1 => ?_
    refine parity_part a 2#usize l (by simp) hl' _ _ fun c2 e2 => ?_
    refine parity_part a 3#usize l (by simp) hl' _ _ fun c3 e3 => ?_
    refine parity_part a 4#usize l (by simp) hl' _ _ fun c4 e4 => ?_
    have hb : ∀ x < 5, ([c0, c1, c2, c3, c4][x]!).bv = parity (quad a l.val) x := by
      intro x hx; interval_cases x <;> assumption
    refine d_part _ c0 c1 c2 c3 c4 0#usize (by simp) hb _ _ fun d0 f0 => ?_
    refine d_part _ c0 c1 c2 c3 c4 1#usize (by simp) hb _ _ fun d1 f1 => ?_
    refine d_part _ c0 c1 c2 c3 c4 2#usize (by simp) hb _ _ fun d2 f2 => ?_
    refine d_part _ c0 c1 c2 c3 c4 3#usize (by simp) hb _ _ fun d3 f3 => ?_
    refine d_part _ c0 c1 c2 c3 c4 4#usize (by simp) hb _ _ fun d4 f4 => ?_
    have hd : ∀ k < 5, W (Array.make 5#usize [d0, d1, d2, d3, d4]) k = dcol (quad a l.val) k := by
      intro x hx; interval_cases x <;> assumption
    refine spec_bind (row_spec a s _ l 0#usize hl' (by simp) hd) fun n0 s0 => ?_
    refine spec_bind (row_spec a n0 _ l 1#usize hl' (by simp) hd) fun n1 s1 => ?_
    refine spec_bind (row_spec a n1 _ l 2#usize hl' (by simp) hd) fun n2 s2 => ?_
    refine spec_bind (row_spec a n2 _ l 3#usize hl' (by simp) hd) fun n3 s3 => ?_
    refine spec_bind (row_spec a n3 _ l 4#usize hl' (by simp) hd) fun n4 s4 => ?_
    simp only [UScalar.ofNatCore_val_eq] at s0 s1 s2 s3 s4
    have key : Keccak.round (quad a l.val) c.bv = iota c.bv (chi (pi (rho (theta (quad a l.val))))) := rfl
    generalize chi (pi (rho (theta (quad a l.val)))) = Z at *
    have all : ∀ m < 100, W n4 m = if m % 4 = l.val then lane Z (m / 4) else W s m := by
      intro m hm
      rw [s4, s3, s2, s1, s0]
      split_ifs <;> first | rfl | omega
    step with get_W n4 l (by simp; omega) as ⟨u, hu⟩
    simp only [lift, bind_tc_ok]
    step with put_W n4 l (u ^^^ c) (by simp; omega) as ⟨r, hr⟩
    refine ⟨r, rfl, fun m hm h => ?_⟩
    rw [hr, all m hm]
    by_cases h1 : m % 4 = l.val
    · rw [h1, if_pos rfl, key, iota]
      split_ifs with h2
      · show u.bv ^^^ c.bv = _
        rw [hu, all _ (by omega), if_pos (by omega), show m / 4 = 0 by omega, show l.val / 4 = 0 by omega]
        simp [lane]
      · have : 0 ≠ m / 4 := by omega
        simp [lane, this]
    · rw [if_neg (by omega), if_neg h1]; exact hs m hm (by omega)
  · intro it it' s e hs
    simp only [tree.round_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, fun l hl => Round.lane_ext fun w hw => ?_⟩
    rw [lane_quad _ _ _ hw, hs _ (by omega) (by simp; omega), show (4 * w + l) % 4 = l by omega, show (4 * w + l) / 4 = w by omega]

theorem permute_spec (a b : Four) : tree.permute a b ⦃ r _ => ∀ l < 4, quad r l = keccakP 24 (quad a l) ⦄ := by
  unfold tree.permute tree.permute_loop
  refine index_loop _ (fun k (q : Four × Four) => ∀ l < 4, quad q.1 l = rounds 0 (2 * k) (quad a l)) _ _ _ _ (by simp) (fun _ _ => rfl) ?_ ?_
  · rintro i it it' ⟨a1, e1⟩ hi e h
    simp only [tree.permute_loop.body, e, bind_tc_ok]
    have hi' : i.val < 12 := by simpa using hi
    refine spec_bind constants_spec fun C hC => ?_
    step as ⟨i1, hi1⟩
    step with get_W C i1 (by simp; omega) as ⟨c, hc⟩
    refine spec_bind (round_spec a1 e1 c) fun e2 he2 => ?_
    refine spec_bind constants_spec fun C' hC' => ?_
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with get_W C' i4 (by simp; omega) as ⟨c', hc'⟩
    refine spec_bind (round_spec e2 a1 c') fun a2 ha2 => ?_
    refine (spec_ok _).2 ⟨(a2, e2), rfl, fun l hl => ?_⟩
    rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega, rounds_succ, rounds_succ, ← h l hl, ha2 l hl, he2 l hl, hc, hc', hC _ (by omega),
      hC' _ (by omega), hi1, hi4, hi3, Nat.zero_add, Nat.zero_add]
  · rintro it it' ⟨a1, e1⟩ e h
    simp only [tree.permute_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => (h l hl).trans (keccakP_form le_rfl _).symm⟩

end Refine.GlazeJoined.Tree
