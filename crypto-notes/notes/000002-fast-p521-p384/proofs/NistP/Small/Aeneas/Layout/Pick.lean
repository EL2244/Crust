import NistP.Small.Aeneas.Layout.Picked
/-! # pick -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)
variable {p : ℕ} {X : Format p} {D : Dump} {x n : machine.Run} {size first : Usize} {m : machine.Memory} {t : Slice U64}

def mask (odd : Prop) [Decidable odd] : W := if odd then .allOnes 64 else 0

/-- A negation under a mask, which ends for all words. -/
def Negates (X : Format p) {L : Usize} (neg : Std.Array U64 L → U64 → Result (Std.Array U64 L)) : Prop :=
  ∀ a s (odd : Prop) [Decidable odd], s.bv = mask odd → neg a s ⦃ z => ∀ v, X.rep 0 (wl a.val) v → X.rep 1 (wl z.val) (if odd then -v else v) ⦄
def Up (X : Format p) : Prop := ∀ l v, X.rep 0 l v → X.rep 1 l v

abbrev Goal (X : Format p) (D : Dump) (x n : machine.Run) (size first : Usize) (m : machine.Memory) (t : Slice U64) (m' : machine.Memory) : Prop :=
  Picks X D [x.at.val, n.at.val, x.n.val, size.val, first.val] (wl m.val ++ wl t.val) (wl m'.val)

section inner
variable {F : Form} (f : shape F ∈ forms) (m : machine.Memory) (x i : Usize) (n : machine.Run) (hx : x.val + i.val < room F) (hn : n.at.val + i.val < room F) (ne : x.val + i.val ≠ n.at.val + i.val)
include f hx hn ne

omit f hx hn ne in
@[step] theorem limb_spec (e j : Usize) (he : e.val < 600) (hj : j.val < 9) : mulx.limb e j ⦃ r => r.val = 504 + e.val * 12 + 4 * (j.val % 3) + j.val / 3 ⦄ := by
  unfold mulx.limb; step*

theorem mulx_inner (a b : Nine) (hf : F.limbs = 9 ∧ F.unit = 12 ∧ F.step = 1) : mulx.pick_loop0_loop0 { start := 0#usize, «end» := 9#usize } m x n i a b ⦃ y =>
    y.2 = n ∧ One F m.val y.1.val (x.val + i.val) (n.at.val + i.val) (g a.val) (g b.val) F.limbs ⦄ := by
  have hL : (9#usize).val = F.limbs := hf.1.symm
  have : x.val + i.val < 600 ∧ n.at.val + i.val < 600 := by simpa [room, hf] using And.intro hx hn
  unfold mulx.pick_loop0_loop0
  refine for_loop (fun k (m' : machine.Memory) => One F m.val m'.val (x.val + i.val) (n.at.val + i.val) (g a.val) (g b.val) k) One.zero (fun r m' e lt h => ?_) fun r m' e eq h => ?_
  · have ⟨_, r1⟩ := cell_in f hx (j := r.start.val) (by omega)
    have ⟨_, r2⟩ := cell_in f hn (j := r.start.val) (by omega)
    have := capacity
    simp only [cell, hf] at r1 r2
    simp only [mulx.pick_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step*
    refine ⟨_, _, rfl, h2.trans e, h1, ?_⟩
    simp only [*, Array.set_val_eq]
    exact h.step f hx hn ne (by simp) (by omega) (by simp [cell, *]) (by simp [cell, *]) (g_get _).symm (g_get _).symm
  · simp only [mulx.pick_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, rfl, hL ▸ h⟩

theorem ifma_inner {L} (a b : Std.Array U64 L) (bias : Slice U64) (s : U64) (hL : L.val = F.limbs) (hf : ¬ F.limbs < F.unit ∧ F.unit = 1 ∧ F.step = 600) (hb : bias.length = L.val)
    (small : ∀ w ∈ bias.val, w.val < 2 ^ 63) : ifma.pick_loop0_loop0 { start := 0#usize, «end» := L } m x n bias i a b s ⦃ y => y.2 = n ∧
      One F m.val y.1.val (x.val + i.val) (n.at.val + i.val) (g a.val) (fun j => (g b.val j ^^^ s.bv) + ((g bias.val j + 1) &&& s.bv)) F.limbs ⦄ := by
  have cl (e j) : cell F e j = 504 + e + j * 600 := by rw [cell, if_neg hf.1, hf.2.1, hf.2.2, Nat.mul_one]
  unfold ifma.pick_loop0_loop0
  refine for_loop (fun k (m' : machine.Memory) => One F m.val m'.val (x.val + i.val) (n.at.val + i.val) (g a.val) (fun j => (g b.val j ^^^ s.bv) + ((g bias.val j + 1) &&& s.bv)) k) One.zero (fun r m' e lt h => ?_) fun r m' e eq h => ?_
  · have ⟨_, r1⟩ := cell_in f hx (j := r.start.val) (by omega)
    have ⟨_, r2⟩ := cell_in f hn (j := r.start.val) (by omega)
    have := capacity
    rw [cl] at r1 r2
    simp only [ifma.pick_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    have := small _ (List.getElem_mem (show r.start.val < bias.val.length by scalar_tac))
    step*
    refine ⟨_, _, rfl, h2.trans e, h1, ?_⟩
    simp only [*, Array.set_val_eq]
    refine h.step f hx hn ne (by simp) (by omega) (by simp [*]; omega) (by simp [*]; omega) (g_get _).symm ?_
    have one : i11.bv = i10.bv + 1 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt] <;> exact i11_post ▸ by first | rfl | exact i11.bv.isLt)
    rw [core.num.U64.wrapping_add_bv_eq, g_get (by scalar_tac), g_get (by scalar_tac), ← i8_post, ← i10_post, ← one]
    exact congrArg₂ (· + ·) i9_post1 i12_post1
  · simp only [ifma.pick_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, rfl, hL ▸ h⟩

theorem avx2_inner {L} (a b : Std.Array U64 L) (s : U64) (hL : L.val = F.limbs) (hf : ¬ F.limbs < F.unit ∧ F.unit = 1 ∧ F.step = 600) :
    avx2.pick_loop0_loop0 { start := 0#usize, «end» := L } m x n i a b s ⦃ y => y.2 = n ∧
      One F m.val y.1.val (x.val + i.val) (n.at.val + i.val) (g a.val) (fun j => pairs (g b.val j) s.bv) F.limbs ⦄ := by
  have cl (e j) : cell F e j = 504 + e + j * 600 := by rw [cell, if_neg hf.1, hf.2.1, hf.2.2, Nat.mul_one]
  unfold avx2.pick_loop0_loop0
  refine for_loop (fun k (m' : machine.Memory) => One F m.val m'.val (x.val + i.val) (n.at.val + i.val) (g a.val) (fun j => pairs (g b.val j) s.bv) k) One.zero (fun r m' e lt h => ?_) fun r m' e eq h => ?_
  · have ⟨_, r1⟩ := cell_in f hx (j := r.start.val) (by omega)
    have ⟨_, r2⟩ := cell_in f hn (j := r.start.val) (by omega)
    have := capacity
    rw [cl] at r1 r2
    simp only [avx2.pick_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step*
    refine ⟨_, _, rfl, h2.trans e, h1, ?_⟩
    simp only [*, Array.set_val_eq]
    refine h.step f hx hn ne (by simp) (by omega) (by simp [*]; omega) (by simp [*]; omega) (g_get _).symm ?_
    rw [g_get (by scalar_tac), ← i8_post]
    simp only [U64.bv, i9_post, i12_post, core.num.U64.wrapping_sub_bv_eq] at i17_post1 i10_post1 i13_post1 i11_post1 y_post1 ⊢
    rw [i17_post1, i10_post1, i13_post1, i11_post1, y_post1]; rfl
  · simp only [avx2.pick_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, rfl, hL ▸ h⟩
end inner

variable (c : Call D x.at.val n.at.val x.n.val size.val first.val) (l : D.form.entry * size.val ≤ t.length) (up : Up X)
include c l up

theorem words_pick {E L} (inst : words.Entry E L) (hL : L.val = D.form.limbs) (hu : D.form.unit = L.val) (hs : D.form.step = 1) (neg : Negates X inst.negate) :
    words.pick inst m x n t size first ⦃ Goal X D x n size first m t ⦄ := by
  have at' (e) : cell D.form e = (504 + L.val * e + ·) := by funext j; simp [cell, hu, hL, hs, Nat.mul_comm]
  have room {e} (h : e < room D.form) : 504 + L.val * e + L.val ≤ 7704 := by
    have f := c.f; rw [hL] at hu ⊢; unfold Layout.room at h; by_forms f
  have ⟨c1, c2, c3⟩ := And.intro c.apart (And.intro c.room c.digits)
  unfold words.pick words.pick_loop
  refine for_loop (fun i (m' : machine.Memory) => Picked X D x.at.val n.at.val size.val first.val m.val t.val i m'.val) Picked.zero (fun r m' e lt h => ?_) fun r m' e eq h => ?_
  · have r1 := room (e := x.at.val + r.start.val) (by omega)
    have r2 := room (e := n.at.val + r.start.val) (by omega)
    have r3 : n.at.val + r.start.val < 7200 := by have f := c.f; have := c.room; unfold Layout.room at this; by_forms f
    simp only [words.pick_loop.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨u, hu⟩
    step with h.digit c lt as ⟨d, hd⟩
    step with c.entry L size t d hL rfl rfl l hd as ⟨a, b, ha, hb⟩
    step as ⟨s, back, hs, hback⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨s1, e1⟩
    step as ⟨s2, e2⟩
    have S1 : Set m'.val s2.val (cell D.form (x.at.val + r.start.val)) (g a.val) D.form.limbs := by
      have := Set.put (l := m'.val) (x := a.val) (a := i6.val) (by simp; rw [e3] at e4; omega)
      rw [at', e2, hs, ← e3, ← e4, ← e5, ← e6, ← hL]; simpa [e1] using this
    have l2 : s2.val.length = 7704 := by simpa using S1.1
    step as ⟨s3, back1, hs3, hback1⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    simp only [words.flip, arch.opaque, bind_assoc, bind_tc_ok]
    step as ⟨y, hy⟩
    step with sign_spec d y hy as ⟨sg, hsg⟩
    step with neg b sg _ hsg as ⟨z, hz⟩
    step as ⟨s4, e4'⟩
    have e3' : s3.val = s2.val := by rw [hs3, hback, Array.from_slice_val _ _ l2]
    step as ⟨s5, e5'⟩
    have S2 : Set s2.val s5.val (cell D.form (n.at.val + r.start.val)) (g z.val) D.form.limbs := by
      have := Set.put (l := s2.val) (x := z.val) (a := i9.val) (by simp; rw [e7] at e8; omega)
      rw [at', e5', e3', ← e7, ← e8, ← e5, ← e9, ← hL]; simpa [e4'] using this
    refine ⟨_, _, rfl, h2.trans e, h1, ?_⟩
    rw [hback1, Array.from_slice_val _ _ (by simpa [l2] using S2.1)]
    refine h.step c lt (One.of_sets c.f (by omega) (by omega) (by omega) S1 S2) (fun v r => ?_) fun v r => ?_
    · rw [range_g _ (by simp [hL]), ha]; exact r
    · rw [range_g _ (by simp [hL])]; simpa [hd] using hz v (hb ▸ r)
  · simp only [words.pick_loop.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, h.picks c (by simp)⟩

theorem mulx_pick (hf : D.form.limbs = 9 ∧ D.form.unit = 12 ∧ D.form.step = 1) (neg : Negates X p521.P521.Insts.FastpWordsEntry9.negate) :
    mulx.pick m x n t size first ⦃ Goal X D x n size first m t ⦄ := by
  have hL : (9#usize).val = D.form.limbs := hf.1.symm
  unfold mulx.pick mulx.pick_loop0
  have ⟨c1, c2, c3⟩ := And.intro c.apart (And.intro c.room c.digits)
  refine for_loop (fun i (s : machine.Memory × machine.Run) => n = s.2 ∧ Picked X D x.at.val n.at.val size.val first.val m.val t.val i s.1.val) ⟨rfl, Picked.zero⟩
    (fun r ⟨m', n'⟩ e lt ⟨hn, h⟩ => ?_) fun r ⟨m', _⟩ e eq ⟨_, h⟩ => ?_
  · obtain rfl : n = n' := hn
    simp only [mulx.pick_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨u, hu⟩
    step with h.digit c lt as ⟨d, hd⟩
    step with c.entry 9#usize size t d hL rfl rfl l hd as ⟨a, b, ha, hb⟩
    step as ⟨y, hy⟩
    step with sign_spec d y hy as ⟨sg, hsg⟩
    step with neg b sg _ hsg as ⟨z, hz⟩
    step with mulx_inner c.f m' x.at r.start n (by omega) (by omega) (by omega) a z hf as ⟨m1, n1, e1, o1⟩
    refine ⟨_, _, rfl, h2.trans e, h1, e1.symm, h.step c lt o1 (fun v r => ?_) fun v r => ?_⟩
    · rw [range_g _ (by simp [← hL]), ha]; exact r
    · rw [range_g _ (by simp [← hL])]; simpa [hd] using hz v (hb ▸ r)
  · simp only [mulx.pick_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, h.picks c (by simp)⟩

theorem avx2_pick (L : Usize) (hL : L.val = D.form.limbs) (hf : ¬ D.form.limbs < D.form.unit ∧ D.form.unit = 1 ∧ D.form.step = 600) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (l.map Avx2.negated) (-v)) :
    avx2.pick L m x n t size first ⦃ Goal X D x n size first m t ⦄ := by
  unfold avx2.pick avx2.pick_loop0
  have ⟨c1, c2, c3⟩ := And.intro c.apart (And.intro c.room c.digits)
  refine for_loop (fun i (s : machine.Memory × machine.Run) => n = s.2 ∧ Picked X D x.at.val n.at.val size.val first.val m.val t.val i s.1.val) ⟨rfl, Picked.zero⟩
    (fun r ⟨m', n'⟩ e lt ⟨hn, h⟩ => ?_) fun r ⟨m', _⟩ e eq ⟨_, h⟩ => ?_
  · obtain rfl : n = n' := hn
    simp only [avx2.pick_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨u, hu⟩
    step with h.digit c lt as ⟨d, hd⟩
    step with c.entry L size t d hL rfl rfl l hd as ⟨a, b, ha, hb⟩
    step as ⟨y, hy⟩
    step with sign_spec d y hy as ⟨sg, hsg⟩
    step with avx2_inner c.f m' x.at r.start n (by omega) (by omega) (by omega) a b sg hL hf as ⟨m1, n1, e1, o1⟩
    refine ⟨_, _, rfl, h2.trans e, h1, e1.symm, h.step c lt o1 (fun v r => ?_) fun v r => ?_⟩
    · rw [range_g _ (by simp [← hL]), ha]; exact r
    · rw [← hb, ← range_g (n := D.form.limbs) _ (by simp [← hL])] at r
      rw [hsg, hd, Nat.mod_mod_of_dvd _ (by decide)]
      split
      · simpa only [pairs_ones, List.map_map, Function.comp_def] using neg _ _ r
      · simpa only [pairs_zero] using up _ _ r
  · simp only [avx2.pick_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, h.picks c (by simp)⟩

theorem ifma_loop (L : Usize) (bias : Slice U64) (hL : L.val = D.form.limbs) (hf : ¬ D.form.limbs < D.form.unit ∧ D.form.unit = 1 ∧ D.form.step = 600) (hb' : bias.length = L.val)
    (small : ∀ w ∈ bias.val, w.val < 2 ^ 63) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (List.zipWith (· - ·) (wl bias.val) l) (-v)) :
    ifma.pick_loop0 L { start := 0#usize, «end» := x.n } m x.at n t size first bias ⦃ Goal X D x n size first m t ⦄ := by
  unfold ifma.pick_loop0
  have ⟨c1, c2, c3⟩ := And.intro c.apart (And.intro c.room c.digits)
  refine for_loop (fun i (s : machine.Memory × machine.Run) => n = s.2 ∧ Picked X D x.at.val n.at.val size.val first.val m.val t.val i s.1.val) ⟨rfl, Picked.zero⟩
    (fun r ⟨m', n'⟩ e lt ⟨hn, h⟩ => ?_) fun r ⟨m', _⟩ e eq ⟨_, h⟩ => ?_
  · obtain rfl : n = n' := hn
    simp only [ifma.pick_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨u, hu⟩
    step with h.digit c lt as ⟨d, hd⟩
    step with c.entry L size t d hL rfl rfl l hd as ⟨a, b, ha, hb⟩
    step as ⟨y, hy⟩
    step with sign_spec d y hy as ⟨sg, hsg⟩
    step with ifma_inner c.f m' x.at r.start n (by omega) (by omega) (by omega) a b bias sg hL hf hb' small as ⟨m1, n1, e1, o1⟩
    refine ⟨_, _, rfl, h2.trans e, h1, e1.symm, h.step c lt o1 (fun v r => ?_) fun v r => ?_⟩
    · rw [range_g _ (by simp [← hL]), ha]; exact r
    · rw [← hb, ← range_g (n := D.form.limbs) _ (by simp [← hL])] at r
      rw [hsg, hd, Nat.mod_mod_of_dvd _ (by decide)]
      split
      · have := neg _ _ r
        rw [← range_g (n := D.form.limbs) _ (by simpa [← hL] using hb'), List.zipWith_map, List.zipWith_self] at this
        simpa only [less] using this
      · simpa using up _ _ r
  · simp only [ifma.pick_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, h.picks c (by simp)⟩

end NistP.Small.Aeneas.Layout
