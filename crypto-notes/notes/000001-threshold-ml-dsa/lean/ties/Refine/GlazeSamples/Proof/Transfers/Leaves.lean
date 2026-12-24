import Refine.GlazeSamples.Statement.Transfers
import Refine.GlazeLasting.Proof.Setup.Transfers.Spread
import Refine.GlazeLasting.Proof.Setup.Transfers.Cols
/-! # Run::spread -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Turns
open GlazeLasting hiding check_eq
open GlazeLasting.Setup.Turns
open GlazeLasting.Setup hiding Run Chooser Holder End RunIs ChooserIs HolderIs EndIs turnBytes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (read)
open Glaze (Words64)

abbrev Seeds := zeroize.Zeroizing (Std.Array Four 4#usize)
abbrev Nine := zeroize.Zeroizing (Std.Array (Std.Array Four 12#usize) 9#usize)
theorem repeat_at {T : Type} [Inhabited T] (n : Usize) (x : T) {i : ℕ} (h : i < n.val) : (Array.repeat n x).val[i]! = x := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp
theorem four_clone (x : Four) : (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64).cloneInst.clone x = ok x := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 x fun _ _ => rfl)
  exact e
variable [L : Sponges.Laws]
theorem seed_loop (leaves : Slice U8) (s : Seeds) (l y : Usize) (hl : l.val < 4) (hy : y.val < 256) (big : leaves.val.length = 8192) :
    setup.transfers.Run.spread_loop0_loop0_loop0 ⟨0#usize, 4#usize⟩ leaves s l y ⦃ r => ∀ w < 4,
      (r.val.val[w]!.val[l.val]!).val = number (((bytes leaves.val).drop (8 * (4 * y.val + w))).take 8) ∧
      ∀ j, j ≠ l.val → r.val.val[w]!.val[j]! = s.val.val[w]!.val[j]! ⦄ := by
  unfold setup.transfers.Run.spread_loop0_loop0_loop0
  have := usize_big
  refine each_loop (fun z : Seeds => z.val.val) _ (fun w a => (a.val[l.val]!).val = number (((bytes leaves.val).drop (8 * (4 * y.val + w))).take 8) ∧
    ∀ j, j ≠ l.val → a.val[j]! = s.val.val[w]!.val[j]!) _ _ _ (by simp) ?_ ?_
  · intro w it it' z hw e _ eq
    have hw : w.val < 4 := hw
    simp only [setup.transfers.Run.spread_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, zm]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step with L.word leaves i1 (by show _ ≤ leaves.val.length; omega) as ⟨v, hv⟩
    step as ⟨a, back, ha, hb⟩
    step as ⟨a', ha'⟩
    refine ⟨_, a', rfl, by simp [hb], ?_, fun j hj => ?_⟩
    · rw [ha', Array.set_val_eq, List.set_getElem!_eq _ _ _ _ ⟨by simpa using hl, rfl⟩, hv, h1, hi]
    · rw [ha', Array.set_val_eq, List.set_getElem!_ne _ _ _ _ (by omega), ← eq, ha, getElem!_pos z.val.val]
  · intro it it' z e _ h _
    simp only [setup.transfers.Run.spread_loop0_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, h⟩
theorem load_loop (τ : Usize) (leaves : Slice U8) (Δ : U16) (s : Seeds) (h : zeroize.Zeroizing Four) (γ : Usize) (hτ : τ.val < 27) (hγ : γ.val < 64)
    (big : leaves.val.length = 8192) : setup.transfers.Run.spread_loop0_loop0 ⟨0#usize, lanes.LANES⟩ τ leaves Δ s h γ ⦃ r => ∀ l < 4,
      (r.2.val.val[l]!).val = τ.val + 2 ^ 16 * ((4 * γ.val + l) ^^^ Δ.val) ∧
      ∀ w < 4, (r.1.val.val[w]!.val[l]!).val = number (((bytes leaves.val).drop (8 * (4 * (4 * γ.val + l) + w))).take 8) ⦄ := by
  unfold setup.transfers.Run.spread_loop0_loop0
  have := usize_big
  have lv := sponge_lanes_val
  refine index_loop _ (fun k (r : Seeds × zeroize.Zeroizing Four) => ∀ l < k, (r.2.val.val[l]!).val = τ.val + 2 ^ 16 * ((4 * γ.val + l) ^^^ Δ.val) ∧
    ∀ w < 4, (r.1.val.val[w]!.val[l]!).val = number (((bytes leaves.val).drop (8 * (4 * (4 * γ.val + l) + w))).take 8)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨s, h⟩ hl e inv
    simp only [setup.transfers.Run.spread_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, zm, lift]
    step as ⟨i, hi⟩
    rw [lv] at hi hl
    step as ⟨y, hy⟩
    step as ⟨i5, h5, _⟩
    step as ⟨a, ha⟩
    step with seed_loop leaves s l y hl (by omega) big as ⟨s', hs⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    dsimp only at inv ⊢
    by_cases c : j = l.val
    · subst c
      refine ⟨?_, fun w hw => by rw [(hs w hw).1, hy, hi]⟩
      have e1 : (UScalar.cast .U16 y).val = y.val := by simp; omega
      have lt : (UScalar.cast .U16 y ^^^ Δ).val < 2 ^ 16 := (UScalar.cast .U16 y ^^^ Δ).hBounds
      have e2 : (UScalar.cast .U64 (UScalar.cast .U16 y ^^^ Δ)).val = y.val ^^^ Δ.val := by rw [← e1, ← UScalar.val_xor]; simp
      rw [UScalar.val_xor, e1] at lt
      rw [e2, Nat.shiftLeft_eq, s64, Nat.mod_eq_of_lt (by omega)] at h5
      rw [ha, Array.set_val_eq, List.set_getElem!_eq _ _ _ _ ⟨by simpa using hl, rfl⟩, Scalar.or_high (k := 16) (by rw [usize_cast_u64]; omega) h5, usize_cast_u64, hy, hi]
      ring
    · obtain ⟨p, q⟩ := inv j (by omega)
      exact ⟨by rw [ha, Array.set_val_eq, List.set_getElem!_ne _ _ _ _ (by omega), p], fun w hw => by rw [(hs w hw).2 j c, q w hw]⟩
  · rintro it it' ⟨s, h⟩ e inv
    simp only [setup.transfers.Run.spread_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, fun l hl => inv l (by omega)⟩
omit L in
theorem fold_loop (w : Words64) {g : ℕ → Bits} (four : lanes.Sponges 4#usize) (s : Nine) (γ a b : Usize) (ha : a.val = 2) (hb : b.val = 9) (hγ : γ.val < 64)
    (hf : ∀ l < 4, Lane four.state.val l (g (4 * γ.val + l))) (hs : ∀ i < 9, ∀ l < 4, Lane s.val.val[i]!.val l (part g i γ.val l)) :
    setup.transfers.Run.spread_loop0_loop1 ⟨a, b⟩ four s γ ⦃ r => ∀ i < 9, ∀ l < 4, Lane r.2.val.val[i]!.val l (part g i (γ.val + 1) l) ⦄ := by
  unfold setup.transfers.Run.spread_loop0_loop1
  have := usize_big
  have lv := sponge_lanes_val; have dv := depth_val
  have w' : System.Platform.numBits = 64 := w
  refine index_loop _ (fun k (z : Nine) => 2 ≤ k ∧ ∀ i < 9, ∀ l < 4, Lane z.val.val[i]!.val l (part g i (if i < k then γ.val + 1 else γ.val) l)) _ _ _ _ (by omega)
    ⟨ha.ge, fun i hi l hl => ?_⟩ ?_ ?_
  · split_ifs with c
    · rw [part, sum_range_succ, if_neg (by omega), add_zero]; exact hs i hi l hl
    · exact hs i hi l hl
  · rintro i it it' z hi e ⟨two, inv⟩
    have folded (c : i.val = 8 ∨ (2 ≤ i.val ∧ (4 * γ.val).testBit i.val)) : (do
        let (a1, back) ← Array.index_mut_usize z.val i
        let a2 ← setup.transfers.fold a1 four.state
        ok (ControlFlow.cont (it', (⟨back a2⟩ : Nine)) : ControlFlow _ (lanes.Sponges 4#usize × Nine))) ⦃ r => ∃ s', r = .cont (it', s') ∧ 2 ≤ i.val + 1 ∧
          ∀ j < 9, ∀ l < 4, Lane s'.val.val[j]!.val l (part g j (if j < i.val + 1 then γ.val + 1 else γ.val) l) ⦄ := by
      step as ⟨u, back, hu, hback⟩
      have old := inv i.val (by omega)
      rw [if_neg (lt_irrefl _), getElem!_pos z.val.val _ (by simp; omega), ← hu] at old
      step with fold_spec u four.state old hf as ⟨v, hv⟩
      refine ⟨_, rfl, by omega, fun j hj l hl => ?_⟩
      simp only [hback, Array.set_val_eq]
      by_cases d : j = i.val
      · subst d
        rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hj, rfl⟩, if_pos (by omega), part, sum_range_succ, if_pos c]; exact hv l hl
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), show (if j < i.val + 1 then γ.val + 1 else γ.val) = if j < i.val then γ.val + 1 else γ.val by
          split_ifs <;> omega]
        exact inv j hj l hl
    simp only [setup.transfers.Run.spread_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, zm, lift]
    by_cases c : i = setup.transfers.DEPTH
    · rw [if_pos c]; exact folded (.inl (by rw [c, dv]))
    rw [if_neg c]
    have n8 : i.val ≠ 8 := fun q => c (UScalar.eq_of_val_eq (by omega))
    step as ⟨i1, h1⟩
    step as ⟨i2, h2, _⟩
    have low : (i2 &&& 1#usize).val = (bit (4 * γ.val) i.val).val := by rw [UScalar.val_and, h2, h1, lv, ← low_bit]; rfl
    by_cases d : i2 &&& 1#usize = 1#usize
    · rw [if_pos d]
      refine folded (.inr ⟨two, ?_⟩)
      rw [d] at low; by_contra q; simp [bit, q] at low
    · rw [if_neg d]
      have q : ¬ (4 * γ.val).testBit i.val := fun q => d (UScalar.eq_of_val_eq (by rw [low]; simp [bit, q]; rfl))
      refine (spec_ok _).2 ⟨_, rfl, by omega, fun j hj l hl => ?_⟩
      have := inv j hj l hl
      by_cases d : j = i.val
      · subst d
        rw [if_pos (by omega), part, sum_range_succ, if_neg (by simp [n8, q]), add_zero]; rwa [if_neg (lt_irrefl _)] at this
      · rwa [show (if j < i.val + 1 then γ.val + 1 else γ.val) = if j < i.val then γ.val + 1 else γ.val by split_ifs <;> omega]
  · rintro it it' z e ⟨-, inv⟩
    simp only [setup.transfers.Run.spread_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, fun i hi l hl => by have := inv i hi l hl; rwa [if_pos (by omega)] at this⟩
omit L in
theorem lane_loop (w : Words64) {g : ℕ → Bits} {col} (n : Usize) (s : Nine) (o : alloc.vec.Vec U8) (i : Usize) (low : Bool) (small : n.val ≤ 96) (hi : i.val < 9)
    (hl : low = true ↔ i.val < 2) (hs : ∀ i < 9, ∀ l < 4, Lane s.val.val[i]!.val l (part g i 64 l)) (ho : Cols o.val 9 n.val col) (z : col i.val = 0) :
    setup.transfers.Run.spread_loop1_loop0 ⟨0#usize, lanes.LANES⟩ n s o i low ⦃ r => Cols r.val 9 n.val (Function.update col i.val (total g i.val)) ⦄ := by
  unfold setup.transfers.Run.spread_loop1_loop0
  have := usize_big
  have lv := sponge_lanes_val; have dv := depth_val
  have w' : System.Platform.numBits = 64 := w
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × Bool) => x.2 = low ∧ Cols x.1.val 9 n.val (Function.update col i.val (lanesTo g i.val k))) _ _ _ _ (by simp)
    ⟨rfl, by simpa [lanesTo, ← z] using ho⟩ ?_ ?_
  · rintro l it it' ⟨x, low'⟩ hl' e ⟨same, inv⟩
    rw [lv] at hl'
    dsimp only at inv same
    subst low'
    have added (f : Usize) (hf : f.val = if 2 ≤ i.val then i.val else 8) (c : 2 ≤ i.val ∨ l.val.testBit i.val) : (do
        let i4 ← i * n
        let i5 ← i + 1#usize
        let i6 ← i5 * n
        let (u, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) x ⟨i4, i6⟩
        let a1 ← Array.index_usize s.val f
        let s1 ← setup.transfers.add_lane u a1 l
        ok (ControlFlow.cont (it', back s1, low) : ControlFlow _ (alloc.vec.Vec U8))) ⦃ r => ∃ s', r = .cont (it', s') ∧ s'.2 = low ∧
          Cols s'.1.val 9 n.val (Function.update col i.val (lanesTo g i.val (l.val + 1))) ⦄ := by
      have room := inv.room hi; have lx := inv.1
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have e6 : i5.val * n.val = i.val * n.val + n.val := by rw [h5, Nat.succ_mul]
      step as ⟨i6, h6⟩
      step with vec_range_mut x i4 i6 (by omega) as ⟨u, back, u1, u2, hb⟩
      have f9 : f.val < 9 := by split_ifs at hf <;> omega
      step as ⟨a, ha⟩
      have old := inv.2 _ hi
      rw [Function.update_self, ← h4, show n.val = i6.val - i4.val by omega, ← u1] at old
      have lane := hs _ f9 _ hl'
      rw [getElem!_pos s.val.val _ (by simpa using f9), ← ha, hf] at lane
      step with add_lane_spec u a l old (by omega) hl' lane as ⟨v, v1, v2⟩
      refine ⟨_, rfl, rfl, ?_⟩
      have := inv.set (y := v.val) (by omega) v2 hi
      rw [Function.update_idem] at this
      rw [hb, h4, lanesTo, sum_range_succ, if_pos c]; exact this
    simp only [setup.transfers.Run.spread_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, zd, sm, lift]
    by_cases c : low = true
    · rw [if_pos c]
      have lt := hl.1 c
      step as ⟨i2, h2, _⟩
      have lo : (i2 &&& 1#usize).val = (bit l.val i.val).val := by rw [UScalar.val_and, h2, ← low_bit]; rfl
      by_cases d : i2 &&& 1#usize = 1#usize
      · rw [if_pos d]
        subst c
        refine added _ (by rw [dv, if_neg (by omega)]) (.inr ?_)
        rw [d] at lo; by_contra q; simp [bit, q] at lo
      · rw [if_neg d]
        have q : ¬ l.val.testBit i.val := fun q => d (UScalar.eq_of_val_eq (by rw [lo]; simp [bit, q]; rfl))
        refine (spec_ok _).2 ⟨_, rfl, c.symm, ?_⟩
        rwa [lanesTo, sum_range_succ, if_neg (show ¬ (2 ≤ i.val ∨ l.val.testBit i.val) by simp [q]; omega), add_zero]
    · rw [if_neg c]
      have ge : 2 ≤ i.val := by by_contra q; exact c (hl.2 (by omega))
      obtain rfl : low = false := by simpa using c
      exact added i (if_pos ge).symm (.inl ge)
  · rintro it it' ⟨x, low'⟩ e ⟨-, inv⟩
    simp only [setup.transfers.Run.spread_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by rwa [lv, lanes_total g hi] at inv⟩

theorem spread_spec (w : Words64) {r ρ} (h : RunIs r ρ) (τ : Usize) (leaves : Slice U8) (Δ : U16) (hτ : τ.val < 27) (big : leaves.val.length = 8192) :
    setup.transfers.Run.spread r τ leaves Δ ⦃ o => Cols o.val 9 ρ.size (ρ.spread τ.val (bytes leaves.val) Δ.val) ⦄ := by
  set g : ℕ → Bits := fun y => ρ.G τ.val (y ^^^ Δ.val) (((bytes leaves.val).drop (32 * y)).take 32)
  have small : r.size.val ≤ 96 := by rw [h.size, Run.size]; split <;> omega
  have := usize_big
  have lv := sponge_lanes_val; have dv := depth_val
  have w' : System.Platform.numBits = 64 := w
  have sz : Usize.size = 2 ^ 64 := by simp [Usize.size, Usize.numBits, w']
  unfold setup.transfers.Run.spread
  step with L.empty 4#usize as ⟨four⟩
  simp only [zn, sn, bind_tc_ok]
  step as ⟨i, hi, _⟩
  rw [dv, sz] at hi
  step as ⟨n, hn⟩
  have n64 : n.val = 64 := by rw [hn, hi, lv]; rfl
  refine spec_bind (Pₘ := fun x : setup.transfers.Run × Nine => x.1 = r ∧ ∀ i < 9, ∀ l < 4, Lane x.2.val.val[i]!.val l (part g i 64 l)) ?_ ?_
  · unfold setup.transfers.Run.spread_loop0
    refine index_loop _ (fun k (x : lanes.Sponges 4#usize × Seeds × zeroize.Zeroizing Four × Nine) => ∀ i < 9, ∀ l < 4, Lane x.2.2.2.val.val[i]!.val l (part g i k l))
      _ _ _ _ (by simp) (fun i hi l hl w hw e he => ?_) ?_ ?_
    · rw [repeat_at _ _ (by exact hi), repeat_at _ _ (by exact hw), repeat_at _ _ (by exact hl)]; simp [part]
    · rintro γ it it' ⟨f, s, hd, z⟩ hγ e inv
      rw [n64] at hγ
      simp only [setup.transfers.Run.spread_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, zd, zm, lift]
      step with load_loop τ leaves Δ s hd γ hτ hγ big as ⟨s1, h1, loaded⟩
      step with L.start f h1.val s1.val h.leaf as ⟨f1, first⟩
      simp only [Array.to_slice_mut]
      step as ⟨t, ht, lt⟩
      step with copied _ four_clone s1.val.to_slice t (by simp [lt]) as ⟨t', ht'⟩
      step with L.start f1 h1.val (s1.val.from_slice t') h.bits as ⟨f2, second⟩
      step as ⟨b, hb⟩
      step as ⟨nine, h9⟩
      refine spec_bind (fold_loop w f2 z γ _ nine (by simp [hb]) (by omega) hγ (fun l hl v hv e he => ?_) inv) fun ⟨f3, z'⟩ q => (spec_ok _).2 ⟨_, rfl, q⟩
      have one := first l hl; have two := second l hl
      obtain ⟨head, seeds⟩ := loaded l hl
      have len : 32 ≤ ((bytes leaves.val).drop (32 * (4 * γ.val + l))).length := by simp; omega
      rw [List.flatMap_congr fun w hw => by rw [seeds w (List.mem_range.1 hw), show 8 * (4 * (4 * γ.val + l) + w) = 32 * (4 * γ.val + l) + 8 * w by ring,
        ← List.drop_drop], bytes_four _ len, head] at one
      rw [List.flatMap_congr fun w hw => by
        have hw := List.mem_range.1 hw
        rw [back_val _ _ (by simp [ht', lt]), ht', ht, show (List.slice 0 4 f1.state.to_slice.val)[w]! = f1.state.val[w]! by simp [List.slice, hw, show w < 25 by omega],
          L.words one (by omega : w < 17), mul_zero, zero_add], read_four, head] at two
      rw [L.words two (by omega : v < 17), mul_zero, zero_add, bit_word _ _ he]; rfl
    · rintro it it' ⟨f, s, hd, z⟩ e inv
      simp only [setup.transfers.Run.spread_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact ⟨_, rfl, rfl, n64 ▸ inv⟩
  rintro ⟨r', z⟩ ⟨same, hz⟩
  dsimp only at hz same ⊢
  subst r'
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨v, hv⟩
  step as ⟨i4, h4⟩
  unfold setup.transfers.Run.spread_loop1
  rw [← h.size]
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => Cols o.val 9 r.size.val fun c => if c < k then total g c else 0) _ _ _ _ (by simp)
    (by rw [hv, h3, h2, dv]; exact (cols_zero 9 _).congr fun c _ => by simp) ?_ ?_
  · intro c it it' o hc e inv
    simp only [setup.transfers.Run.spread_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have c9 : c.val < 9 := by omega
    step as ⟨p, hp, _⟩
    have low : decide (p < lanes.LANES) = true ↔ c.val < 2 := by
      rw [decide_eq_true_eq, UScalar.lt_equiv, hp, lv, sz]
      interval_cases c.val <;> decide
    step with lane_loop w r.size z o c _ small c9 low hz inv (if_neg (lt_irrefl _)) as ⟨o', ho'⟩
    refine ⟨_, rfl, ho'.congr fun d _ => ?_⟩
    by_cases q : d = c.val
    · rw [q, Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne q]; split_ifs <;> first | rfl | omega
  · intro it it' o e inv
    simp only [setup.transfers.Run.spread_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, inv.congr fun c hc => if_pos (by omega)⟩
end Refine.GlazeSamples.Transfers.Turns
