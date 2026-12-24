import Refine.SeedEngine.Proof.Numbers.All
/-! # Short regions of strings of eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {k : keys.Keys} {P : Plan} {T : ℕ → Prop} {r c₀ : ℕ}

theorem add_primes_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (sum : draw.short.Sums) (words : Slice U64) (weight : U64) (k : keys.Keys)
    (key : Array U8 64#usize) (a : Usize) {len : ℕ} (hl : sum.wide.val.val.length = 2 * len) (hw : words.val.length = len)
    (hb : a.val + 2 * len < 2 ^ 60) (h1 : ∀ i < len, (sum.wide.val.val[i]!).val + 2 ^ 64 * weight.val < 2 ^ 128)
    (h2 : sum.own = true → ∀ i < len, (sum.wide.val.val[len + i]!).val + 2 ^ 64 < 2 ^ 128) :
    draw.short.add_primes sum words weight k key a ⦃ s words' => s.own = sum.own ∧ s.narrow = sum.narrow ∧ s.wide.val.val.length = 2 * len ∧
      words'.val.length = len ∧ ∀ i < len, (words'.val[i]!).val = (if (words.val[i]!).val < wideRoom then (words.val[i]!).val
        else spareWide aes k.terms.long (bytes key.val) (a.val + 2 * i)) ∧
      (s.wide.val.val[i]!).val = (sum.wide.val.val[i]!).val + (words'.val[i]!).val * weight.val ∧
      (s.wide.val.val[len + i]!).val = (sum.wide.val.val[len + i]!).val + if sum.own then (words'.val[i]!).val else 0 ⦄ := by
  unfold draw.short.add_primes
  refine spec_bind (mend_wide W A k key a words (hw ▸ hb)) fun x ⟨x1, x2⟩ => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut]
  rw [hw] at x1 x2
  have lt (i : ℕ) : (x.val[i]!).val < 2 ^ 64 := (x.val[i]!).hBounds
  refine spec_bind (add_strings_wide sum.wide.val.slice x weight sum.own hl x1.le (fun i hi => ?_) fun o i hi => ?_) fun t ⟨t1, t2⟩ =>
    (spec_ok _).2 ⟨rfl, rfl, t1, x1, fun i hi => ⟨x2 i hi, ?_, ?_⟩⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (lt i).le) _).trans_lt (h1 i (x1 ▸ hi))
  · exact (Nat.add_le_add_left (lt i).le _).trans_lt (h2 o i (x1 ▸ hi))
  · exact (t2 i hi).1.trans (by rw [if_pos (x1 ▸ hi)]; rfl)
  · exact (t2 i hi).2.trans (by simp only [x1, hi, and_true]; rfl)

theorem reduce_all (n : Usize) (z : zeroize.Zeroizing (alloc.vec.Vec U128)) (run : zeroize.Zeroizing (alloc.vec.Vec U64))
    (hz : n.val ≤ z.val.val.length) (hr : run.val.val.length = n.val) : draw.short.finish_primes_loop0 ⟨0#usize, n⟩ z run ⦃ v =>
      v.val.val.length = n.val ∧ ∀ w < n.val, (v.val.val[w]!).val = (z.val.val[w]!).val % wideP ⦄ := by
  unfold draw.short.finish_primes_loop0
  refine index_loop _ (fun j (v : zeroize.Zeroizing (alloc.vec.Vec U64)) => v.val.val.length = n.val ∧
    ∀ w < j, (v.val.val[w]!).val = (z.val.val[w]!).val % wideP) _ _ _ _ (by simp) ⟨hr, by simp⟩ ?_ ?_
  · rintro i it it' v hi ee ⟨l, p⟩
    simp only [draw.short.finish_primes_loop0.body, ee, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
    refine spec_bind (cell_spec z.val i (by omega)) ?_
    rintro _ rfl
    refine spec_bind (reduce_wide _) fun y hy => ?_
    step as ⟨_, back, _, e⟩
    refine ⟨_, rfl, by simp [e, l], fun w hw => ?_⟩
    dsimp only
    rw [e, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst w; exact hy
    · exact p w (by omega)
  · rintro it it' v ee h
    simp only [draw.short.finish_primes_loop0.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem keep_short {A B : ℕ → store.Data → Prop} (parts : alloc.vec.Vec (draw.Part U64)) (own : Bool) (s : store.Store)
    (l1 : s.points.val.length = P.nodes.val.length) (l2 : s.values.val.length = P.nodes.val.length)
    (h : ∀ p ∈ parts.val, p.wire.val < P.nodes.val.length ∧ draw.of_primes (node P p.wire.val).ring p.points ⦃ A p.wire.val ⦄ ∧
      (own = true → draw.of_primes (node P p.wire.val).ring p.values ⦃ B p.wire.val ⦄)) :
    draw.short.finish_primes_loop1 parts P own s ⦃ Frame A B (fun w => ∃ p ∈ parts.val, w = p.wire.val)
      (fun w => own = true ∧ ∃ p ∈ parts.val, w = p.wire.val) s ⦄ := by
  unfold draw.short.finish_primes_loop1
  refine loop.spec_decr_nat (fun z => z.1.val.length) (fun z => z.2.1 = own ∧ ∃ done, parts.val = z.1.val ++ done ∧
    Frame A B (fun w => ∃ p ∈ done, w = p.wire.val) (fun w => own = true ∧ ∃ p ∈ done, w = p.wire.val) s z.2.2) _ _ _ ?_
    ⟨rfl, [], by simp, (Frame.refl s).congr (by simp) (by simp)⟩
  rintro ⟨ps, _, t⟩ ⟨rfl, done, e, F⟩
  dsimp only at e F
  simp only [draw.short.finish_primes_loop1.body]
  step as ⟨o, ps', e1, e2⟩
  rcases List.eq_nil_or_concat' ps.val with c | ⟨L, p, c⟩
  · rw [c] at e1 e
    subst e1
    exact (spec_ok _).2 (by rwa [e])
  rw [c] at e1 e2 e
  rw [List.getLast?_concat] at e1
  rw [List.dropLast_concat] at e2
  subst e1
  obtain ⟨h1, h3, h4⟩ := h p (by simp [e])
  have a1 : p.wire.val < t.points.val.length := by rw [F.lengths.1, l1]; exact h1
  have a2 : p.wire.val < t.values.val.length := by rw [F.lengths.2, l2]; exact h1
  refine spec_bind (node_at p.wire h1) ?_
  rintro _ rfl
  refine spec_bind h3 fun d hd => ?_
  step as ⟨_, back, _, e3⟩
  split
  · rename_i yes
    refine spec_bind (node_at p.wire h1) ?_
    rintro _ rfl
    refine spec_bind (h4 yes) fun d1 hd1 => ?_
    step as ⟨_, back1, _, e4⟩
    exact ⟨yes.symm, ⟨p :: done, by simp [e, e2], (F.trans (Frame.both a1 a2 hd (by simp [e3]) hd1 (by simp [e4]))).congr
      (by simp [or_comm]) (by simp [yes, or_comm])⟩, by simp [e2, c]⟩
  · rename_i no
    exact (spec_ok _).2 ⟨by simpa using no, ⟨p :: done, by simp [e, e2], (F.trans (Frame.point a1 hd (by simp [e3]))).congr
      (by simp [or_comm]) (by simp [no])⟩, by simp [e2, c]⟩

/-- The sums of a short region of strings give the points and the values of its wires. -/
theorem finish_primes_spec (W : Words64) {aes streams} (S : Shaped P T r c₀) (hu : (region P r).unit = .Prime)
    (hc : (region P r).len.val < 2 ^ 39) (drawn : Slice Usize) (hd : nats drawn.val = readers P T r) (sum : draw.short.Sums)
    (hl : sum.wide.val.val.length = 2 * (region P r).len.val) (h : ∀ i < (region P r).len.val,
      ((sum.wide.val.val[i]!).val : Fp) = ∑ j ∈ inFamily k (region P r), weightP k j * stringAt aes k.terms.long (region P r) (keyAt streams j) i ∧
      (sum.own = true → ((sum.wide.val.val[(region P r).len.val + i]!).val : Fp) =
        ∑ j ∈ inFamily k (region P r), (stringAt aes k.terms.long (region P r) (keyAt streams j) i : Fp)))
    (s : store.Store) (l1 : s.points.val.length = P.nodes.val.length) (l2 : s.values.val.length = P.nodes.val.length) :
    draw.short.finish_primes P (region P r).len drawn sum s ⦃ Frame (PointsAt aes k streams P (region P r) c₀) (ValuesAt aes k streams P (region P r))
      (· ∈ readers P T r) (fun w => sum.own = true ∧ w ∈ readers P T r) s ⦄ := by
  have um := umax W
  unfold draw.short.finish_primes
  step as ⟨i, hi⟩
  step with fromElem_spec as ⟨v, hv⟩
  step as ⟨z, hz⟩
  refine spec_bind (parts_wide W core.marker.CopyU64 core.default.DefaultU64 rfl rfl drawn hd S.within false 1#usize (by simp) sum.own)
    fun ps ⟨m1, m2, m3⟩ => ?_
  step as ⟨i1, hi1⟩
  refine spec_bind (reduce_all i1 _ z (by omega) (by simp [hz, hv, hi, hi1])) fun run ⟨r1, r2⟩ => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
  refine spec_bind (spread_spec W _ ps.slice 0#usize _ 1#usize _ 0#usize _ (spread_fresh S.within m2 (m3 S.order.1)
    (PrimeSum (inFamily k (region P r)) (weightP k) fun j => pieceP aes k.terms.long (region P r) (keyAt streams j))) (by omega) (by simp; omega)
    (by simp [r1, hi1]) (by simp only [deref_val, r1]; omega) (by simp) le_rfl fun c hc o t ht _ => ?_) ?_
  · have hc : c ≤ 1 := hc
    have le := Nat.mul_le_mul_right (region P r).len.val hc
    rw [deref_val, PrimeSum]
    convert isP_mod (r2 (c * (region P r).len.val + t) (by omega)) using 1
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simpa [pieceP, hu] using (h t ht).1.symm
    · simpa [pieceP, hu] using ((h t ht).2 (o rfl)).symm
  rintro ⟨next, ps'⟩ sp
  have m1 : Marked P T r false (marks ps'.val) := sp.marks ▸ m1
  have has (w) : w ∈ readers P T r ↔ ∃ p ∈ ps'.val, w = p.wire.val := ⟨fun m => mem_marks.1 (m1.has m (by
    simpa [(S.primes w m).2.2 (.inr hu)] using placed m false)), fun ⟨p, c, e⟩ => e ▸ (m1.part c).1⟩
  simp only [uncurry_apply_pair]
  refine spec_mono (keep_short ⟨ps'⟩ sum.own s l1 l2 fun p hp => ?_) fun _ F => F.congr has fun w => and_congr_right fun _ => has w
  have m := m1.part hp
  have := prime_part (c₀ := c₀) (by simp) sp hp m ((S.primes _ m.1).1 (.inl hu) (by simp [m.2.1]))
  exact ⟨this.1, this.2.2⟩

end Refine.SeedEngine.Batch.Proof.Num
