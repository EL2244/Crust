import Refine.SeedEngineFirm.Proof.Account.Summary
/-! # The answer of a holder -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Account
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Book overTwo IsPile ArePiles PileOn Each IsBook)
open Refine.SeedEngine.Batch.Proof.Relay (branch_ok branch_err passed_on)
open Sheet (add_bytes byte_cast four_bytes rings_val lend lend' fits_spec)
open Refine.Mldsa (Gives)
open Sheet (kept_on rules)
variable {v : firm.account.shape.Shape} {s : Shape}

theorem idx_at {l : List ℕ} (h : l.Nodup) {k : ℕ} (hk : k < l.length) : l.idxOf l[k] = k := h.idxOf_getElem k hk
variable (W : Words64) (H : Prove.Piled) (h : IsShape v s)
include W H h
theorem put_values_spec {c p} (hc : ArePiles c p) (busy : Busy s p) (rings : Slice Ring) (hr : rings.val = s.rings.map (accountRings[·]!))
    (d veil : Slice store.Data) {y : List Vec} {m} {u : ℕ → Vec} (hd : y.length = (listed s).length ∧ Read (listed s) d.val y)
    (hv : AreFresh m (rings.val.map (·, 1)) veil.val u) (tv : ∀ k < s.rings.length, (u k).There) {st g z} (hg : Gives st (coinsAfter g) 0) (without)
    (hz : (deltas s (fun i => y[2 * s.rings.idxOf i]!) false g
      (fun i a => encode 2 accountRings[i]! ((a.add y[2 * s.rings.idxOf i + 1]!).add (u (s.rings.idxOf i)))) p).run = some z) :
    ∃ b, z = .ok b ∧ firm.account.holder.put_values (v, rings) c (d, veil) st without ⦃ o _ => bytes o.val = b ⦄ := by
  have := umax W
  rw [deltas_eq h] at hz
  obtain ⟨t, ht, rfl⟩ := map_some hz
  obtain ⟨nd, six, -⟩ := h.nodup
  obtain ⟨l1, l2⟩ := listed_at s
  have lr : rings.val.length = s.rings.length := by simp [hr]
  suffices a : firm.account.holder.put_values (v, rings) c (d, veil) st without ⦃ r => ∃ b, t = .ok b ∧ bytes r.1.val = b.1 ⦄ by
    obtain ⟨_, -, b, rfl, -⟩ := spec_imp_exists a
    exact ⟨_, rfl, spec_mono a fun _ ⟨_, e, c⟩ => by cases e; exact c⟩
  simp only [firm.account.holder.put_values, uncurry_apply_pair]
  refine spec_bind (elements_spec W rings (fun r hx => ?_) (by omega)) fun n _ => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (hr ▸ hx)
    exact (account_ok (h.ring_lt hi)).1
  unfold firm.account.holder.put_values_loop
  refine tried_loop s.rings _ _ (fun k (x : mldsa.keccak.Stream × alloc.vec.Vec U8) t => Gives x.1 (coinsAfter g) t.2 ∧ bytes x.2.val = t.1 ∧
    x.2.val.length ≤ 1312 * k) (fun t (r : alloc.vec.Vec U8 × _) => ∃ b, t = .ok b ∧ bytes r.1.val = b.1) rings.len (st, .with_capacity U8 n) _ (by simpa using lr)
    ⟨hg, rfl, by simp⟩ ht ?_ ?_
  · rintro k it it' ⟨st, o⟩ t z hk e ⟨a1, a2, a3⟩ hz
    dsimp only at a1 a2 a3
    simp only [firm.account.holder.put_values_loop.body, e, bind_tc_ok]
    refine spec_bind (h.ring_at k hk) fun i ⟨ei, hi⟩ => ?_
    obtain ⟨R, T, _, C, get, set, see, put, L⟩ := lanes W H i hi
    have ix : s.rings.idxOf i.val = k.val := ei ▸ idx_at nd hk
    obtain ⟨q1, q2⟩ := l2 _ hk
    have p1 := hd.2.2 (2 * k.val) (by omega)
    have p2 := hd.2.2 (2 * k.val + 1) (by omega)
    have p3 := hv.2 k.val (by rw [hv.1]; simpa [lr] using hk)
    have er : rings.val[k.val]! = C.whole := by rw [← L.ring, ei, hr, get_eq (by simpa using hk), List.getElem_map]
    rw [q1, ← ei, L.ring] at p1
    rw [q2, ← ei, L.ring] at p2
    rw [get_eq (l := List.map _ _) (by simpa [lr] using hk), List.getElem_map, ← get_eq, er, ← get_eq] at p3
    obtain ⟨b1, b2, -⟩ := L.carries.read (.inl rfl) p1.1 p1.2
    obtain ⟨c1, c2, -, c3⟩ := L.carries.read (.inl rfl) p2.1 p2.2
    obtain ⟨d1, d2, -, d3⟩ := L.carries.read (.inr rfl) p3 (tv _ hk)
    rw [← ei] at hz
    obtain ⟨x, j, rfl, hδ⟩ := L.delta (x := fun i => y[2 * s.rings.idxOf i]!) hi hc busy d.val[2 * k.val]! (.inl (ix ▸ b1))
      (fun ne c => by simp only [ix] at c; rw [c, if_neg ne] at b2; cases b2) a1 hz
    have ring {β} {f : Ring → Result β} {post} (hf : f C.whole ⦃ post ⦄) : (do let r ← Slice.index_usize rings k; f r) ⦃ post ⦄ :=
      spec_bind (Residue.slice_at_spec rings k (by omega)) fun _ e => by rw [e, er]; exact hf
    have ld : d.val.length = 2 * s.rings.length := by rw [hd.2.1, hd.1, l1]
    refine spec_bind (Usize.mul_spec (by simp; omega)) fun i1 e1 => spec_bind (Residue.slice_at_spec d i1 (by simp at e1; omega)) fun x1 f1 => ?_
    rw [f1, show i1.val = 2 * k.val from e1]
    refine spec_bind hδ fun ⟨w, st'⟩ ⟨w1, w2⟩ => spec_bind (Usize.mul_spec (by simp; omega)) fun i2 e2 => spec_bind (Usize.add_spec (by simp at e2 ⊢; omega))
      fun i3 e3 => spec_bind (Residue.slice_at_spec d i3 (by simp at e2 e3; omega)) fun x3 f3 => ?_
    rw [f3, show i3.val = 2 * k.val + 1 by simp at e2 e3; omega]
    refine ring (spec_bind (L.carries.shift _ _ _ _ w1 c1 c2) fun w3 g3 => spec_bind (Residue.slice_at_spec veil k (by rw [hv.1]; simpa [lr] using hk))
      fun x4 f4 => ring ?_)
    subst f4
    simp only [firm.account.holder.veiled, bind_assoc]
    refine kept_on rules.2.2.2.1 _ ?_
    simp only [Bool.false_eq_true, if_false]
    refine spec_bind (L.carries.shift _ _ _ _ g3 d1 (by rw [d2, List.length_zipWith, c2]; rfl)) fun w4 g4 => ring (spec_bind (L.carries.put o _ _ (.inl g4) (by omega)
      (by simp only [List.length_zipWith, List.length_singleton]; omega)) fun o' e' => (spec_ok _).2 ⟨_, rfl, w2, by rw [e', a2, ix, c3, d3, L.ring], ?_⟩)
    have l := congrArg List.length e'
    have := ringBytes_le L.carries.ring.1.ok 1
    simp only [bytes_length, List.length_append, L.carries.length, List.length_zipWith, c2, d2, List.length_singleton, min_self] at l
    dsimp only; omega
  · rintro it it' ⟨st, o⟩ t e ⟨-, a2, -⟩
    simp only [firm.account.holder.put_values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, t, rfl, a2⟩
omit H h in
theorem masks_in {d μ} (hd : Fresh s d μ) : ∀ i < 7, ∃ m p c ring, (ring = inputRings[i]! ∨ ring = widened inputRings[i]!) ∧
    IsVec m p ring c d[i]! (μ i) ∧ s.inputs[i]! ≤ c ∧ (i = 0 → c = s.inputs[0]!) ∧ (c ≠ 0 → (μ i).There) := fun i hi => by
  obtain ⟨m, h1, h2⟩ := hd.2 i hi
  refine ⟨m, m, _, _, .inr ?_, h1, ?_, fun c => by rw [c]; rfl, h2⟩
  · interval_cases i <;> rfl
  · rcases i with _ | i
    · exact le_rfl
    · rw [Nat.add_comm, ask_succ s (by omega)]; unfold Shape.at'; omega
omit h in
theorem answer_spec (O : Rosters) (B : Prove.Books) (M : Masks) {r b} (hr : IsRoster r b) (kid : Array U8 64#usize) (case x : Slice U8) (X : Ext) {aes}
    (hX : Aes X aes) {k a p y} (ha : IsSheet a p) (on : OnKeys k p) (hj : p.j < 32)
    (hy : (answered aes b k (bytes kid.val) (bytes case.val) (bytes x.val) p).run = some y) :
    firm.account.holder.answer r k kid case x a ⦃ z => Matches (fun a v => bytes a.val = v) z y ⦄ := by
  have := umax W
  have := sig_val
  have small : entries p.book < 2 ^ 30 := by have := on.2.2.2.1; omega
  have stop {α β : Type} {Q : α → β → Prop} {e : Abort} {y : Except Abort β} {f : Unit → Tried β} (h : ((throw e : Tried Unit) >>= f).run = some y) :
      (ok (.Err e) : Result (core.result.Result α Abort)) ⦃ z => Matches Q z y ⦄ := (spec_ok _).2 (Option.some.inj h ▸ rfl)
  unfold firm.account.holder.answer firm.account.holder.answered
  refine spec_bind (of_spec W B ha.book.1 ha.book.2.1 small) fun o ho => ?_
  rw [answered] at hy
  rcases e : shapeOf p.book with _ | s <;> rw [e] at ho hy <;> rcases o with v | c
  · cases ho
  · obtain rfl : c = .Order := ho
    simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 (Option.some.inj hy ▸ rfl)
  swap
  · cases ho
  replace ho : IsShape v s := ho
  have := ho.deep
  have := ho.levels
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (fits_spec ha _) fun f hf => ?_
  split
  swap
  · rw [Option.filter_some, if_neg (by simpa using fun c => absurd (hf.2 c) ‹_›)] at hy
    exact (spec_ok _).2 (Option.some.inj hy ▸ rfl)
  rw [Option.filter_some, if_pos (by simpa using hf.1 ‹_›)] at hy
  obtain ⟨_, z0, -⟩ | ⟨_, z0, hy⟩ := bind_some hy <;> cases lift_some z0
  simp only [bytes_length] at hy
  refine spec_bind (tail_spec W ho) fun n ⟨hn, lt⟩ => ?_
  step as ⟨i2, h2⟩
  split
  · rw [if_pos (.inl (by scalar_tac))] at hy; exact stop hy
  have len : x.val.length = s.tail + 4627 := by scalar_tac
  have lo : 131 + 64 * (s.levels + 2) ≤ s.tail := by unfold Shape.tail; omega
  step as ⟨u, hu⟩
  refine spec_bind (head_spec ho _) fun hd e0 => ?_
  step as ⟨u1, hu1⟩
  have e1 : u.val = u1.val ↔ ((bytes x.val).drop 1).take 2 = (s.head 0).drop 1 := by
    rw [← bytes_inj, hu, hu1, List.slice, bytes_take, bytes_drop, bytes_drop, to_slice_val, e0]; rfl
  rw [ne_of_eq _ (slice_eq u u1), bind_tc_ok]
  split
  · rename_i c
    rw [if_pos (.inr (mt e1.2 (by simpa using c)))] at hy; exact stop hy
  rename_i c
  rw [if_neg (not_or.2 ⟨not_not.2 len, not_not.2 (e1.1 (by simpa using c))⟩)] at hy
  refine spec_bind (tail_spec W ho) fun n' ⟨hn', _⟩ => ?_
  simp only [firm.account.holder.summed, uncurry_apply_pair, bind_assoc]
  refine spec_bind (upto_bytes x n' (by omega)) fun _ _ => spec_bind (summary_spec kid case _) fun _ _ => kept_on rules.2.2.1 _ ?_
  simp only [Bool.false_eq_true, if_false, bind_assoc]
  refine spec_bind (signed_spec W O hr kid case x) fun sg hs => ?_
  obtain ⟨c, z1, rfl⟩ | ⟨⟨j, sm⟩, z1, hy⟩ := bind_some hy <;> rw [lift_some z1] at hs <;> rcases sg with ⟨j', sm'⟩ | c'
  · cases hs
  · simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 hs
  swap
  · cases hs
  obtain ⟨-, rfl⟩ := Prod.mk.inj (show (j'.val, bytes sm'.val) = (j, sm) from hs)
  have ej : j = ((bytes x.val).getD 0 0).val := by
    have := lift_some z1
    unfold signedBy at this
    dsimp only at this
    split_ifs at this
    exact (Prod.mk.inj (Except.ok.inj this)).1.symm
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, lift]
  refine spec_bind (byte_at x _ (by simp; omega)) fun j0 hj0 => ?_
  have ej' : (UScalar.cast .Usize j0).val = j := by rw [U8.cast_Usize_val_eq, hj0, ej]; rfl
  have ea := ha.fixed.2.1
  dsimp only at hy
  split
  · rw [if_pos (.inl (by scalar_tac))] at hy; exact stop hy
  split
  · rw [if_pos (.inr (.inl (by scalar_tac)))] at hy; exact stop hy
  step as ⟨u2, hu2, lu2⟩
  refine spec_bind (form_spec ha) fun f' ef => ?_
  have e2 : u2.val = f'.val ↔ ((bytes x.val).drop 3).take 64 = rowsName p := by rw [← bytes_inj, hu2, List.slice, bytes_take, bytes_drop, ef]
  refine spec_bind (Pₘ := fun c => c = true ↔ u2.val ≠ f'.val) (by
    unfold Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.sameList
    rw [core.cmp.listEq_lawful _ fun _ _ => by simp]
    by_cases d : u2.val = f'.val <;> simp [d, Functor.map]) fun c hc => ?_
  split
  · rw [if_pos (.inr (.inr (mt e2.2 (hc.1 ‹_›))))] at hy; exact stop hy
  rw [if_neg (not_or.2 ⟨by scalar_tac, not_or.2 ⟨by scalar_tac, not_not.2 (e2.1 (not_not.1 (mt hc.2 ‹_›)))⟩⟩)] at hy
  step as ⟨i6, h6⟩
  refine spec_bind (digests_spec W x _ i6 (by simp; omega)) fun g ⟨g1, g2⟩ => ?_
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  have h9 : i9.val = 67 + 64 * (s.levels + 3) := by scalar_tac
  refine spec_bind (ends_in_spec W x ho i9 (by omega) (by omega)) fun en hen => ?_
  rw [h9] at hen
  obtain ⟨c, z2, rfl⟩ | ⟨l, z2, hy⟩ := bind_some hy <;> rw [show orElse _ (vectorsIn (listed s) _) = _ from lift_some z2] at hen <;> rcases en with d | c'
  · cases hen
  · simp only [branch_err, passed_on, bind_tc_ok]
    exact (spec_ok _).2 hen
  swap
  · cases hen
  have dig (i : Usize) (hi : i.val < s.levels + 3) : alloc.vec.Vec.index_usize g i ⦃ t => bytes t.val = ((bytes x.val).drop (67 + 64 * i.val)).take 64 ⦄ :=
    spec_mono (alloc.vec.Vec.index_usize_spec g i (by simp; omega)) fun t e => by rw [e, ← get_eq]; exact g2 _ (by omega)
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (ringsOf_spec W ho) fun rs hrs => spec_bind (dig _ (by simp)) fun g0 e0 => spec_bind (masks_spec W M X hX ho on.1 a.j g0) fun μ hμ => ?_
  rw [e0, ea, ← deref_val μ, show (0#usize).val = 0 from rfl] at hμ
  obtain ⟨len', ent⟩ := enter_spec W H B ha.book.1 ha.book.2.1 (shape_blocks e).2 μ.deref hμ.1 (masks_in W hμ)
  have same := same_enter ha.book.2.1 len' (sixOf fun i => maskOf aes k p.j (((bytes x.val).drop (67 + 64 * 0)).take 64) s.asks (1 + i))
  refine spec_bind (lasts_spec W H ho _ hμ) fun last hl => spec_bind ent fun bk hb => spec_bind (dig _ (by simp)) fun g1' e1' => spec_bind (coins_spec g1') fun st hst => ?_
  obtain ⟨c, z3, rfl⟩ | ⟨first, z3, hy⟩ := bind_some hy <;> obtain ⟨q, z4, hw⟩ := weigh_spec W B hb (same.ok ha.book.2.1) (same.closed ha.book.2.2.1)
    ((shape_blocks e).1.trans (by rw [Book.blocks, Book.blocks, same.sizes])) (e1' ▸ hst) last hl a.without z3 <;> cases z4
  refine spec_bind hw fun ⟨c, _⟩ ⟨w1, w2⟩ => ?_
  obtain ⟨c', z5, rfl⟩ | ⟨c', z5, hy⟩ := bind_some hy <;> refine spec_bind (fold_levels_spec W H ho w1 w2 μ.deref g.deref
    (g := fun i => ((bytes x.val).drop (67 + 64 * i)).take 64) hμ (by rw [deref_val]; exact ⟨by omega, g2⟩) z5) ?_ <;> rintro ⟨r3, c1⟩ f1
  · obtain rfl : r3 = _ := f1
    simp only [branch_err, passed_on, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  obtain ⟨rfl, f5, f6⟩ := f1
  have six := ho.nodup.2.1
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind ((M W X aes hX k a.j sm' on.1).2 rs.deref (by omega) (fun t ht => ?_) (by simp [hrs, cap_eq]; omega)) fun veil hveil => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (by rwa [deref_val, hrs] at ht)
    exact (account_ok (ho.ring_lt hi)).2.1
  step as ⟨i10, h10⟩
  refine spec_bind (dig i10 (by omega)) fun g4 e4 => spec_bind (coins_spec g4) fun dr hdr => ?_
  rw [e4, show i10.val = s.levels + 2 by omega] at hdr
  rw [ea, ← deref_val veil] at hveil
  obtain ⟨out, rfl, he⟩ := put_values_spec W H ho f5 f6 rs.deref (by rwa [deref_val]) d.deref veil.deref (by rw [deref_val]; exact hen) hveil
    (fun t ht => by simp only [veilOf, freshOf]; rw [if_neg (by simp [hrs, ht])]; exact combine_there) hdr a.without (by rw [deref_val, hrs]; exact hy)
  exact spec_bind he fun ⟨o, _⟩ e => spec_bind (ct.open_slice_spec _ _) fun _ _ => (spec_ok _).2 e

end Refine.SeedEngineFirm.Proof.Account
