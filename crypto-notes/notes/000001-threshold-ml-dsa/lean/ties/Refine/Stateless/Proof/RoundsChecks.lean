import Refine.Stateless.Proof.RoundsTags
import Refine.Stateless.Proof.LinkGot
import Refine.Nunatak.Proof.CheckGf
import Refine.Stateless.Proof.Verdict
/-! # The checks that end steps 1 to 5: the verdicts on both proofs, and the MAC on the masks -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions Classical nunatak_stateless
open Refine.Nunatak (gf gfOf fieldAt fieldBytes)
open Refine.Nunatak.Gf Refine.Nunatak.Check

theorem field_spec (x : Slice U8) (h : x.val.length = 32) : nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes x ⦃ r =>
    ∃ y, r = some y ∧ gf y = gfOf (number (bytes x.val)) ⦄ :=
  spec_mono (gf_from_bytes_spec x h) fun _ ⟨y, e, n⟩ => ⟨y, e, by rw [← n]; rfl⟩
/-- A field of n bytes that a reader takes. -/
theorem taken {N : Usize} {x : Slice U8} {a a' : Usize} {n : ℕ} {r : Res (Std.Array U8 N)}
    (h : Got x a (take n) (fun k y => bytes k.val = y) r a') (ha : a.val ≤ x.val.length) :
    if a.val + n ≤ x.val.length then ∃ k, r = .Ok k ∧ bytes k.val = ((bytes x.val).drop a.val).take n ∧ a'.val = a.val + n
    else r = .Err .Malformed := by
  have l : (rest x a).length = x.val.length - a.val := by simp
  rcases h with ⟨v, w, rfl, e, hv, l₁, l₂⟩ | ⟨rfl, e⟩ <;> simp only [take, StateT.run, cut, l] at e
  · split_ifs at e with c
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Option.some.inj e)
    subst e₁
    have := congrArg List.length e₂
    simp only [List.length_drop, bytes_length] at this
    rw [if_pos (by omega)]
    exact ⟨v, rfl, hv, by omega⟩
  · split_ifs at e with c
    rw [if_neg (by omega)]
theorem number_zeros (n : ℕ) : number (List.replicate n (0 : Fin 256)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, number_cons, ih]; rfl
/-- Block b of the data, padded with zeros. -/
theorem block_spec (d : Slice U8) (y : Std.Array U8 32#usize) (b : Usize) (h : 32 * b.val + 32 < 2 ^ 31) :
    link.eta_mac_loop0_loop0 ⟨0#usize, 32#usize⟩ d y b ⦃ r => number (bytes r.val) = number (((bytes d.val).drop (32 * b.val)).take 32) ⦄ := by
  have := usize_big
  unfold link.eta_mac_loop0_loop0
  refine spec_mono (fill_loop _ (fun j c => c = d.val.getD (32 * b.val + j) 0#u8) _ _ y (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi en _ _
    have hi : i.val < 32 := hi
    simp only [link.eta_mac_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (Pₘ := fun c => c = d.val.getD (32 * b.val + i.val) 0#u8) ?_ fun c ec => ?_
    · split
      · step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨c, ec⟩
        rw [ec, List.getD_eq_getElem _ _ (by scalar_tac)]
        congr 1; scalar_tac
      · exact (spec_ok _).2 (List.getD_eq_default _ _ (by scalar_tac)).symm
    refine spec_bind (Array.update_spec x i c (by simp; omega)) fun a ea => (spec_ok _).2 ?_
    rw [ea, ec]
  · intro it it' x en
    simp only [link.eta_mac_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · intro r hr
    have lr : r.val.length = 32 := r.property
    set t := ((bytes d.val).drop (32 * b.val)).take 32 with ht
    have lt : t.length = min 32 (d.val.length - 32 * b.val) := by simp [ht]
    have e : bytes r.val = t ++ List.replicate (32 - t.length) 0 := by
      refine List.ext_getElem (by simp [lr]; omega) fun j h₁ h₂ => ?_
      have hj : j < 32 := by simpa [lr] using h₁
      have := hr.1 j (by simp) hj
      rw [getElem!_pos r.val j (by omega)] at this
      simp only [bytes, List.getElem_map, this, List.getElem_append, List.getElem_replicate]
      split
      · rw [List.getD_eq_getElem _ _ (by omega)]; simp [ht, bytes]
      · rw [List.getD_eq_default _ _ (by omega)]; rfl
    rw [e, Nunatak.number_append, number_zeros]; simp
theorem field_bytes : check.FIELD_BYTES.val = 32 := by simp [global_simps]
theorem pair_from_spec (x : Slice U8) (h : x.val.length = 64) : check.pair_from x ⦃ r =>
    ∃ a b, r = .Ok (a, b) ∧ gf a = fieldAt (bytes x.val) 0 ∧ gf b = fieldAt (bytes x.val) 32 ⦄ := by
  have f := field_bytes
  unfold check.pair_from
  step as ⟨i, ei⟩
  rw [if_neg (by simp; scalar_tac)]
  step as ⟨s, es, ls⟩
  refine spec_bind (field_spec s (by scalar_tac)) ?_
  rintro _ ⟨a, rfl, ha⟩
  step as ⟨t, et, lt⟩
  refine spec_bind (field_spec t (by scalar_tac)) ?_
  rintro _ ⟨b, rfl, hb⟩
  refine (spec_ok _).2 ⟨a, b, rfl, ?_, ?_⟩
  · rw [ha, es, fieldAt, f]; simp [List.slice, bytes_take]
  · rw [hb, et, fieldAt, f, List.take_of_length_le (by simp [h]), bytes_drop]
theorem read_verdict_spec (x : Slice U8) : party.read_verdict x ⦃ r => if x.val.length = 128 then ∃ a b v, r = .Ok ((a, b), v) ∧
    gf a = fieldAt (bytes x.val) 0 ∧ gf b = fieldAt (bytes x.val) 32 ∧ bytes v.val = (bytes x.val).drop 64
    else r = .Err .Malformed ⦄ := by
  have f := field_bytes
  unfold party.read_verdict
  step as ⟨i, ei⟩
  have ei : i.val = 64 := by omega
  step as ⟨y, a, h⟩
  rw [ei] at h
  split_ifs at h with c
  · obtain ⟨s, rfl, es, ea⟩ := h
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (pair_from_spec s (by rw [es]; simp at c ⊢; omega)) ?_
    rintro _ ⟨u, v, rfl, hu, hv⟩
    simp only [branch_ok, bind_tc_ok]
    step with got_view x a (by simp at c ea; omega) as ⟨w, a', hw⟩
    have hw := taken hw (by simp at c ea; omega)
    have ea : a.val = 64 := by simpa using ea
    split_ifs at hw with d
    · obtain ⟨k, rfl, hk, ea'⟩ := hw
      simp only [branch_ok, bind_tc_ok]
      split
      · rename_i g
        exact (spec_ok _).2 (by rw [if_neg (by simp at g; scalar_tac)])
      · rename_i g
        have l : x.val.length = 128 := by simp at g; scalar_tac
        refine (spec_ok _).2 ?_
        rw [if_pos l]
        refine ⟨u, v, k, rfl, ?_, ?_, by rw [hk, ea, List.take_of_length_le (by simp [l])]⟩
        · rw [hu, es]; simp [fieldAt, bytes_take, List.take_take]
        · rw [hv, es]; simp [fieldAt, bytes_take, List.drop_take, List.take_take]
    · subst hw
      simp only [branch_err, try_err, bind_tc_ok]
      exact (spec_ok _).2 (by rw [if_neg (by omega)])
  · rw [h.1]
    simp only [branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [if_neg (by simp at c; omega)])
variable [nunatak_stateless.Ext] {T : Streams} {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys}
theorem verdict_hash_spec (D : Draws T) (kd pv : Std.Array U8 64#usize) (c : Slice U8) (h : c.val.length < 2 ^ 30) :
    party.verdict_hash kd pv c ⦃ r =>
      bytes r.val = .ofFn (T.view (ascii "verdict") (bytes kd.val ++ bytes pv.val ++ str8 (bytes c.val))) ⦄ := by
  have := usize_big
  unfold party.verdict_hash
  simp only [lift, bind_tc_ok, alloc.vec.Vec.with_capacity]
  step as ⟨a, ea⟩
  have la : a.val.length = 64 := by simpa using congrArg List.length ea
  step as ⟨b, eb⟩
  have lb : b.val.length = 128 := by simpa [la] using congrArg List.length eb
  step as ⟨d, ed⟩
  have ld : d.val.length = 136 + c.val.length := by have := congrArg List.length ed; simp [lb] at this; omega
  refine spec_mono (D.view _ _ (brief (by simp)) (brief (by rw [deref_val]; omega))) fun r hr => ?_
  rw [hr, deref_val, ed, eb, ea]
  congr 2
  simp [str8]
theorem coins_used_spec (D : Draws T) (kd : Std.Array U8 64#usize) (c : Slice U8) (h : c.val.length < 2 ^ 30) :
    party.coins_used kd c ⦃ r => bytes r.val = .ofFn (T.view (ascii "coins-used") (bytes kd.val ++ str8 (bytes c.val))) ⦄ := by
  have := usize_big
  unfold party.coins_used
  simp only [lift, bind_tc_ok]
  exact keyed_view (Q := fun p x r => bytes r.val = .ofFn (T.view p x)) D.view kd c _ (brief (by simp)) (by omega) (by omega)
theorem verdicts (D : Draws T) (hk : HoldsKeys K e k) (r : party.Run) (p : Std.Array Buf 3#usize)
    (h₁ : r.other_coins.val.length < 2 ^ 30) (h₂ : r.dealer_coins.val.length < 2 ^ 30) : let d := bytes (p.val[0]!).val
    let o := bytes (p.val[if r.role = .First then 2 else 1]!).val
    party.Run.verdicts r k p = ok (if d.length ≠ 128 ∨ o.length ≠ 128 then .Err .Malformed else
      if (d.drop 64 = .ofFn (T.view (ascii "verdict") (K.Z.kd ++ bytes r.other_view.val ++ str8 (bytes r.other_coins.val))) ∧
          fieldAt d 0 * gf r.other_pair.1 = fieldAt d 32 + gf r.other_pair.2) ∧
        o.drop 64 = .ofFn (T.view (ascii "coins-used") (K.Z.kd ++ str8 (bytes r.dealer_coins.val))) ∧
          gf r.dealer_pair.1 * fieldAt o 0 = gf r.dealer_pair.2 + fieldAt o 32
      then .Ok () else .Err .Proof, r) := by
  intro d o
  obtain ⟨j, i, eo, hi, ho⟩ : ∃ j i : Usize, party.Run.other r = ok (j, i) ∧ i.val < 3 ∧ o = bytes (p.val[i.val]!).deref.val := by
    rw [other_eq]
    by_cases c : r.role = .First <;> simp only [o, c, if_true, if_false, deref_val] <;> exact ⟨_, _, rfl, by simp, rfl⟩
  have hd : d = bytes (p.val[(0#usize).val]!).deref.val := by rw [deref_val]; rfl
  have other (a b : nunatak.field.Gf256) (v : Std.Array U8 64#usize) : party.Run.other_proof_fails r k (a, b) v ⦃ y => y.val = 0 ↔
      bytes v.val = .ofFn (T.view (ascii "verdict") (K.Z.kd ++ bytes r.other_view.val ++ str8 (bytes r.other_coins.val))) ∧
        gf a * gf r.other_pair.1 = gf b + gf r.other_pair.2 ⦄ := by
    unfold party.Run.other_proof_fails
    step with verdict_hash_spec D k.kd r.other_view r.other_coins.deref (by rwa [deref_val]) as ⟨w, ew⟩
    rw [deref_val, hk.me.2.1] at ew
    refine spec_bind (differs_spec _ _) fun c hc => ?_
    rw [← ew, ← hc]
    exact spec_bind (misses_spec _ _ _ _) fun y hy => (spec_ok _).2 (by rw [or_zero, hy])
  have dealer (a b : nunatak.field.Gf256) (v : Std.Array U8 64#usize) : party.Run.dealer_proof_fails r k (a, b) v ⦃ y => y.val = 0 ↔
      bytes v.val = .ofFn (T.view (ascii "coins-used") (K.Z.kd ++ str8 (bytes r.dealer_coins.val))) ∧
        gf r.dealer_pair.1 * gf a = gf r.dealer_pair.2 + gf b ⦄ := by
    unfold party.Run.dealer_proof_fails
    step with coins_used_spec D k.kd r.dealer_coins.deref (by rwa [deref_val]) as ⟨w, ew⟩
    rw [deref_val, hk.me.2.1] at ew
    refine spec_bind (differs_spec _ _) fun c hc => ?_
    rw [← ew, ← hc]
    simp only [bind_tc_ok, role_eq]
    split
    · exact spec_bind (misses_spec _ _ _ _) fun y hy => (spec_ok _).2 (by rw [or_zero, hy])
    · exact spec_bind (misses_spec _ _ _ _) fun y hy => (spec_ok _).2 (by rw [or_zero, hy, mul_comm, add_comm])
  refine eq_of_spec ?_
  unfold party.Run.verdicts
  simp only [eo, bind_tc_ok, Std.uncurry_apply_pair, at_eq p 0#usize (by simp), at_eq p i hi]
  refine spec_bind (read_verdict_spec _) fun y hy => ?_
  rw [← bytes_length, ← hd] at hy
  split_ifs at hy with c
  · obtain ⟨a, b, v, rfl, ha, hb, hv⟩ := hy
    simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (other a b v) fun b₁ e₁ => spec_bind (read_verdict_spec _) fun y hy => ?_
    rw [← bytes_length, ← ho] at hy
    split_ifs at hy with c'
    · obtain ⟨a', b', v', rfl, ha', hb', hv'⟩ := hy
      simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (dealer a' b' v') fun b₂ e₂ => ?_
      simp only [c, c', ne_eq, not_true_eq_false, or_self, if_false, ← ha, ← hb, ← hv, ← ha', ← hb', ← hv', ← e₁, ← e₂]
      have z : (b₁ ||| b₂ = 0#u64) ↔ b₁.val = 0 ∧ b₂.val = 0 := by rw [← or_zero, UScalar.eq_equiv]; rfl
      simp only [lift, bind_tc_ok, ct.open, decide_eq_true_eq, z]
      split <;> simp
    · subst hy
      simp [branch_err, try_err, c']
  · subst hy
    simp [branch_err, try_err, c]

theorem eta_mac_spec (D : Draws T) (s : Std.Array U8 32#usize) (v : Std.Array U8 64#usize) (d : Slice U8)
    (h : d.val.length < 2 ^ 30) : link.eta_mac s v d ⦃ r => bytes r.val = etaTag T (bytes s.val) (bytes v.val) (bytes d.val) ⦄ := by
  have := usize_big
  unfold link.eta_mac etaTag
  simp only [lift, bind_tc_ok]
  refine spec_bind (D.prf _ _ _ (brief (by simp)) (brief (by simp))) fun st hs => ?_
  simp only [Std.Array.val_to_slice] at hs
  change Mldsa.Gives st (T.prf (bytes s.val) (ascii "eta-mac") (bytes v.val)) 0 at hs
  generalize T.prf _ _ _ = f at hs ⊢
  step with gf_draw_spec st f 0 hs as ⟨δ, s1, eδ, h1⟩
  step with gf_draw_spec s1 f _ h1 as ⟨β, s2, eβ⟩
  step with gf_zero_spec as ⟨z, ez⟩
  rw [← eδ, ← eβ, bytes_length]
  refine spec_bind (Pₘ := fun n => n.val = (d.val.length + 31) / 32) ?_ fun n hn => ?_
  · exact spec_mono (Rust.roundUp_spec _ _ (by simp)) fun r hr => by scalar_tac
  refine spec_bind (Pₘ := fun u => gf u =
    (List.range n.val).foldl (fun s j => (s + fieldAt (bytes d.val) (32 * j)) * gf δ) 0) ?_ fun u eu => ?_
  · unfold link.eta_mac_loop0
    refine index_loop _ (fun b (y : nunatak.field.Gf256 × Std.Array U8 32#usize) => gf y.1 =
      (List.range b).foldl (fun s j => (s + fieldAt (bytes d.val) (32 * j)) * gf δ) 0) _ _ _ _ (by simp) ez ?_ ?_
    · rintro b it it' ⟨x, y⟩ hb en hx
      simp only [link.eta_mac_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift]
      refine spec_bind (block_spec d y b (by omega)) fun y' ey => ?_
      refine spec_bind (field_spec _ (by simp)) ?_
      rintro _ ⟨w, rfl, ew⟩
      step with gf_zero_spec as ⟨g⟩
      step with gf_add_spec as ⟨g2, e2⟩
      step with gf_mul_spec as ⟨g3, e3⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.foldl_append, ← show gf x = _ from hx, e3, e2]
      exact congrArg (fun t => (gf x + t) * gf δ) (ew.trans (congrArg gfOf (by rw [Std.Array.val_to_slice, ey])))
    · rintro it it' ⟨x, y⟩ en hx
      simp only [link.eta_mac_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Array.to_slice_mut]
  rw [if_pos (by simp)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [List.slice])) fun s6 e6 => ?_
  refine spec_bind (field_spec _ (by simp)) ?_
  rintro _ ⟨w, rfl, ew⟩
  step with gf_zero_spec as ⟨g0⟩
  step with gf_add_spec as ⟨g2, e2⟩
  step with gf_mul_spec as ⟨g3, e3⟩
  step with gf_add_spec as ⟨g4, e4⟩
  refine spec_bind (gf_to_bytes_spec g4 _ (by simp)) fun o eo => (spec_ok _).2 ?_
  have lo : o.val.length = 32 := by simpa using congrArg List.length eo
  rw [Array.from_slice_val _ _ lo, eo, ← hn, ← eu, fieldBytes, ← gfCode_gf, e4, e3, e2]
  have : gf w = gfOf d.val.length := by
    have e8 : bytes s6.val = le 8 d.val.length := by
      rw [e6, Std.Array.val_to_slice, u64_to_le, UScalar.cast_val_eq, Slice.len_val,
        Nat.mod_eq_of_lt (show d.length < 2 ^ UScalarTy.U64.numBits from h.trans (by norm_num [UScalarTy.numBits]))]
    have l8 : s6.val.length = 8 := by simpa using congrArg List.length e8
    rw [ew, Std.Array.val_to_slice, Array.from_slice_val _ _ (by simp)]
    congr 1
    have : ((Std.Array.repeat 32#usize 0#u8).to_slice.val.setSlice! 0 s6.val) = s6.val ++ List.replicate 24 0#u8 := by
      simp [List.setSlice!, l8]
    simp only [Slice.from_val, this, bytes_append, Nunatak.number_append, e8, number_le]
    rw [show bytes (List.replicate 24 0#u8) = List.replicate 24 0 from rfl, number_zeros, Nat.mod_eq_of_lt (by omega)]
    simp
  simp only [core.option.Option.unwrap_or, this]
theorem masks (D : Draws T) (r : party.Run) (x : Slice U8) (y r') (hx : x.val.length < 2 ^ 30)
    (h : party.Run.unmask r k x = ok (y, r')) : let n := 8 * (r.adder.plan.top.val * r.words.val)
    let seed := k.seeds.val[(r.parties.val[if r.role = .First then 2 else 1]!).val]!
    (x.val.length ≠ n + 32 → y = .Err .Malformed) ∧ (x.val.length = n + 32 →
      (bytes x.val).drop n ≠ etaTag T (bytes seed.val) (bytes r.top_view.val) ((bytes x.val).take n) → y = .Err .Tag) := by
  intro n seed
  suffices Part (party.Run.unmask r k x) fun y => (x.val.length ≠ n + 32 → y.1 = .Err .Malformed) ∧ (x.val.length = n + 32 →
    (bytes x.val).drop n ≠ etaTag T (bytes seed.val) (bytes r.top_view.val) ((bytes x.val).take n) → y.1 = .Err .Tag) from this _ h
  obtain ⟨j, i, eo, hj⟩ : ∃ j i : Usize, party.Run.other r = ok (j, i) ∧ seed = k.seeds.val[j.val]! := by
    rw [other_eq]
    by_cases c : r.role = .First <;> simp only [seed, c, if_true, if_false] <;> exact ⟨_, _, rfl, rfl⟩
  unfold party.Run.unmask
  simp only [eo, bind_tc_ok, Std.uncurry_apply_pair, adder.Adder.impl.plan]
  refine Part.use (mul_part _ _) fun _ e₁ => Part.use (mul_part _ _) fun m e₂ => ?_
  have em : m.val = n := by rw [e₂, e₁]; rfl
  refine Part.use (Part.of_spec (read_spec x 0#usize m)) fun ⟨y, a⟩ h => Part.pair ?_
  simp only [uncurry'_pair, em, show (0#usize).val = 0 from rfl, zero_add, List.drop_zero] at h ⊢
  split_ifs at h with c
  swap
  · rw [h.1]; simp only [branch_err, try_err, bind_tc_ok]
    exact Part.ret ⟨fun _ => rfl, fun l => by omega⟩
  obtain ⟨s, rfl, es, ea⟩ := h
  simp only [branch_ok, bind_tc_ok]
  refine Part.use (Part.of_spec (got_key x a (by omega))) fun ⟨z, a'⟩ h => Part.pair ?_
  have h := taken h (by omega)
  split_ifs at h with d
  swap
  · dsimp only at h ⊢
    rw [h]; simp only [branch_err, try_err, bind_tc_ok]
    exact Part.ret ⟨fun _ => rfl, fun l => by omega⟩
  obtain ⟨t, rfl, et, ea'⟩ := h
  simp only [branch_ok, bind_tc_ok]
  refine Part.ite (fun g => Part.ret ⟨fun _ => rfl, fun l => by simp at g; scalar_tac⟩) fun g => ?_
  have l : x.val.length = n + 32 := by simp at g; scalar_tac
  refine Part.bind fun w ew => ?_
  obtain rfl : w = seed := by
    by_cases b : j.val < 4
    · rw [at_eq k.seeds j b] at ew; rw [hj]; exact (Result.ok_injective ew).symm
    · have l4 : k.seeds.val.length = 4 := k.seeds.property
      simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, List.getElem?_eq_none (l4 ▸ Nat.le_of_not_lt b)] at ew
      have := congrArg Result.match ew
      simp at this
  refine Part.use (Part.of_spec (eta_mac_spec D _ _ s (by rw [es]; simp; omega))) fun u eu => ?_
  simp only [lift, bind_tc_ok]
  refine Part.use (Part.of_spec (code_same_spec _ _)) fun b hb => Part.ite (fun c => ?_) fun _ =>
    Part.ret ⟨fun g => absurd l g, fun _ _ => rfl⟩
  refine fun y _ => ⟨fun g => absurd l g, fun _ g => (g ?_).elim⟩
  have := hb.1 c
  simp only [Std.Array.val_to_slice] at this
  rw [← bytes_take, ← es, ← eu, this, et, ea, List.take_of_length_le (by simp; omega)]

end Refine.Stateless.Round
