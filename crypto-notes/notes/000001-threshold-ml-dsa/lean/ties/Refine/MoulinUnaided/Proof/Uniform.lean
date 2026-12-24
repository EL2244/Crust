import Refine.MoulinUnaided.Proof.CoreStream
import Refine.MoulinUnaided.Proof.Scalar
import Refine.MoulinUnaided.Statement.Dealing
/-! # src/hash.rs: uniform values from a stream, by rejection -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc
variable [X : Ext] {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m : ℕ} {b : U32}

omit X in
theorem start_mut {T : Type} {N : Usize} (a : Std.Array T N) (e : Usize) (h : e.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) a ⟨e⟩
      ⦃ r => r.1.val = a.val.take e.val ∧ ∀ s : Slice T, s.val.length = e.val → (r.2 s).val = s.val ++ a.val.drop e.val ⦄ := by
  have ha : a.val.length = N.val := a.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [if_pos (by simpa [ha] using h)]
  simp only [bind_tc_ok]
  refine (spec_ok _).2 ⟨by simp [List.slice], fun s hs => ?_⟩
  have : (a.val.setSlice! 0 s.val) = s.val ++ a.val.drop e.val := by
    simp [List.setSlice!, hs, ha, h, List.take_of_length_le hs.le]
  simp [Array.from_slice, this, hs, ha, h]
omit X in
theorem candidate_loop (a : Array U8 8#usize) :
    hash.candidate_loop ⟨0#usize, 8#usize⟩ a 0#u64 ⦃ x => x.val = number (bytes a.val) ⦄ := by
  have len : a.val.length = 8 := a.property
  unfold hash.candidate_loop
  refine index_loop _ (fun i (x : U64) => x.val = number ((bytes a.val).take i)) _ _ _ _ (by decide) rfl ?_ ?_
  · intro i it it' x hi e h
    have hi : i.val < 8 := hi
    have lt := number_lt ((bytes a.val).take i.val)
    rw [← h, List.length_take, bytes_length, len, Nat.min_eq_left hi.le, show 256 = 2 ^ 8 from rfl, ← pow_mul] at lt
    simp only [hash.candidate_loop.body, e, bind_tc_ok, secret_deref, Std.lift]
    step as ⟨y, hy⟩
    step as ⟨k, hk⟩
    step as ⟨z, hz⟩
    have cy : (UScalar.cast .U64 y).val = y.val := by scalar_tac
    have fit : y.val * 2 ^ k.val < U64.size := by
      have : 2 ^ k.val ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
      have : y.val * 2 ^ k.val ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by scalar_tac) this
      rw [U64.size_eq]; omega
    rw [cy, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit] at hz
    refine ⟨_, rfl, ?_⟩
    rw [Scalar.or_high (hk ▸ lt) hz, List.take_succ_eq_append_getElem (by rw [bytes_length]; omega), number, List.map_append,
      Nat.ofDigits_append, ← number, ← h, List.length_map, List.length_take_of_le (by rw [bytes_length]; omega), hk, pow_mul]
    simp [bytes, hy, Nat.mul_comm]
  · intro it it' x e h
    simp only [hash.candidate_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [List.take_of_length_le (by rw [bytes_length, len]; rfl)] at h⟩
theorem candidate_spec (hb : I.BITS = ok b) (b1 : 1 ≤ b.val) (b64 : b.val ≤ 64) {s f} (h : Yields s f) :
    hash.candidate I s ⦃ r => r.1.val = word b.val f 0 ∧ Yields r.2 (f.past ((b.val + 7) / 8)) ⦄ := by
  unfold hash.candidate
  simp only [secret_new, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, hb, Std.lift, bind_tc_ok,
    Std.uncurry_apply_pair]
  have cb : (UScalar.cast .Usize b).val = b.val := by scalar_tac
  step as ⟨i2, h2⟩
  step as ⟨w, hw⟩
  rw [h2, cb] at hw
  refine spec_bind (start_mut _ w (by show _ ≤ 8; omega)) ?_
  rintro ⟨t, back⟩ ⟨ht, hback⟩
  have tl : t.val.length = w.val := by rw [show t.val = _ from ht]; simp; omega
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (fill_yields h t) ?_
  rintro ⟨s1, t1⟩ ⟨e1, y1⟩
  rw [tl] at e1 y1
  have l1 : t1.val.length = w.val := by rw [← bytes_length, show bytes t1.val = _ from e1]; simp [moulin_core.Xof.first]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (candidate_loop _) fun x hx => ?_
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  refine ⟨?_, hw ▸ y1⟩
  have top : i6.val = 2 ^ b.val - 1 := by
    have e : 2 ^ 64 = 2 ^ b.val * 2 ^ i5.val := by rw [← pow_add]; congr 1; omega
    have p1 := Nat.two_pow_pos b.val; have p2 := Nat.two_pow_pos i5.val
    rw [h6, Nat.shiftRight_eq_div_pow, show U64.rMax = 2 ^ 64 - 1 from rfl, e]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.sub_mul]; omega
    · rw [Nat.sub_add_cancel p1]; have := Nat.mul_pos p1 p2; omega
  rw [Scalar.and_low top, hx, hback t1 l1, bytes_append, show bytes t1.val = _ from e1, word, ← hw]
  congr 1
  have z : bytes ((Array.repeat 8#usize 0#u8).val.drop w.val) = List.replicate (8 - w.val) 0 := by
    rw [bytes_drop, show bytes (Array.repeat 8#usize 0#u8).val = List.replicate 8 0 from rfl, List.drop_replicate]
  rw [z, number_zeros, number, moulin_core.Xof.first, List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  simp [Function.comp_def]

/-- The values that draw gives, or the abort Draw, and the stream that remains. -/
def Uniform (I : moulin_core.field.Scalar (UScalar ty)) (m : ℕ) : Prop := ∀ s f (count : Usize) n, Yields s f →
  count.val = n → n ≤ 2 ^ 30 → hash.uniform I s count ⦃ r => Yields r.2 (afterDraw m n f) ∧ match draw m n f with
    | some x => ∃ v, r.1 = .Ok v ∧ Below m v.val x
    | none => r.1 = .Err .Draw ⦄
omit X in
theorem kept_succ (j : ℕ) (f : Stream) :
    kept m (j + 1) f = kept m j f ++ if word (bitsOf m) f j < m then [word (bitsOf m) f j] else [] := by
  simp only [kept, List.range_succ, List.map_append, List.filter_append, List.map_singleton, List.filter_cons]
  split_ifs <;> simp_all
omit X in
theorem kept_prefix {i j : ℕ} (h : i ≤ j) (f : Stream) : kept m i f <+: kept m j f := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [kept_succ]; exact ih.trans (List.prefix_append _ _)
theorem uniform_of [NeZero m] (L : ScalarLaws I m) (hb : I.BITS = ok b) (e : b.val = bitsOf m) (b1 : 1 ≤ b.val) (b64 : b.val ≤ 64) :
    Uniform I m := by
  intro s f count n h hn small
  unfold hash.uniform hash.uniform_loop
  simp only [secret_new, secret_deref, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨room, hr⟩
  refine spec_bind (loop.spec_decr_nat (fun x => x.2.2.val)
    (fun (x : moulin_core.hash.Stream × alloc.vec.Vec (UScalar ty) × Usize) => ∃ j, x.2.2.val + j = 2 * n + 1024 ∧
      Yields x.1 (f.past ((b.val + 7) / 8 * j)) ∧ nats x.2.1.val = kept m j f ∧ x.2.1.val.length ≤ n ∧
      ∀ k < j, (kept m k f).length < n)
    (fun y => ∃ j ≤ 2 * n + 1024, nats y.2.val = kept m j f ∧ (y.2.val.length = n ∨ j = 2 * n + 1024 ∧ y.2.val.length < n) ∧
      Yields y.1 (f.past ((b.val + 7) / 8 * j)) ∧ ∀ k < j, (kept m k f).length < n) _ _ ?_
    ⟨0, by dsimp only; omega, by rw [show f.past _ = f from funext fun _ => by simp [moulin_core.Xof.past]]; exact h, rfl, Nat.zero_le _, nofun⟩) ?_
  · rintro ⟨t, v, r⟩ ⟨j, h1, h2, h3, h4, h6⟩
    dsimp only at h1 h2 h3 h4
    have now : (kept m j f).length = v.val.length := by rw [← h3]; simp [nats]
    simp only [hash.uniform_loop.body, secret_deref, bind_tc_ok]
    split
    · rename_i lt
      have lt : v.val.length < n := by simpa [← hn] using lt
      split
      · rename_i pos
        refine spec_bind (candidate_spec hb b1 b64 h2) ?_
        rintro ⟨x, t1⟩ ⟨hx, y1⟩
        have hx : x.val = word (bitsOf m) f j := by rw [show x.val = _ from hx, ← e]; simp [word, moulin_core.Xof.past]
        have y1 : Yields t1 (f.past ((b.val + 7) / 8 * (j + 1))) := by
          rw [show f.past ((b.val + 7) / 8 * (j + 1)) = (f.past ((b.val + 7) / 8 * j)).past ((b.val + 7) / 8) from
            funext fun _ => by simp [moulin_core.Xof.past, Nat.mul_succ, Nat.add_assoc]]
          exact y1
        simp only [Std.uncurry_apply_pair]
        refine spec_bind L.modulus fun q hq => ?_
        simp only [ct.open, bind_tc_ok]
        refine spec_bind (Pₘ := fun (v' : alloc.vec.Vec (UScalar ty)) => nats v'.val = kept m (j + 1) f ∧ v'.val.length ≤ n) ?_
          fun v' hv => ?_
        · rw [kept_succ, ← hx, ← h3]
          split
          · rename_i d
            have d : x.val < m := hq ▸ (of_decide_eq_true d : x < q)
            refine spec_bind (L.reduce x) fun y hy => spec_mono (secret_push _ _ _ (by scalar_tac)) fun v' hv => ?_
            rw [if_pos d, hv]
            exact ⟨by simp [nats, show y.val = _ from hy, ZMod.val_cast_of_lt d], by simp; omega⟩
          · rename_i d
            rw [if_neg fun z => d (decide_eq_true (show x.val < q.val from hq ▸ z))]
            exact spec.ret ⟨by simp, h4⟩
        have pos : 0 < r.val := pos
        step as ⟨r1, h5⟩
        exact ⟨⟨j + 1, by omega, y1, hv.1, hv.2, fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h6 k) fun e => by rw [e]; omega⟩,
          by omega⟩
      · rename_i z
        have z : ¬ 0 < r.val := z
        exact spec.ret ⟨j, by omega, h3, .inr ⟨by omega, lt⟩, h2, h6⟩
    · rename_i ge
      have ge : ¬ v.val.length < n := by simpa [← hn] using ge
      exact spec.ret ⟨j, by omega, h3, .inl (by dsimp only; omega), h2, h6⟩
  rintro ⟨t, v⟩ ⟨j, hj, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3
  have len : (kept m j f).length = v.val.length := by rw [← h1]; simp [nats]
  have rest : Yields t (afterDraw m n f) := by
    have mem : j ∈ {k | n ≤ (kept m k f).length ∨ k = 2 * n + 1024} := h2.imp (fun _ => by omega) (·.1)
    have least : sInf {k | n ≤ (kept m k f).length ∨ k = 2 * n + 1024} = j := le_antisymm (Nat.sInf_le mem)
      (le_of_not_gt fun lt => (Nat.sInf_mem ⟨j, mem⟩).elim (h4 _ lt).not_ge fun z => by omega)
    rw [show afterDraw m n f = f.past ((b.val + 7) / 8 * j) from funext fun _ => by rw [afterDraw, least, e]; rfl]
    exact h3
  simp only [Std.uncurry_apply_pair, error.check, ct.open, bind_tc_ok, draw]
  rcases h2 with h2 | ⟨rfl, h2⟩
  · have pre := kept_prefix (m := m) hj f
    rw [if_pos (decide_eq_true (UScalar.eq_of_val_eq (by simpa [hn] using h2))), if_pos (by have := pre.length_le; omega)]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec.ret ⟨rest, v, rfl, ?_⟩
    rw [Below, h1]
    refine List.ext_getElem (by rw [len, h2, List.length_ofFn]) fun k k1 k2 => ?_
    have mem : (kept m j f)[k] < m := by simpa using (List.mem_filter.1 (List.getElem_mem k1)).2
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (k1.trans_le pre.length_le), ← pre.getElem k1, ZMod.val_cast_of_lt mem]
  · rw [if_neg fun z => by
      have : v.val.length = count.val := (alloc.vec.Vec.len_val v).symm.trans (congrArg UScalar.val (of_decide_eq_true z))
      omega, if_neg (by omega)]
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using rest
theorem uniform_p : Uniform moulin_core.field.Fp.Insts.Moulin_coreFieldScalar Moulin.P :=
  have e : moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS.val = 44 := by
    unfold moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS; rfl
  uniform_of laws_p rfl (by rw [e]; decide) (by omega) (by omega)
theorem uniform_q : Uniform moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q :=
  have e : moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.BITS.val = 23 := by
    unfold moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.BITS; rfl
  uniform_of laws_q rfl (by rw [e]; decide) (by omega) (by omega)
end Refine.MoulinUnaided.Wire
