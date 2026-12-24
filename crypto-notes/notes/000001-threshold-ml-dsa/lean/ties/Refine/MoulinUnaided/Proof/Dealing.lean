import Refine.MoulinUnaided.Statement.Dealing
import Refine.MoulinUnaided.Proof.Convert
import Refine.MoulinUnaided.Proof.Answers
import Refine.MoulinUnaided.Proof.CoreBytes
import Refine.MoulinUnaided.Proof.Uniform
/-! # src/convert.rs: the weights, and dealing -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- A loop over 0..n whose turn i changes place i of a list from old i to new i. -/
theorem set_loop {α β σ : Type} [Inhabited α] (R : α → β → Prop) (val : σ → List α) {n : ℕ} (old new : Fin n → β)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) {b : Usize} (hb : b.val = n) {s : σ} (h0 : Upto R n (val s) old)
    (hs : ∀ (i : Usize) it it' s (hi : i.val < n) (len : (val s).length = n), nextOf it = ok (some i, it') →
      R ((val s)[i.val]'(len ▸ hi)) (old ⟨i, hi⟩) →
      body (it, s) ⦃ t => ∃ s' a, t = cont (it', s') ∧ val s' = (val s).set i.val a ∧ R a (new ⟨i, hi⟩) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, s) ⦃ s' => Upto R n (val s') new ⦄ := by
  refine index_loop body (fun i s => Upto R n (val s) fun j => if j.val < i then new j else old j) _ _ b s (by simp)
    (by simpa using h0) ?_ ?_
  · intro i it it' s hi e h
    rw [hb] at hi
    refine spec_mono (hs i it it' s hi h.1 e (by simpa using h.at hi)) ?_
    rintro _ ⟨s', a, rfl, h1, h2⟩
    refine ⟨s', rfl, by simp [h1, h.1], fun j hj => ?_⟩
    rw [h1, getElem!_pos _ j.val (by simp [h.1]), List.getElem_set]
    dsimp only
    by_cases ej : i.val = j.val
    · rw [if_pos ej, if_pos (by omega), show j = ⟨i, hi⟩ from Fin.ext ej.symm]; exact h2
    · have := h.at hj
      rw [if_neg ej]
      by_cases l : j.val < i.val
      · rw [if_pos (by omega)]; simpa [l] using this
      · rw [if_neg (by omega)]; simpa [l] using this
  · intro it it' s e h
    rw [hd it it' s e]
    exact (spec_ok _).2 ⟨s, rfl, h.1, fun j hj => by simpa [hb, hj] using h.2 j hj⟩

variable {ty : UScalarTy} {I : moulin_core.field.Scalar (UScalar ty)} {m w n : ℕ}
theorem horner_spec (L : ScalarLaws I m) {p c : Slice (UScalar ty)} {y z : Fin w → ZMod m} (hp : Below m p.val y)
    (hc : Below m c.val z) {a : UScalar ty} {x : ZMod m} (ha : Word a x) :
    convert.horner I p c a ⦃ r => Below m r.val (x • (y + z)) ⦄ := by
  unfold convert.horner convert.horner_loop
  refine spec_mono (set_loop Word (fun s : Slice _ => s.val) y _ _ (by simpa using hp.length) hp.upto
    (fun i it it' s lt len e h => ?_) fun it it' s e => ?_) fun _ h => h.below
  · simp only [convert.horner_loop.body, e, bind_tc_ok]
    step as ⟨t, ht⟩
    refine spec_bind (hc.upto.slice_index lt) fun t1 h1 => ?_
    refine spec_bind (L.add (ht ▸ h) h1) fun t2 h2 => ?_
    refine spec_bind (L.mul h2 ha) fun t3 h3 => ?_
    step as ⟨s', hs'⟩
    exact ⟨s', t3, rfl, by simp [hs'], h3.congr (mul_comm _ _)⟩
  · simp only [convert.horner_loop.body, e, bind_tc_ok]; rfl

/-- The vectors l hold the values y. -/
abbrev Rows' (m : ℕ) (l : List (alloc.vec.Vec (UScalar ty))) (y : Fin n → Fin w → ZMod m) : Prop :=
  Upto (fun (p : alloc.vec.Vec (UScalar ty)) v => Below m p.val v) n l y
theorem zero_row (L : ScalarLaws I m) {k : Usize} (hk : k.val = w) {β} {f : alloc.vec.Vec (UScalar ty) → Result β} {post}
    (h : ∀ v, Below m v.val (0 : Fin w → ZMod m) → f v ⦃ post ⦄) :
    (do let z ← I.ZERO
        let v ← alloc.vec.from_elem I.coremarkerCopyInst.cloneInst z k
        f v) ⦃ post ⦄ := by
  refine spec_bind L.zero fun z hz => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ k (L.clone z)) fun v hv => h v (Upto.below ⟨by simp [hv.1, hk], fun j hj => ?_⟩)
  rw [getElem!_pos _ _ (by simp [hv.1, hk])]
  simpa [hv.1] using hz
/-- The sum of Horner's rule after r steps. -/
def acc (Ψ : ℕ → Fin w → ZMod m) (r : ℕ) (x : ZMod m) : Fin w → ZMod m := ∑ e ∈ range r, x ^ (r - e) • Ψ e
theorem acc_succ (Ψ : ℕ → Fin w → ZMod m) (r : ℕ) (x : ZMod m) : acc Ψ (r + 1) x = x • (acc Ψ r x + Ψ r) := by
  rw [acc, acc, sum_range_succ, smul_add, smul_sum, Nat.add_sub_cancel_left, pow_one]
  congr 1
  exact sum_congr rfl fun e he => by rw [smul_smul, ← pow_succ', Nat.sub_add_comm (mem_range.1 he).le]

variable [X : Ext]
theorem start_loop (L : ScalarLaws I m) {v : Slice (UScalar ty)} (hv : v.val.length = w) {b : Usize} (hb : b.val = n)
    (small : n ≤ 128) {s : alloc.vec.Vec _} (hs : s.val = []) :
    convert.share_out_loop0 I ⟨0#usize, b⟩ v s ⦃ r => Rows' m r.val (0 : Fin n → Fin w → ZMod m) ⦄ := by
  have := usize_big
  unfold convert.share_out_loop0
  refine push_loop _ (fun p : alloc.vec.Vec _ => p.val) _ _ hb hs (fun i it it' s lt e len => ?_) fun it it' s e => ?_
  · simp only [convert.share_out_loop0.body, e, bind_tc_ok, secret_new]
    refine zero_row L (by simpa using hv) fun z hz => ?_
    exact spec_bind (alloc.vec.Vec.push_spec s z (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', z, rfl, hs', hz⟩
  · simp only [convert.share_out_loop0.body, e, bind_tc_ok]; rfl
theorem step_loop (L : ScalarLaws I m) {p : Slice (alloc.vec.Vec (UScalar ty))} {y : Fin n → Fin w → ZMod m}
    (hp : Rows' m p.val y) {c : alloc.vec.Vec (UScalar ty)} {z} (hc : Below m c.val z) {b : Usize} (hb : b.val = n) (small : n ≤ 128) :
    convert.next_degree_loop I ⟨0#usize, b⟩ p c ⦃ r =>
      Rows' m r.val fun j => ((j.val + 1 : ℕ) : ZMod m) • (y j + z) ⦄ := by
  unfold convert.next_degree_loop
  refine set_loop _ (fun p : Slice _ => p.val) y _ _ hb hp (fun j it it' p lt len e h => ?_) fun it it' s e => ?_
  · simp only [convert.next_degree_loop.body, e, bind_tc_ok]
    step as ⟨u, back, hu, hback⟩
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, secret_deref, bind_tc_ok,
      Std.lift]
    have ha := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 j (by scalar_tac))
    generalize UScalar.hcast .I64 j = a at ha ⊢
    step as ⟨a1, h1⟩
    refine spec_bind (L.small a1) fun t ht => ?_
    refine spec_bind (horner_spec L (p := u.slice) (c := c.deref) (hu ▸ h) (by simpa using hc) ht) fun s3 h3 => ?_
    refine (spec_ok _).2 ⟨_, ⟨s3⟩, rfl, by simp [hback], Below.congr h3 ?_⟩
    rw [h1, ha]; push_cast; rfl
  · simp only [convert.next_degree_loop.body, e, bind_tc_ok]; rfl
theorem next_degree_spec (L : ScalarLaws I m) (U : Uniform I m) {p : Slice (alloc.vec.Vec (UScalar ty))} {y : Fin n → Fin w → ZMod m}
    (hp : Rows' m p.val y) (small : n ≤ 128) {k : Usize} (hk : k.val = w) (hw : w ≤ 2 ^ 30) {s f} (hs : Yields s f) :
    convert.next_degree I p k s ⦃ r => Yields r.2.2 (afterDraw m w f) ∧ match draw m w f with
      | some z => r.1 = .Ok () ∧ Rows' m r.2.1.val fun j => ((j.val + 1 : ℕ) : ZMod m) • (y j + z)
      | none => r.1 = .Err .Draw ∧ Rows' m r.2.1.val y ⦄ := by
  unfold convert.next_degree
  refine spec_bind (U s f k w hs hk hw) ?_
  rintro ⟨r, s1⟩ ⟨h1, h2⟩
  rcases e : draw m w f with _ | z <;> rw [e] at h2
  · obtain rfl : r = _ := h2
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using And.intro h1 hp
  · obtain ⟨v, rfl, hv⟩ : ∃ v, r = _ ∧ _ := h2
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact spec_bind (step_loop L hp hv (by simpa using hp.1) small) fun p1 hp1 => (spec_ok _).2 ⟨h1, rfl, hp1⟩
theorem last_loop (L : ScalarLaws I m) {p : alloc.vec.Vec (alloc.vec.Vec (UScalar ty))} {y : Fin n → Fin w → ZMod m}
    (hp : Rows' m p.val y) {c : Slice (UScalar ty)} {z} (hc : Below m c.val z) {b : Usize} (hb : b.val = n) :
    convert.share_out_loop2 I ⟨0#usize, b⟩ c p ⦃ r => Rows' m r.val fun j => z + y j ⦄ := by
  unfold convert.share_out_loop2
  refine set_loop _ (fun p : alloc.vec.Vec _ => p.val) y _ _ hb hp (fun j it it' p lt len e h => ?_) fun it it' s e => ?_
  · simp only [convert.share_out_loop2.body, e, bind_tc_ok]
    step as ⟨u, back, hu, hback⟩
    simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    refine spec_bind (L.small 1#i64) fun t ht => ?_
    refine spec_bind (horner_spec L (p := u.slice) (hu ▸ h) hc ht) fun s3 h3 => ?_
    refine (spec_ok _).2 ⟨_, ⟨s3⟩, rfl, by simp [hback], Below.congr h3 ?_⟩
    simp [add_comm]
  · simp only [convert.share_out_loop2.body, e, bind_tc_ok]; rfl

theorem deal_of (L : ScalarLaws I m) (U : Uniform I m) : Deal I m := by
  intro w values x t n s f hx hw small hs ψ
  have len : values.len.val = w := by simpa using hx.length
  let P (k : ℕ) (r : moulin_core.hash.Stream × alloc.vec.Vec (alloc.vec.Vec (UScalar ty)) × Bool) :=
    Yields r.1 ((afterDraw m w)^[k] f) ∧ (r.2.2 = true ↔ ∀ e < k, (ψ e).isSome) ∧ ∃ y : Fin n.val → Fin w → ZMod m,
      Rows' m r.2.1.val y ∧ (r.2.2 = true → y = fun j => acc (fun e => (ψ e).getD 0) k (j.val + 1 : ℕ))
  unfold convert.share_out
  refine spec_bind (start_loop L hx.length rfl small rfl) fun p hp => ?_
  refine spec_bind (Pₘ := P (t.val - 1)) ?_ ?_
  · unfold convert.share_out_loop1
    refine span_loop stepsSize _ (fun k => P (k - 1)) _ _ _ _ ⟨hs, by simp, 0, hp, fun _ => rfl⟩ ?_ ?_
    · rintro k it it' ⟨s, p, d⟩ ge lt e ⟨hs, hd, y, hp, hy⟩
      replace ge : 1 ≤ k.val := ge
      dsimp only at hs hd hp hy
      simp only [convert.share_out_loop1.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
      refine spec_bind (next_degree_spec L U (p := p.slice) hp small len hw hs) ?_
      rintro ⟨r, p1, s1⟩ ⟨h1, h2⟩
      rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega]
      have more : (∀ e < k.val - 1 + 1, (ψ e).isSome) ↔ (∀ e < k.val - 1, (ψ e).isSome) ∧ (ψ (k.val - 1)).isSome :=
        Nat.forall_lt_succ_right
      rw [← Function.iterate_succ_apply' (afterDraw m w)] at h1
      change match ψ (k.val - 1) with | some z => _ | none => _ at h2
      rcases e' : ψ (k.val - 1) with _ | z <;> rw [e'] at h2 more
      · obtain rfl : r = _ := h2.1
        simp only [Std.uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok]
        exact (spec_ok _).2 (.inl ⟨_, rfl, h1, by rw [more]; simp, y, h2.2, by simp⟩)
      · obtain rfl : r = _ := h2.1
        simp only [Std.uncurry_apply_pair, core.result.Result.is_ok, bind_tc_ok]
        refine (spec_ok _).2 (.inl ⟨_, rfl, h1, by rw [more, ← hd]; simp, _, h2.2, fun o => ?_⟩)
        rw [hy (by simpa using o)]
        simp only [acc_succ, e', Option.getD_some]
    · rintro it it' ⟨s, p, d⟩ e h
      simp only [convert.share_out_loop1.body, e, bind_tc_ok]
      rw [show max (1#usize).val t.val - 1 = t.val - 1 by simp; omega] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro ⟨s1, p1, d⟩ ⟨hs1, hd, y, hp1, hy⟩
    dsimp only at hs1 hd hp1 hy
    simp only [Std.uncurry_apply_pair, error.check, ct.open, bind_tc_ok]
    cases d
    · simp only [if_neg (mt hd.2 Bool.false_ne_true)]
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hs1
    · simp only [if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos (hd.1 rfl)]
      obtain rfl := hy rfl
      exact spec_bind (last_loop L hp1 hx rfl) fun p2 hp2 => (spec_ok _).2 ⟨hs1, p2, rfl, forall₂_iff.2 hp2⟩
theorem deals : Deals := ⟨deal_of laws_p uniform_p, deal_of laws_q uniform_q⟩

omit X in
theorem centred_bytes_spec (a : Array U8 1280#usize) : convert.centred_bytes a ⦃ r =>
    IntsAre r.val fun k : Fin (5 * 256) => (((bytes a.val).getD k 0).val : ℤ) - 128 ⦄ := by
  unfold convert.centred_bytes convert.centred_bytes_loop
  refine spec_mono (fill_loop _ (fun k (v : I16) => v.val = (((bytes a.val).getD k 0).val : ℤ) - 128) _ _ _ (by simp)
    (by rw [base_val]; rfl) (fun i it it' x _ lt e _ _ => ?_) fun it it' x e => ?_) fun r hr =>
      intsAre_iff.2 ⟨r.property, fun j hj => hr.1 j (by simp) (by rw [base_val]; exact hj)⟩
  · rw [base_val] at lt
    simp only [convert.centred_bytes_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    refine spec_bind (UScalar.hcast_inBounds_spec .I16 u (by scalar_tac)) fun v hv => ?_
    step as ⟨z, hz⟩
    refine spec_bind (Array.update_spec x i z (by simpa using lt)) fun x' hx' => (spec_ok _).2 ⟨z, ?_, by rw [hx']⟩
    rw [hz, hv, hu, bytes_getD (by simpa using lt)]
  · simp only [convert.centred_bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem weighs : Weighs := by
  intro sid seed sd hs
  generalize hc : calls = O
  have hO : Answers O := hc ▸ answers
  have := usize_big
  unfold convert.weights convert.weights_loop
  refine spec_bind (write_values_p (v := List.ofFn sd) (hs.trans (List.map_ofFn ..).symm) (by simp; omega)) fun b hb => ?_
  refine spec_mono (push_loop (fun (r : Array I16 1280#usize) l => IntsAre r.val (cw (weightsOf O (bytes sid.val) sd) l))
    (fun p : alloc.vec.Vec _ => p.val) id _ checks_val rfl (fun l it it' s lt e len => ?_) fun it it' s e => ?_)
    fun r h => show List.Forall₂ _ _ _ from List.ofFn_id 21 ▸ forall₂_iff.2 h
  · simp only [convert.weights_loop.body, convert.weight_vector, e, Std.lift, bind_tc_ok, LawfulMonad.bind_assoc]
    refine spec_bind (hO.g _ _) fun g hg => ?_
    refine spec_bind (stream_bytes hg 1280#usize) ?_
    rintro ⟨a, _⟩ ⟨ha, -⟩
    refine spec_bind (centred_bytes_spec a) fun r hr => ?_
    refine spec_bind (alloc.vec.Vec.push_spec s r (by omega)) fun s' hs' => (spec_ok _).2 ⟨s', r, rfl, hs', ?_⟩
    have lab : bytes labels.CONVERT.val = purpose "weights" := by
      unfold labels.CONVERT; rw [toStr_bytes _ (by decide)]; decide
    have num : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 l)).val = Wire.le 2 l.val := by
      rw [u16_to_le, show (UScalar.cast .U16 l).val = l.val by scalar_tac]
      have : ∀ k < 21, Rust.le 2 k = Wire.le 2 k := by decide
      exact this _ lt
    have hb' : bytes b.deref.val = packMod (List.ofFn sd) := by simpa using hb
    rw [lab] at ha
    simp only [parts, Array.val_to_slice, List.map_cons, List.map_nil, Array.make_val, num, hb'] at ha
    refine hr.trans (congrArg List.ofFn (funext fun k => ?_))
    rw [ha, Stream.first, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn]
    rfl
  · simp only [convert.weights_loop.body, e, bind_tc_ok]; rfl
end Refine.MoulinUnaided.Wire
