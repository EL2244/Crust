-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegClass
import Refine.FlatRegistered.Proof.Same.Merkle
import Refine.FlatRegistered.Proof.Same.OpeningSums
import Refine.FlatRegistered.Proof.Own.RegSuite
import Rust.FlatVerifyRegistered.Funs.RegisteredApi
/-! # The samples, the claims on the second table, and the root of tree 0 -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite)
open Refine.Flat203 (RoundsBy TreeBy)
open Aggregate.Registered (frame)

variable [X : Ext]
/-- The context of a run under the hash g of the suite and the key κ. -/
abbrev ctxOf (g : Flat203.Reg.HashOf suite) (κ : Fin 8 → Word) (hr : RoundsBy (F := frame suite) X.sha512 roundLabel κ g)
    (ht : ∀ t, t ≠ 0 → TreeBy (F := frame suite) X.sha512 treeLabel κ g t) : Ctx := ⟨frame suite, suite_hw, g, κ, hr, ht⟩
variable {g κ hr ht} {a k : ℕ} {tr : Reader} {s : Flat203.Reg.StOf suite} {m : Prop}

theorem tape_eq : Flat203.Reg.tapeOf suite g = tape (ctxOf g κ hr ht) :=
  congrArg (Flat203.tapeWhole (F := frame suite) g nw) (funext fun w => (ofWords_limbs w).symm)

/-- A root and a sample of the code stand for z. -/
def SampledIs (n wb : ℕ) (x : Digest × claims.Sample) (z : Flat203.Reg.DigOf suite × (ℕ → L) × (ℕ → L) × L) : Prop :=
  fn x.1 = z.1 ∧ SampleIs x.2 n wb z.2.1 z.2.2.1 z.2.2.2
omit X in
theorem digOf_wds (x : Digest) : fn x = Flat203.digOf (F := frame suite) (wds x.val) := funext fun j => by
  have hj : j.val < x.val.length := j.isLt.trans_eq (suite_hw.trans (HW_val.symm.trans x.property.symm))
  show wd x.val[j.val]! = (wds x.val).getD j.val 0
  rw [wds_getD _ hj, getElem!_pos x.val j.val hj]

theorem reg_first_spec (h : Rep (ctxOf g κ hr ht) a k tr s m) (base : pins.Pin) (hf : base.form = .Whole) (hn : base.n.val ≤ 14) :
    registered.api.first tr base ⦃ o => Agrees (Rep (ctxOf g κ hr ht) a cap) m (SampledIs base.n.val 13) o.1 o.2
      (((Flat203.Reg.tapeOf suite g).words 4 >>= fun _ => Flat203.Reg.sample suite g base.n.val 13) s) ⦄ := by
  have e4 : statement.SALT.val = 4 := by simp [statement.SALT]
  have hw : wE ≤ 4 := by decide
  have b1 : 0 + wE * (13#usize).val + wE * base.n.val ≤ cap := by show 0 + wE * 13 + _ ≤ 208; nlinarith
  suffices H : registered.api.first tr base ⦃ o => Agrees (Rep (ctxOf g κ hr ht) a cap) m (SampledIs base.n.val 13) o.1 o.2
      (((Flat203.Reg.tapeOf suite g).words statement.SALT.val >>= fun _ => Flat203.Reg.sample suite g base.n.val 13) s) ⦄ by
    rwa [e4] at H
  unfold registered.api.first Flat203.Reg.sample
  rw [tape_eq (κ := κ) (hr := hr) (ht := ht), hf]
  simp only [pins.Form.log_words, bind_tc_ok]
  refine WP.spec_bind (words_spec h _ (by omega)) ?_
  rintro ⟨r, tr0⟩ h0
  rcases r with w | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Agrees.stop h0
  obtain ⟨l, s0, m0, e0, -, h'⟩ := Agrees.ok.1 h0
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (read_root_spec h') ?_
  rintro ⟨r, tr1⟩ h1
  rcases r with root | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Agrees.after e0 (Agrees.stop h1)
  obtain ⟨l, s1, m1, e1, rfl, h2⟩ := Agrees.ok.1 h1
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (draw_es_spec _ (h2.mono le_rfl b1)) ?_
  rintro ⟨slot, tr2⟩ ⟨p, s2, m2, e2, hp, h3⟩
  rw [Std.uncurry_apply_pair]
  refine WP.spec_bind (draw_es_spec _ h3) ?_
  rintro ⟨word, tr3⟩ ⟨q, s3, m3, e3, hq, h4⟩
  rw [Std.uncurry_apply_pair]
  refine WP.spec_bind (read_e_spec h4) ?_
  rintro ⟨r, tr4⟩ h5
  rcases r with v | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact Agrees.after e0 (Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.stop h5))))
  obtain ⟨y, s4, m4, e4, hy, h6⟩ := Agrees.ok.1 h5
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
  exact Agrees.after e0 (Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4
    (Agrees.pure ⟨digOf_wds root, hp, hq, hy⟩ h6)))))

theorem log_entries_spec (pin : pins.registered.RegisteredPin) (hn : pin.base.n.val ≤ 14) :
    pin.log_entries ⦃ i => i.val = pin.base.n.val + 6 ⦄ := by
  unfold pins.registered.RegisteredPin.log_entries registered.LOG_PLACES
  step as ⟨i, hi⟩
  simpa using hi
theorem reg_sample_spec (h : Rep (ctxOf g κ hr ht) a k tr s m) (pin : pins.registered.RegisteredPin) (hn : pin.base.n.val ≤ 14) :
    registered.opening.sample tr pin ⦃ o => Agrees (Rep (ctxOf g κ hr ht) a cap) m (SampledIs (pin.base.n.val + 6) 3) o.1 o.2
      (Flat203.Reg.sample suite g (pin.base.n.val + 6) 3 s) ⦄ := by
  obtain ⟨i, e, hi⟩ := WP.spec_imp_exists (log_entries_spec pin hn)
  have e3 : registered.LOG_ENTRY_WORDS.val = 3 := by simp [registered.LOG_ENTRY_WORDS]
  have hw : wE ≤ 4 := by decide
  have b1 : 0 + wE * registered.LOG_ENTRY_WORDS.val + wE * i.val ≤ cap := by rw [e3, hi]; show _ ≤ 208; nlinarith
  suffices H : registered.opening.sample tr pin ⦃ o => Agrees (Rep (ctxOf g κ hr ht) a cap) m
      (SampledIs i.val registered.LOG_ENTRY_WORDS.val) o.1 o.2
      (Flat203.Reg.sample suite g i.val registered.LOG_ENTRY_WORDS.val s) ⦄ by rwa [e3, hi] at H
  unfold registered.opening.sample Flat203.Reg.sample
  rw [tape_eq (κ := κ) (hr := hr) (ht := ht)]
  simp only [e, bind_tc_ok]
  refine WP.spec_bind (read_root_spec h) ?_
  rintro ⟨r, tr1⟩ h1
  rcases r with root | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact (Agrees.stop h1)
  obtain ⟨l, s1, m1, e1, rfl, h2⟩ := Agrees.ok.1 h1
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (draw_es_spec _ (h2.mono le_rfl b1)) ?_
  rintro ⟨slot, tr2⟩ ⟨p, s2, m2, e2, hp, h3⟩
  rw [Std.uncurry_apply_pair]
  refine WP.spec_bind (draw_es_spec _ h3) ?_
  rintro ⟨word, tr3⟩ ⟨q, s3, m3, e3, hq, h4⟩
  rw [Std.uncurry_apply_pair]
  refine WP.spec_bind (read_e_spec h4) ?_
  rintro ⟨r, tr4⟩ h5
  rcases r with v | e
  swap
  · simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
    exact (Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.stop h5))))
  obtain ⟨y, s4, m4, e4, hy, h6⟩ := Agrees.ok.1 h5
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
  exact (Agrees.after e1 (Agrees.after e2 (Agrees.after e3 (Agrees.after e4
    (Agrees.pure ⟨digOf_wds root, hp, hq, hy⟩ h6)))))

omit X in
theorem clone_vec (v : alloc.vec.Vec e.E) : alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := e.E.Insts.CoreCloneClone.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
omit X in
theorem reg_claims_spec {n lo : ℕ} {root x z} (hx : SampledIs n 3 (root, x) z) {b r : link.BitClaim} {u v} (hb : EntryIs b n u)
    (hr : EntryIs r n v) : registered.opening.claims x b r ⦃ o => o.length = 3 ∧ ∀ t (ht : t < o.val.length),
      OpenClaimIs ⟨n, 3, lo, 3, 8⟩ o.val[t] (Flat203.Reg.secondClaims suite z u v t) ⦄ := by
  unfold registered.opening.claims claims.half_claims
  simp only [clone_vec, bind_tc_ok]
  step as ⟨v1, h1⟩
  step as ⟨v2, h2⟩
  step as ⟨v3, h3⟩
  simp only [h1, h2, alloc.vec.Vec.new] at h3
  refine ⟨by simp [h3], fun t ht => ?_⟩
  have l3 : t < 3 := by simpa [h3] using ht
  simp only [h3]
  interval_cases t
  · exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2, fun _ _ => rfl⟩
  · exact ⟨hb.1, hb.2.1, hb.2.2.2, _, hb.2.2.1, fun _ _ => rfl⟩
  · exact ⟨hr.1, hr.2.1, hr.2.2.2, _, hr.2.2.1, fun _ _ => rfl⟩

omit X in
theorem digest_eq (a b : Digest) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem key_root_spec {x : registered.Opened} {tq : ℕ} {q} (hq : KeyRowsIs x tq q) (h60 : tq ≤ 60)
    (hT : TreeBy (F := frame suite) X.sha512 listLabel (fn x.name) g 0) : x.check ⦃ r => Decides r
      (Flat203.Opens (F := frame suite) g 0 23 136 (Flat203.distinct q.xs) q.rows q.sibs (fn x.root)) ⦄ := by
  have e0 : registered.TREE = 0#u8 := by simp [registered.TREE, aggregate_hash.frame.REGISTRY]
  have e1 : registered.DEPTH.val = 23 := by simp [registered.DEPTH]
  have e2 : registered.LEAF_WORDS.val = 136 := by simp [registered.LEAF_WORDS]
  have ld : x.distinct.val.length = (Flat203.distinct q.xs).length := by rw [← hq.distinct, List.length_map]
  have lq := distinct_length q.xs
  have lr : x.rows.val.length = q.rows.length := by rw [← hq.rows.1, wds_length]
  have := hq.queries.2.1
  unfold registered.Opened.check
  simp only [list_start_eq, bind_tc_ok, e0]
  refine WP.spec_bind (root_spec' (F := frame suite) suite_hw (g := g) (start := ⟨true, x.name⟩) (t := 0#u8) hT _ _ _ _ _
    (by omega) (by simp only [Rust.deref_val]; omega) (by omega)) fun top h1 => ?_
  refine WP.spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ digest_eq _ _) fun b hb => ?_
  have h2 := h1 x.root
  simp only [Rust.deref_val, spots, hq.distinct, hq.rows.1, hq.siblings, e1, e2] at h2
  rw [and_iff_right (distinct_sorted _).isChain, and_iff_right (by rw [lr, ld, hq.rows.2])] at h2
  rw [need_eq, WP.spec_ok, hb]
  by_cases c : top = some x.root
  · rw [if_pos (by simpa using c)]; exact h2.1 c
  · rw [if_neg (by simpa using c)]; exact mt h2.2 c

end Refine.FlatRegistered.Code
