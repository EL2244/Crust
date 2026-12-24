import Refine.GlazeLasting.Proof.Relation.Fields
import Refine.GlazeJoined.Proof.Prove.Trials
/-! # The trials, and the entries less their masks -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval many sample)
open glaze_proof.field (Fp)
open Rust.Scalar
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs Keeps testMatrix maskEntry leafEntries laterEntries

theorem masked_loop (mask : Slice Fp) {g N} (hm : Has mask.val N g) (hN : 2096 ≤ N) (y : alloc.vec.Vec I64) (n : Usize) (hn : n.val ≤ 82 ∧ y.val.length = n.val)
    (hy : ∀ v ∈ ints y.val, |v| ≤ 2 ^ 27) (v : Fps) (hv : v.val = []) : relation.trials_loop0_loop0 ⟨0#usize, n⟩ mask ⟨y⟩ ⟨v⟩ ⦃ r =>
      Holds r.val.val ((List.range n.val).map fun j => (((ints y.val)[j]! : ℤ) : F) - g (268 + j)) ⦄ := by
  have P := places
  have big := usize_big
  have l := hm.1
  unfold relation.trials_loop0_loop0
  refine index_loop _ (fun k (r : zeroize.Zeroizing Fps) => Holds r.val.val ((List.range k).map fun j => (((ints y.val)[j]! : ℤ) : F) - g (268 + j)))
    _ _ _ _ (by simp) (hv ▸ Holds.nil) ?_ ?_
  · rintro j it it' ⟨r⟩ hj e h
    have lr : r.val.length = j.val := by simpa using h.length
    simp only [relation.trials_loop0_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, ex⟩
    have := hy _ (ex ▸ mem_ints y.val j.val (by omega))
    step with Glaze.from_i64_spec x (by omega) as ⟨a, a1, a2⟩
    step as ⟨p, ep⟩
    step as ⟨b, eb⟩
    have hb := eb ▸ hm.get (i := p.val) (by omega)
    step with Glaze.sub_spec a b a1 hb.1 as ⟨c, c1, c2⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, er]
    exact h.push c1 (by dsimp only; rw [c2, a2, hb.2, ints_get _ _ (by omega), ← ex, show p.val = 268 + j.val by omega])
  · rintro it it' r e h
    simp only [relation.trials_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
/-- A kept trial. -/
def KeptIs (x : relation.Trial) (y : List ℤ × List F × List ℤ) : Prop := ints x.g.val = y.1 ∧ y.1.length = 70 * 257 ∧
  Holds x.masked.val y.2.1 ∧ y.2.1.length = 70 ∧ ints x.z.val = y.2.2 ∧ y.2.2.length = 70 ∧ ∀ v ∈ y.2.2, |v| ≤ 4 * sigma
def oneTrial (T : Bytes) (mask : List F) (a : List ℤ) (f : Flow) (i : ℕ) : Option (Option (List ℤ × List F × List ℤ) × ℕ) := do
  let (y, i) ← Glaze.Argument.many 70 (maskEntry f) i
  let masked := (List.range 70).map fun j => ((y[j]! : ℤ) : F) - mask.getD (268 + j) 0
  let G ← testMatrix cshake (withMask T masked)
  let z := (List.range 70).map fun j => y[j]! + ∑ t ∈ range 257, G[257 * j + t]! * a[t]!
  if Keeps narrow y z f i then pure (some (G, masked, z), i + 32) else pure (none, i + 32)
theorem trials_succ (T mask a f n i) : trials cshake T mask a f (n + 1) i =
    oneTrial T mask a f i >>= fun p => p.1.elim (trials cshake T mask a f n p.2) fun x => some (some x) := by
  rw [trials, oneTrial]
  cases Glaze.Argument.many 70 (maskEntry f) i with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases testMatrix cshake _ with
    | none => rfl
    | some G => simp only [Option.bind_some]; split <;> rfl
theorem mask_test {f i} (d) (g : Gives d f i) (r) (hr : Glaze.Normal.IsRounder r) (y : Slice I64) : Runs (glaze_joined.short.mask relation.TEST d r y)
    (many y.length (maskEntry f) i) fun x p => ints x.2.val = p.1 ∧ Gives x.1 f p.2 := by rw [Rel.test_eq]; exact mask_runs narrow_is d g r hr y
theorem keep_test {f i} (d) (g : Gives d f i) (y z : Slice I64) (hy : y.length ≤ 82 ∧ ∀ v ∈ ints y.val, |v| ≤ 2 ^ 27)
    (hz : z.length ≤ 82 ∧ ∀ v ∈ ints z.val, |v| ≤ 2 ^ 28) : glaze_joined.short.keep relation.TEST d y z ⦃ b d' =>
      (b = true ↔ Keeps narrow (ints y.val) (ints z.val) f i) ∧ Gives d' f (i + 32) ⦄ := by rw [Rel.test_eq]; exact keep_spec narrow_is d g y z hy hz
section
variable {T : Bytes} (t : glaze_proof.hash.Transcript) (ht : After t.x label T) (mask : Slice Fp) (V : List F) {N : ℕ} (hm : Holds mask.val V ∧ V.length = N)
  (hN : 2096 ≤ N) (a : Std.Array I32 257#usize) (ha : Glaze.sq (ints a.val) ≤ 4101 ^ 2)
include ht hm hN ha
theorem trial_runs {f i} (d) (g : Gives d f i) (r) (hr : Glaze.Normal.IsRounder r) (it it' : Span) (k) (e : nextOf it = ok (some k, it')) :
    Runs (relation.trials_loop0.body t mask a r relation.TEST.rows it d)
      (oneTrial T V (ints a.val) f i) fun r y => match y.1 with
        | some x => ∃ u d', r = done (some u, d') ∧ KeptIs u x
        | none => ∃ d', r = cont (it', d') ∧ Gives d' f y.2 := by
  have rows := Rel.test_rows.1
  have hm' := hm.2 ▸ Has.of hm.1
  unfold oneTrial
  simp only [relation.trials_loop0.body, e, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  refine Runs.step ?_
  step as ⟨v, ev, lv⟩
  refine Runs.step ?_
  step as ⟨v1, ev1, lv1⟩
  have run := (mask_test d g r hr v.slice).also (Q := fun p => p.1.length = 70 ∧ ∀ x ∈ p.1, |x| ≤ 2 ^ 27) fun p e =>
    ⟨(Glaze.draws_length e).trans (lv.trans rows), Glaze.Argument.draws_all (fun _ _ e => maskEntry_le e) e⟩
  rw [show Slice.length v.slice = 70 from lv.trans rows] at run
  refine Runs.bind run ?_
  rintro ⟨d1, y⟩ ⟨Y, j⟩ - ⟨⟨y1, g1⟩, y2, y3⟩
  dsimp only at y1 g1 y2 y3 ⊢
  simp only [uncurry_apply_pair]
  subst y1
  have ly : y.val.length = 70 := by simpa using y2
  refine Runs.step ?_
  step with masked_loop mask hm' hN ⟨y⟩ relation.TEST.rows ⟨by omega, ly.trans rows.symm⟩ y3 _ (with_capacity_val _) as ⟨m, m1⟩
  rw [rows] at m1
  refine step₂ ?_
  step with Rel.with_mask_spec t ht (alloc.vec.Vec.deref m.val) _ (by rw [deref_val]; exact m1) as ⟨_, s3, _, g3⟩
  refine Runs.bind ((Rel.matrix_runs s3 g3).also fun _ e => Rel.testMatrix_good e) ?_
  rintro ⟨G, _⟩ _ - ⟨rfl, G1, G2⟩
  simp only [uncurry_apply_pair]
  have lG : G.val.length = 70 * 257 := by simpa using G1
  have lz : Slice.length v1.slice = 70 := lv1.trans rows
  refine Runs.step ?_
  step with respond_spec (alloc.vec.Vec.deref G) a (alloc.vec.Vec.deref ⟨y⟩) v1.slice
    ⟨by omega, by rw [lz]; simpa using ly, by rw [lz]; simpa using lG⟩ (by simpa using G2) ha (by simpa using y3) as ⟨z, z1, z2⟩
  rw [lz, deref_val, deref_val, vec_mk_val] at z1
  have lz' : z.val.length = 70 := by simpa using congrArg List.length z1
  refine step₂ ?_
  step with keep_test d1 g1 (alloc.vec.Vec.deref ⟨y⟩) (alloc.vec.Vec.deref ⟨z⟩) ⟨by simp; omega, by simpa using y3⟩
    ⟨by simp; omega, by simpa using z2⟩ as ⟨b, d2, k1, g2⟩
  simp only [deref_val, vec_mk_val] at k1
  rw [← z1]
  split
  · rw [if_pos (k1.1 ‹_›)]
    refine Runs.some ?_
    simp only [ct.open_slice, bind_tc_ok]
    step with to_vec_any core.clone.CloneI16 (fun _ => rfl) as ⟨x1, e1⟩
    step with to_vec_any _ clone_fp as ⟨x2, e2⟩
    step with to_vec_any core.clone.CloneI64 (fun _ => rfl) as ⟨x3, e3⟩
    have K := k1.1 ‹_›
    unfold Keeps at K
    exact ⟨_, _, rfl, by simp [e1], G1, by rw [e2, deref_val]; exact m1, by simp, by simp [e3], by simpa using lz', K.2.2.2⟩
  · rw [if_neg fun c => ‹¬ _› (k1.2 c)]
    exact Runs.ok ⟨d2, rfl, g2⟩
theorem trials_runs (w64 : Words64) {f} (d) (g : Gives d f 0) :
    Runs (relation.trials t mask a d) (trials cshake T V (ints a.val) f 4096 0) fun r y => Option.Rel KeptIs r.1 y := by
  unfold relation.trials
  refine Runs.step ?_
  step with Glaze.rounder_new_spec as ⟨r, hr⟩
  refine Runs.step ?_
  have tr : glaze_joined.short.TRIALS ⦃ n => n.val = 4096 ⦄ := by
    unfold glaze_joined.short.TRIALS
    have := usize_big
    have : System.Platform.numBits = 64 := w64
    step as ⟨n, e⟩
    rw [e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  step with tr as ⟨N, eN⟩
  unfold relation.trials_loop0
  suffices key : ∀ n (it : Span) d i, it.start.val + n = it.end.val → Gives d f i → Runs (loop (fun (x : Span × glaze.draw.Draw) =>
      relation.trials_loop0.body t mask a r relation.TEST.rows x.1 x.2) (it, d))
      (trials cshake T V (ints a.val) f n i) fun r y => Option.Rel KeptIs r.1 y from key 4096 ⟨0#usize, N⟩ d 0 (by simpa using eN.symm) g
  intro n
  induction n with
  | zero =>
    intro it d i hi g
    obtain ⟨⟨o, it'⟩, e, rfl, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    rw [Glaze.loop_turn, trials]
    refine Runs.step ?_
    simp only [relation.trials_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 (Runs.ok Option.Rel.none)
  | succ n ih =>
    intro it d i hi g
    obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    rw [Glaze.loop_turn, trials_succ]
    refine Runs.bind (trial_runs t ht mask V hm hN a ha d g r hr it it' _ e) ?_
    rintro _ ⟨_ | x, j⟩ - p
    · obtain ⟨d', rfl, g'⟩ := p
      exact ih it' d' j (by rw [e2]; omega) g'
    · obtain ⟨u, d', rfl, k⟩ := p
      exact Runs.ok (Option.Rel.some k)
end

theorem less_loop {σ β : Type} (P : List ℕ) (place : Usize → Result Usize) (n : Usize) (hn : n.val = P.length ∧ n.val < 300)
    (hp : ∀ i : Usize, i.val < n.val → place i ⦃ r => r.val = P[i.val]! ∧ r.val < 595 ⦄) (mask w : Slice Fp) {g W N} (hm : Has mask.val N g) (hN : 2096 ≤ N)
    (hw : Has w.val 2096 W) (get : σ → Fps) (put : σ → Fps → σ) (hg : ∀ s v, get (put s v) = v) (hpp : ∀ s v v', put (put s v) v' = put s v')
    (out : σ → β) (body) (hb : ∀ it s, body (it, s) = do
      let (o, it1) ← nextOf it
      match o with
      | none => ok (done (out s))
      | some i => do
        let i1 ← place i
        let f ← Slice.index_usize w i1
        let i2 ← place i
        let f1 ← Slice.index_usize mask i2
        let f2 ← Fp.Insts.CoreOpsArithSubFpFp.sub f f1
        let v ← alloc.vec.Vec.push (get s) f2
        ok (cont (it1, put s v))) (s : σ) (hs : (get s).val = [] ∧ put s (get s) = s) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ v, r = out (put s v) ∧ Holds v.val (less W g P) ⦄ := by
  have big := usize_big
  have l1 := hm.1; have l2 := hw.1
  refine index_loop _ (fun k r => ∃ v, r = put s v ∧ Holds v.val (less W g (P.take k))) _ _ _ _ (by simp) ⟨_, hs.2.symm, hs.1 ▸ Holds.nil⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨v, rfl, h⟩
    have lv : v.val.length ≤ i.val := by rw [h.length]; simp [less]
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair, hg, hpp]
    step with hp i hi as ⟨p, ep, bp⟩
    step as ⟨a, ea⟩
    step with hp i hi as ⟨q, eq, bq⟩
    step as ⟨b, eb⟩
    have ha := ea ▸ hw.get (i := p.val) (by omega); have hb := eb ▸ hm.get (i := q.val) (by omega)
    step with Glaze.sub_spec a b ha.1 hb.1 as ⟨c, c1, c2⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, _, rfl, ?_⟩
    rw [take_succ' _ _ (by omega), less, List.map_append, ev]
    exact h.push c1 (by rw [c2, ha.2, hb.2, ep, eq, getElem!_pos P _ (by omega)])
  · rintro it it' _ e ⟨v, rfl, h⟩
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, v, rfl, by rwa [List.take_of_length_le (by omega)] at h⟩
theorem flips_loop (mask w : Slice Fp) {g W N} (hm : Has mask.val N g) (hN : 2096 ≤ N) (hw : Has w.val 2096 W) (m : relation.Sent) (hf : m.flips.val = []) :
    relation.after_test_loop1 ⟨relation.at.BITS, relation.at.HELD⟩ mask w m ⦃ r => ∃ v : alloc.vec.Vec U8,
      r = { m with flips := v } ∧ nats v.val = (List.range' 595 215).map fun p => ((W p).val + (g p).val) % 2 ⦄ := by
  have P := places
  have big := usize_big
  have l1 := hm.1; have l2 := hw.1
  unfold relation.after_test_loop1
  refine index_loop _ (fun n r => 595 ≤ n ∧ ∃ v : alloc.vec.Vec U8, r = { m with flips := v } ∧
    nats v.val = (List.range' 595 (n - 595)).map fun p => ((W p).val + (g p).val) % 2) _ _ _ _ (by omega)
    ⟨by omega, m.flips, rfl, by simp [hf, nats, P.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨lo, v, rfl, h⟩
    have lv : v.val.length = i.val - 595 := by simpa [nats] using congrArg List.length h
    simp only [relation.after_test_loop1.body, e, lift, bind_tc_ok]
    step as ⟨a, ea⟩
    have ha := ea ▸ hw.get (i := i.val) (by omega)
    step with Glaze.to_u64_spec a ha.1 as ⟨x, ex⟩
    step as ⟨b, eb⟩
    have hb := eb ▸ hm.get (i := i.val) (by omega)
    step with Glaze.to_u64_spec b hb.1 as ⟨y, ey⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, by omega, v', rfl, ?_⟩
    rw [show i.val + 1 - 595 = i.val - 595 + 1 by omega, List.range'_concat, List.map_append, ← h, ev, nats, List.map_append]
    refine congrArg _ (congrArg (fun x => [x]) ?_)
    show (UScalar.cast .U8 _).val = _
    rw [UScalar.cast_val_eq, and_low (k := 1) rfl, UScalar.val_xor, pow_one, Nat.xor_mod_two_eq, ex, ey, ha.2, hb.2, one_mul,
      show 595 + (i.val - 595) = i.val by omega]
    simp only [UScalarTy.numBits]; omega
  · rintro it it' _ e ⟨-, v, rfl, h⟩
    simp only [relation.after_test_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, v, rfl, by rwa [P.1] at h⟩

end Refine.GlazeLasting.Prover
