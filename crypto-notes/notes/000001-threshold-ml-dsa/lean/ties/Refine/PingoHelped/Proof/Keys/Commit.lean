import Refine.PingoHelped.Proof.Keys.Masks
import Refine.PingoHelped.Proof.Low.Shape
/-! # Round 3 -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Crypto Obeys xor enrolled didOf context tagOf Reading Doing formed)
open pingo (Keys)
open ControlFlow
namespace Kg
open Refine.Pingo.Kg
open Refine.Pingo (run_bind run_need run_done run_ends branch_ok branch_err residual_err)
variable {k : keygen.KeyGen} {s : Run}

theorem _root_.Refine.Glaze.Runs.bind' {α γ δ : Type} {x : Result α} {c : Prop} {R : α → Prop} (h : Runs x (if c then some () else none) fun r _ => R r)
    {f : α → Result γ} {g : Except Abort (Unit × Bytes) → Option δ} {m : Bytes} {Q} (hf : ∀ a, R a → Runs (f a) (g (.ok ((), m))) Q) :
    Runs (x >>= f) (((if c then some () else none).map fun a => Except.ok (a, m)) >>= g) Q := by
  split_ifs at h ⊢
  · exact Runs.step (spec_mono h hf)
  · rw [show x = .div from h]; simp [Runs]
/-- (G5). -/
theorem check_runs (hw : Words64) (h : Fixed k s) (hon : s.k.x.line ∈ online) (hs : bytes k.sid.val = s.k.sid) (ht : bytes k.salt.val = s.k.salt) :
    Runs (keygen.KeyGen.check k) (if s.k.Ends then some () else none) fun r _ =>
      if s.k.Good ∧ ∀ A ∈ s.k.x.rests s.k.i, (s.k.kappa A).isOk then
        ∃ c, r = .Ok c ∧ ints c.val.val = Refine.Pingo.Run.coeffs s.k.carried ∧ ∀ v ∈ c.val.val, |v.val| < 2 ^ 49 else r = .Err .Own := by
  obtain ⟨hp, hv⟩ := h.setup.1.plan
  have L := listed hw _ _ hp hv
  obtain ⟨w, ew⟩ := laws_ok hp.1 (.inl hon)
  unfold keygen.KeyGen.check
  simp only [rows.Plan.impl.row, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, ew]
  refine Runs.step (spec_mono (L.2.2.2.2.2.2.2.2.2.1 k.i) ?_)
  rintro _ ⟨v, rfl, hv'⟩
  simp only [branch_ok, bind_tc_ok]
  rw [h.i.1, if_pos h.i.2] at hv'
  rw [← Option.map_id' (x := if s.k.Ends then some () else none)]
  refine Runs.map (draw_runs hw hp hv hon ew (h := ⟨k.sid, k.salt, k.held.deref, k.seeds.val.deref⟩)
    ⟨hs, ht, by rw [deref_val]; exact h.held.1, by rw [deref_val]; exact h.seeds.1, h.seeds.2⟩ k.i h.i.1 h.i.2 v.deref
    (by rw [deref_val, hv']; exact (covers s.k hv h.i.2).1)) ?_
  rintro _ - - ⟨r, rfl, r1, r2, r3⟩
  simp only [branch_ok, bind_tc_ok]
  rw [deref_val, hv'] at r3
  have lr : r.shares.val.length = (s.k.x.rests s.k.i).length := by rw [← hv']; simpa [nats] using r2
  step with shaping_spec hp.1 hon as ⟨d, _, hd⟩
  have : keygen.KeyGen.check_loop ⟨0#usize, r.shares.len⟩ k.s.plan.row r.shares d r.good ⦃ b =>
      (b = true ↔ s.k.Good ∧ ∀ A ∈ s.k.x.rests s.k.i, (s.k.kappa A).isOk) ⦄ := by
    unfold keygen.KeyGen.check_loop
    refine index_loop _ (fun n (b : Bool) => b = true ↔ s.k.Good ∧ ∀ A ∈ (s.k.x.rests s.k.i).take n, (s.k.kappa A).isOk) _ _ _ _ (by simp) (by simpa using r1) ?_ ?_
    · rintro a it it' b ha e q
      have ha : a.val < r.shares.val.length := by simpa using ha
      simp only [keygen.KeyGen.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      rw [List.take_succ_eq_append_getElem (by omega), List.forall_mem_append, List.forall_mem_singleton, ← and_assoc, ← q]
      split
      · rename_i c
        step as ⟨z, hz⟩
        obtain ⟨-, ⟨z1, z2⟩, -⟩ := (r3 (q.1 c).1).1 a.val z _ (by rw [hz]; exact List.getElem?_eq_getElem _) (List.getElem?_eq_getElem (by omega))
        rcases ez : z.val with ⟨u, u'⟩
        rw [ez] at z1 z2
        simp only [uncurry_apply_pair]
        step with L.2.2.2.2.2.2.2.2.2.2.2.2.2.2 as ⟨D, hD⟩
        refine spec_bind (shapes hw d _ hd D _ (hD ▸ (online_row hon).2.2.2) u'.deref (by simpa using z1) (by simpa only [deref_val] using z2)) fun y hy => ?_
        rw [hD] at hy
        have : core.result.Result.is_ok y = ok (s.k.kappa (s.k.x.rests s.k.i)[a.val]).isOk := by
          unfold Keyed.kappa
          rcases y with y | y <;> rcases e : checked s.k.x.row s.k.x.line.scale (s.k.rest (s.k.x.rests s.k.i)[a.val]) with x | x <;>
            rw [e] at hy <;> first | exact hy.elim | rfl
        rw [this, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
    · rintro it it' b e q
      simp only [keygen.KeyGen.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lr])] at q⟩
  step with this as ⟨b, hb⟩
  split
  · rename_i c
    rw [spec_ok, if_pos (hb.1 c)]; exact ⟨_, rfl, (r3 (hb.1 c).1).2⟩
  · rename_i c
    rw [spec_ok, if_neg fun g => c (hb.2 g)]
set_option maxRecDepth 20000 in
theorem commit_runs [Keys] (hw : Words64) (h : Stands k s) (hon : s.k.x.line ∈ online) (h2 : s.round = 2) (x : Slice U8) :
    Runs (keygen.KeyGen.commit k x) (s.commit (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧
      ∃ a b z d w, r.2 = { k with salt := a, rho := b, part := z, sd := d, own := w } ∧ y.1.1 = { s with
        rho := bytes b.val, k := { s.k with salt := bytes a.val }, part := bytes z.val.val, sd := bytes d.val.val, own := bytes w.val }) r.1 y := by
  have := h.toFixed.n; have := hw.max
  obtain ⟨l1, l2, l3⟩ := h.listed h2.ge
  rw [if_neg (by omega)] at l2
  have ho := h.tossed
  rw [if_pos h2.le] at ho
  unfold keygen.KeyGen.commit keygen.KeyGen.toss Run.commit
  simp only [bind_assoc]
  refine Runs.step ?_; step with Refine.Pingo.reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step (spec_mono h.toFixed.others fun others ⟨o1, o2, o3, o4⟩ => ?_)
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hr n _ (by omega)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step as ⟨n2, hn2⟩
  rw [run_bind]
  refine (take_at h1 n2 _ (by simp at hn2; omega)).bind (fun b r2 b' s2 _ hb h2' _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lb⟩ := hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step with Refine.Pingo.done_spec h2' as ⟨d, hd⟩
  rw [hd, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with opened_spec h.toFixed ⟨l1, l2⟩ a (by simpa using la) as ⟨c1, e1⟩
  by_cases q1 : c1 = true
  swap
  · rw [if_neg q1, if_neg fun c => q1 (e1.2 c.1)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos q1]
  simp only [bind_assoc]
  refine Runs.step (spec_mono (agreed_spec h.toFixed l3 h.sent others.deref (by rwa [deref_val]) o3 (by rwa [deref_val]) b (by simpa using lb)) fun c2 e2 => ?_)
  by_cases q2 : c2 = true
  swap
  · rw [if_neg q2, if_neg fun c => q2 (e2.2 c.2)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos q2, if_pos (And.intro (e1.1 q1) (e2.1 q2))]
  simp only [bind_assoc, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (hash_spec "pingo/key-toss" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with finish_spec hy as ⟨t0, g0⟩
  refine Runs.step (spec_mono (Mldsa.squeeze_spec t0 k.rho.to_slice g0) ?_)
  rintro ⟨t1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair, bind_assoc]
  refine Runs.step (spec_mono (Mldsa.squeeze_spec t1 k.salt.to_slice g1) ?_)
  rintro ⟨t2, v⟩ ⟨v1, v2, -⟩
  simp only [uncurry_apply_pair, bind_tc_ok]
  have er : (hashed "pingo/key-toss" (s.k.sid ++ bytes a.val) 96).take 32 = bytes (k.rho.from_slice u).val := by
    rw [Refine.Glaze.back_val _ _ (by simpa using u1), u2]; simp [hashed, l3, read_split _ 32 64]
  have es : (hashed "pingo/key-toss" (s.k.sid ++ bytes a.val) 96).drop 32 = bytes (k.salt.from_slice v).val := by
    rw [Refine.Glaze.back_val _ _ (by simpa using v1), v2]; simp [hashed, l3, read_split _ 32 64]
  rw [er, es]
  generalize k.rho.from_slice u = rho, k.salt.from_slice v = salt
  simp only [branch_ok, bind_tc_ok]
  let s' : Run := { s with rho := bytes rho.val, k := { s.k with salt := bytes salt.val } }
  have f : Fixed { k with salt := salt, rho := rho } s' := ⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩
  rw [run_bind, run_ends]
  refine Runs.bind' (check_runs hw f hon l3 rfl) fun c hc => ?_
  dsimp only
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  split_ifs at hc with g
  swap
  · rw [hc, if_neg g]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨c, rfl, c1, c2⟩ := hc
  rw [if_pos g]
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, keygen.KeyGen.bind, bind_assoc, lift, ct.open, ct.open_slice,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Array.to_slice_mut, Refine.Pingo.Nm.full_index, uncurry_apply_pair]
  rw [run_bind]
  refine Runs.bind (contribute_runs hw f l3 rfl rfl ho c.val.deref _ (by rw [deref_val]; exact c1) (by rw [deref_val]; exact c2) _) ?_
  rintro _ _ - ⟨ms, z, rfl, rfl, hz, lz⟩
  refine Runs.some ?_
  have := h.i
  step with Refine.Pingo.Sto.one_shl k.i (by omega) as ⟨g, eg⟩
  refine spec_bind (f.root l3 g (by rw [eg, h.i.1]; exact Nat.testBit_two_pow_self)) fun root hr => ?_
  refine spec_bind (draw_on_spec 64#usize _ 3#u8 root.val) fun sd hs => ?_
  have hs : bytes sd.val.val = s'.drawOn 3 (s'.k.root (2 ^ s'.k.i)) 64 := by rw [hs, hr, eg, h.i.1, h.lasting.2]; rfl
  refine spec_bind (sealing_spec k.sid k.i sd.val.to_slice) fun p hp => ?_
  rw [l3, to_slice_val, hs, h.i.1] at hp
  refine spec_bind (Mldsa.squeeze_spec p k.own.to_slice hp) ?_
  rintro ⟨p1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair]
  step with cover_spec p1 _ _ g1 z.val.slice as ⟨pw, hw'⟩
  obtain ⟨_, w⟩ := pw
  simp only [uncurry_apply_pair] at hw' ⊢
  have eu : bytes (k.own.from_slice u).val = read (s'.sealing s'.k.i (s'.drawOn 3 (s'.k.root (2 ^ s'.k.i)) 64)) 0 64 := by
    rw [Refine.Glaze.back_val _ _ (by simpa using u1), u2, show k.own.to_slice.val.length = 64 by simp]; rfl
  have ew : bytes w.val = xor (partOf s' s'.k.carried ms)
      (read (s'.sealing s'.k.i (s'.drawOn 3 (s'.k.root (2 ^ s'.k.i)) 64)) 64 s'.k.x.part) := by
    rw [hw', show z.val.slice.val = z.val.val from rfl, hz, lz, show k.own.to_slice.val.length = 64 by simp]; rfl
  have lw : w.val.length ≤ 7936 := by
    rw [← bytes_length, ew, Refine.Pingo.xor, List.length_zipWith, Mldsa.read, List.length_ofFn]
    exact (min_le_right ..).trans (by unfold Plan.part Plan.steps; split <;> omega)
  step as ⟨out, eout⟩
  refine spec_bind (extend_spec _ _ (by simp [eout]; omega)) fun o eo => (spec_ok _).2 ?_
  exact ⟨by rw [eo, bytes_append, eout, to_slice_val, eu, deref_val]; exact congrArg _ ew, salt, rho, _, sd, _, rfl, by rw [eu, hs]; exact ew ▸ rfl⟩

end Kg

end Refine.PingoHelped
