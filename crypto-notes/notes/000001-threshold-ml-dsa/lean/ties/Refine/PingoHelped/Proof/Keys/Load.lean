import Refine.PingoHelped.Proof.Keys.Setup
/-! # describe, named, verify and load -/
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
open Refine.Pingo Refine.Pingo.Kg

theorem err {T δ : Type} {Q : T → δ → Prop} (e : Abort) : Runs (ok (.Err e : core.result.Result T Abort)) (some (.error e)) (Res Q) := Runs.ok rfl
theorem record_le (x : Plan) : x.record ≤ 8224 := by have := part_le x; unfold Plan.record; omega
theorem record_run (x : Plan) (b : Bytes) :
    (recorded x b).run = some (.error .Malformed) ∨ ∃ y, (recorded x b).run = some (.ok (y, [])) ∧ recordText y = b := by
  have : Soft (recorded x) := by
    unfold recorded image'
    exact .bind (.take _) fun _ => .bind (.take _) fun _ => .bind (.take _) fun _ => .bind (.take _) fun _ => .bind (.take _) fun _ =>
      .bind (.take _) fun _ => .bind (.orElse _) fun _ => .bind (.bind (.take _) fun _ => .bind (.orElse _) fun _ => .bind (.need _) fun _ => .pure _)
      fun _ => .bind .done fun _ => .pure _
  refine (this b).imp_right fun ⟨y, h⟩ => ⟨y.1, ?_⟩
  have h0 := h
  unfold recorded image' at h
  generalize e₂ : List.replicate 1536 23 = w2 at h
  obtain ⟨v1, e1, h⟩ := bind_ok h
  obtain ⟨v2, e2, h⟩ := bind_ok h
  obtain ⟨v3, e3, h⟩ := bind_ok h
  obtain ⟨v4, e4, h⟩ := bind_ok h
  obtain ⟨v5, e5, h⟩ := bind_ok h
  obtain ⟨v6, e6, h⟩ := bind_ok h
  obtain ⟨v7, e7, h⟩ := bind_ok h
  obtain ⟨v8, e8, h⟩ := bind_ok h
  obtain ⟨v9, e9, h⟩ := bind_ok h
  obtain ⟨u1, f1, e8⟩ := bind_ok e8
  obtain ⟨u2, f2, e8⟩ := bind_ok e8
  obtain ⟨u3, f3, e8⟩ := bind_ok e8
  rw [run_need] at f3
  rw [run_done] at e9
  split_ifs at f3 e9 with c1 c2 <;> cases f3 <;> cases e9
  cases e8; cases h
  dsimp only at c2
  refine ⟨by rw [h0, c2], ?_⟩
  have len : v7.1.length = x.steps := by
    rw [run_orElse, getBits] at e7
    split_ifs at e7
    · cases e7; simp
    · cases e7
  rw [took e1, took e2, took e3, took e4, took e5, took e6, (got_bits e7).1, ← (got_bits e7).2, took f1, (got_bits f2).1, ← (got_bits f2).2, c2]
  unfold recordText
  rw [e₂, len]
  simp only [List.append_assoc, List.append_nil]

theorem record_of_does (hw : Words64) (desc : Slice U8) :
    Doing (fun n x => n.val = x.record ∧ n.val ≤ 8224) (keygen.record_of desc) (planOf (bytes desc.val)) := by
  intro m
  have e : (planOf (bytes desc.val) m).run = (planned (bytes desc.val)).run >>= fun
      | .ok v => some (.ok (v.1, m)) | .error e => some (.error e) := by
    unfold planOf
    generalize planned (bytes desc.val) = z
    rcases z with _ | _ | _ <;> rfl
  unfold keygen.record_of
  rw [e]
  refine Runs.step ?_; step with reader_new_spec desc as ⟨r, _, hr⟩
  refine (plan_reads hw hr).bind (fun p r1 x s1 _ hp h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, rows.Plan.impl.row]
  refine Runs.step ?_; step with (fraction_len_spec hp.1).2.2 as ⟨n, hn⟩
  exact Runs.ok (by exact And.intro hn ⟨hn ▸ record_le x, rfl⟩)

theorem reserve_eq (v : alloc.vec.Vec U8) (n : Usize) : keygen.reserve v n = ok (.Ok (), v) := by
  simp only [keygen.reserve, alloc.vec.Vec.try_reserve_exact, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true]
theorem append_eq (v : alloc.vec.Vec U8) (s : Slice U8) :
    keygen.append v s = (do let o ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s; ok (.Ok (), o)) := by
  simp only [keygen.append, reserve_eq, bind_tc_ok, uncurry_apply_pair, branch_ok]
theorem describe_spec (hw : Words64) {p x} (hp : IsPlan p x) (hv : x.Valid) (keys : Slice (alloc.vec.Vec U8)) : keygen.describe p keys ⦃ r =>
    Res (fun a b => bytes a.val = b) r (if keys.length = x.row.N ∧ ∀ v ∈ keys.val, v.length = 4160 then .ok (x.head ++ (owned keys.val).flatten)
      else .error .Malformed) ⦄ := by
  have sm := hv.small
  have n := IsPlan.n hp
  have m64 := hw.max
  have w : keygen.whole keys ⦃ b => (b = true ↔ ∀ v ∈ keys.val, v.length = 4160) ⦄ := by
    unfold keygen.whole keygen.whole_loop
    refine index_loop _ (fun n (b : Bool) => b = true ↔ ∀ v ∈ keys.val.take n, v.length = 4160) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' b hj e q
      have hj : j.val < keys.val.length := by simpa using hj
      simp only [keygen.whole_loop.body, e, bind_tc_ok, uncurry_apply_pair, keys_eq]
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hj, List.forall_mem_append, ← q, ← hv]
      simp [UScalar.eq_equiv]
    · rintro it it' b e q
      simp only [keygen.whole_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using q⟩
  unfold keygen.describe
  step with w as ⟨b, hb⟩
  split
  swap
  · rename_i c; rw [if_neg fun g => c (hb.2 g.2)]; exact (spec_ok _).2 rfl
  have all := hb.1 ‹_›
  simp only [rows.Plan.impl.row, bind_tc_ok]
  split
  · rw [if_neg fun g => by scalar_tac]; exact (spec_ok _).2 rfl
  have len : keys.length = x.row.N := by scalar_tac
  rw [if_pos ⟨len, all⟩]
  step with (listed hw p x hp hv).1 as ⟨o, ho⟩
  have lo : o.val.length ≤ 1000 := by
    have := sm.lists.1; have := sm.row
    have c : x.line.count ≤ 25 := by unfold Line.count Plan.row at *; split_ifs <;> omega
    have f (l : List ℕ) (k) : (l.flatMap (le k)).length = k * l.length := by
      rw [List.length_flatMap, List.map_congr_left fun a _ => le_length k a]; simp [mul_comm]
    rw [← bytes_length, ho, Plan.head, Plan.fixed]
    simp only [List.length_append, f, Line.numbers, List.range_succ, List.range_zero]
    simp; omega
  have : keygen.describe_loop ⟨0#usize, keys.len⟩ keys o ⦃ v => bytes v.val = x.head ++ (owned keys.val).flatten ⦄ := by
    unfold keygen.describe_loop
    refine index_loop _ (fun n (v : alloc.vec.Vec U8) => bytes v.val = x.head ++ (owned (keys.val.take n)).flatten ∧ v.val.length ≤ 1000 + 4160 * n)
      _ _ _ _ (by simp) ⟨by simp [ho, owned], by simpa using lo⟩ ?_ ?_
    · rintro j it it' v hj e ⟨q1, q2⟩
      have hj : j.val < keys.val.length := by simpa using hj
      simp only [keygen.describe_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, hu⟩
      have lu : u.val.length = 4160 := all u (hu ▸ List.getElem_mem hj)
      have := sm.row
      refine spec_bind (extend_spec _ _ (by simp [lu]; simp at len; omega)) fun o1 h1 => (spec_ok _).2 ⟨_, rfl, ?_, by simp [h1, lu]; omega⟩
      rw [h1, List.take_succ_eq_append_getElem hj, bytes_append, q1, ← hu]; simp [owned]
    · rintro it it' v e ⟨q1, -⟩
      simp only [keygen.describe_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using q1⟩
  have n25 := sm.row
  simp only [keys_eq, bind_tc_ok]
  step as ⟨z, _⟩
  simp only [reserve_eq, bind_tc_ok, uncurry_apply_pair, branch_ok]
  step with this as ⟨v, hv⟩
  exact hv

theorem heads : Describes := fun hw => ⟨fun _ _ keys hp hv => describe_spec hw hp hv keys, fun desc x => by
  unfold keygen.named headed
  simp only [run_bind]
  refine An.doing_bind (record_of_does hw desc) _ (fun n p ⟨hn, _⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine (number_reads hr).bind (fun i r1 i' s1 _ ⟨hi, li⟩ h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hi
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (take_at h1 n _ hn).bind (fun a r2 a' s2 _ ha h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  obtain rfl := ha.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with Refine.Pingo.Kg.kid_spec a as ⟨k, hk⟩
  refine Runs.step ?_; step as ⟨v, hv⟩
  exact Runs.ok (show (_, _, _) = _ by rw [hk, hv])⟩

variable [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64)
include hC hw
theorem verify_does (desc x cert : Slice U8) (kid : Digest) : Doing (fun g y => IsRecord g y.1 y.2 ∧ g.kid = kid)
    (keygen.verify desc kid x cert) (underKid (bytes kid.val) (bytes x.val) (verified C (bytes desc.val) (bytes x.val) (bytes cert.val))) := by
  intro m
  unfold keygen.verify underKid verified
  refine Runs.step ?_; step with Refine.Pingo.Kg.kid_spec x as ⟨a, ha⟩
  have same (b : Digest) : b = kid ↔ bytes b.val = bytes kid.val := by rw [bytes_inj, Array.eq_iff]
  rw [array_ne, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases ck : a = kid
  swap
  · rw [if_pos (by simpa using ck), if_neg fun q => ck ((same a).2 (ha.trans q))]; exact Runs.ok rfl
  subst ck
  rw [if_neg (by simp), if_pos ha.symm]
  dsimp only
  rw [run_bind]
  refine An.doing_bind (read_does hC hw desc) m (fun s ⟨p, keys⟩ ⟨h, _⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  dsimp only at h
  simp only [branch_ok, bind_tc_ok, rows.Plan.impl.row, run_bind, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length]
  refine Runs.step ?_; step with (fraction_len_spec h.plan.1).2.2 as ⟨n, hn⟩
  by_cases c : x.val.length = p.record
  swap
  · rw [if_pos (by scalar_tac), if_neg fun e => c e.1]; exact Runs.ok rfl
  rw [if_neg (by scalar_tac)]
  refine Runs.step ?_; step with certified_spec hC h a cert as ⟨r, hr⟩
  rw [hr, ha]
  by_cases c1 : cert.val.length = 4627 * p.row.N
  swap
  · rw [if_neg c1, if_neg fun e => c1 e.2]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos c1, if_pos (And.intro c c1)]
  dsimp only
  split_ifs with c2
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Refine.Pingo.run_within]
  have := records hw s.plan p h.plan.1 h.plan.2 s.did x
  rw [h.did] at this
  rcases record_run p (bytes x.val) with q | ⟨y, q, eb⟩ <;> rw [q] at this ⊢
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists this; rw [e]; exact Runs.ok rfl
  simp only [Option.map_some, if_true, Option.bind_some] at this ⊢
  split_ifs at this ⊢
  · obtain ⟨_, e, g, rfl, -, hg⟩ := spec_imp_exists this
    rw [e]; exact Runs.ok (by exact And.intro hg (And.intro ((same _).2 (by rw [hg.names.2.2, eb, ha])) rfl))
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists this; rw [e]; exact Runs.ok rfl
set_option maxRecDepth 40000 in
theorem load_runs (desc x cert : Slice U8) (kid : Digest) (j : Usize) : Runs (keygen.load desc (kid, j) x cert)
    (loaded C (bytes desc.val) (bytes kid.val) j.val (bytes cert.val) (bytes x.val)).run (Res fun s y => IsStore s y.1.1 y.1.2) := by
  unfold keygen.load loaded
  simp only [uncurry_apply_pair, run_bind, run_get, Option.bind_eq_bind, Option.bind_some, lift]
  refine An.doing_bind (record_of_does hw desc) _ (fun n p ⟨hn, ln⟩ => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine (number_reads hr).bind (fun i r1 i' s1 _ ⟨hi, li⟩ h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hi
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (take_at h1 n _ hn).bind (fun a r2 a' s2 _ ha h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  obtain rfl := ha.1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨u, hu⟩
  refine Runs.step ?_; step as ⟨v, hv⟩
  have : (core.num.Usize.saturating_sub x.len v).val = (bytes x.val).length - (p.record + 34) := by
    simp [core.num.Usize.saturating_sub, UScalar.saturating_sub, hv, hu, hn]
    refine (Nat.mod_eq_of_lt (by have := x.property; have := hw.max; rw [show System.Platform.numBits = 64 from hw]; omega)).trans (by omega)
  rw [← this]
  refine (take_reads h2 _).bind (fun b r3 b' s3 _ ⟨hb, _⟩ h3 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases cj : i.val = j.val
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using cj), if_neg cj]; exact err _
  rw [if_neg (by simpa [UScalar.eq_equiv] using cj), if_pos cj]
  dsimp only
  refine An.doing_bind (verify_does hC hw desc a cert kid) s3 (fun g ⟨ρ, y⟩ ⟨hg, hk⟩ => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact err e
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, run_bind]
  refine Runs.step ?_; step with tag_spec g.kid i b as ⟨z, hz⟩
  refine (take_at h3 32#usize 32 (by simp)).bind (fun t r4 t' s4 _ ⟨et, lt⟩ _ _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err e
  subst et
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_need, run_pure, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with same_spec z.val.to_slice t (by simpa using lt.symm) as ⟨e, he⟩
  rw [to_slice_val, hz, hk, eq_comm (b := bytes t.val)] at he
  by_cases c : e = true
  swap
  · rw [if_neg c, if_neg (mt he.2 c)]; exact err _
  rw [if_pos c, if_pos (he.1 c)]
  simp only [alloc.sync.Arc.new, Mem.copy_eq, bind_assoc, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨w, ew⟩
  dsimp only at hg
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (store_new_spec hw ⟨g⟩ hg i w)
  rw [eo]
  dsimp only at ho
  rw [hk, alloc.vec.Vec.length, ew] at ho
  by_cases c2 : i.val < ρ.row.N
  swap
  · rw [if_pos c2] at ho; rw [ho, if_neg c2]; exact err _
  rw [if_neg (not_not.2 c2)] at ho
  rw [if_pos c2]
  simp only [bytes_length]
  split_ifs at ho with c3
  · rw [ho, if_neg c3]; exact err _
  · obtain ⟨s, rfl, hs⟩ := ho
    rw [if_pos (not_not.1 c3)]; exact Runs.ok hs
omit hC hw [Keys] in
theorem loads : Loads := fun _ hC hw d x c => ⟨fun kid => (verify_does hC hw d x c kid []).mono fun
    | .Ok _, .ok _, _, q => q.1 | .Err _, .error _, _, q => q | .Ok _, .error _, _, q => q | .Err _, .ok _, _, q => q, load_runs hC hw d x c⟩

end Kg

end Refine.PingoHelped
