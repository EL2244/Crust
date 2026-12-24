import Refine.GlazeJoined.Proof.Steer.Trial
/-! # Rate, the names and the test on a key -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val Runs Words64 cshake stream digest two)
open Glaze.Centred (noise noise_runs row_test up64)
open Glaze.Steer.Tab (Each snoc_get fill_row)
open Glaze.Steer (Upto cells_get cells_length abs_spec)
open Fips204 (highBits useHint)
open Mldsa (read r2)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

attribute [local irreducible] trial
theorem skip (S Φ) (r : rows.Row) (bd) (n : ℤ) (picks : Bytes) (l : List ℕ) (h : ∀ t ∈ l, n + (1024 - t : ℕ) < r.core.bar.val) :
    l.foldlM (fun ((n, picks) : ℤ × Bytes) t => if n + (1024 - t : ℕ) < r.core.bar.val then some (n, picks)
    else (trial S Φ r bd t).map fun (y : Bool × Bytes) => (n + y.1.toInt, picks ++ y.2.take (S.P.lambda / 4))) (n, picks) = some (n, picks) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons]; dsimp only; rw [if_pos (h a (by simp))]; exact ih fun t ht => h t (by simp [ht])
/-- A digest of 64 bytes from a stream. -/
theorem drawn {f} (d) (h : Gives d f 0) (a : Std.Array U8 64#usize) {β} (k : Std.Array U8 64#usize → Result β) (P) (hk : ∀ x, bytes x.val = read f 0 64 → k x ⦃ P ⦄) :
    (do let (s, back) ← lift (Array.to_slice_mut a)
        let (_, s1) ← glaze.draw.Draw.fill d s
        k (back s1)) ⦃ P ⦄ := by
  step as ⟨s, back, hs, hb⟩
  have ls : s.length = 64 := by rw [Slice.length, hs]; exact a.property
  step with Glaze.fill_spec d s h as ⟨d1, y, h1, h2, _⟩
  rw [ls] at h1 h2
  exact hk _ (by rw [hb, Glaze.back_val _ _ h1, h2])
theorem rate_runs (hw : Words64) {T S Φ} (r : rows.Row) (h : Frame T S Φ r.core.signers.val) (hr : Facts r)
    (hc : rows.record r ⦃ v => bytes v.val = record r ⦄) (ef : S.P = par (setOf r.core.format)) (bd) :
    Runs (install.rate T r bd) (rate S Φ r (bytes bd.val)) fun x y => (x.1.map fun v => bytes v.2.val) = y ∧ Frame x.2 S Φ r.core.signers.val := by
  have big := hw.max
  have c : rows.TRIALS.val = 1024 := by simp [rows.TRIALS]
  unfold install.rate rate
  simp only [format_set, bind_tc_ok]
  refine Runs.step ?_; step as ⟨p, hp⟩
  have ph : p.hash.val = S.P.lambda / 4 ∧ p.hash.val ≤ 64 := by rw [hp.hash, ef]; exact ⟨rfl, by cases r.core.format <;> decide⟩
  refine Runs.step ?_; step as ⟨m, _⟩
  have key (n : ℕ) : ∀ (T : steer.Table) (k : I64) (v : Vec U8) (t : Usize), t.val + n = 1024 → Frame T S Φ r.core.signers.val → 0 ≤ k.val → k.val ≤ t.val →
      v.val.length ≤ 64 * t.val → Runs (install.rate_loop T r.core.format r.core.t r.core.n r.core.signers r.core.widths r.core.dev1 r.core.dev2 r.core.b
        r.core.level r.core.chain r.core.cell_bits r.core.per_block r.core.number r.core.dev0 r.core.bar r.b5 r.m1 r.slack r.comb r.d0 r.centrings r.moves
        r.groups r.form bd p.hash k v t) ((List.range' t.val n).foldlM (fun ((n, picks) : ℤ × Bytes) t =>
          if n + (1024 - t : ℕ) < r.core.bar.val then some (n, picks) else (trial S Φ r (bytes bd.val) t).map fun (y : Bool × Bytes) =>
            (n + y.1.toInt, picks ++ y.2.take (S.P.lambda / 4))) (k.val, bytes v.val))
        fun x y => Frame x.1 S Φ r.core.signers.val ∧ (x.2.1.val, bytes x.2.2.val) = y ∧ x.2.2.val.length ≤ 64 * 1024 := by
    induction n with
    | zero =>
      intro T k v t e h _ _ lv
      unfold install.rate_loop
      rw [Glaze.loop_turn]
      simp only [install.rate_loop.body, if_neg (show ¬ t < rows.TRIALS by rw [UScalar.lt_equiv]; omega), bind_tc_ok]
      exact Runs.ok ⟨h, rfl, by dsimp only; omega⟩
    | succ n ih =>
      intro T k v t e h k0 k1 lv
      unfold install.rate_loop at ih ⊢
      rw [Glaze.loop_turn]
      simp only [install.rate_loop.body, if_pos (show t < rows.TRIALS by rw [UScalar.lt_equiv]; omega), lift, bind_tc_ok, bind_assoc]
      refine Runs.step ?_; step as ⟨a, ea⟩
      have av := up64 a (by omega)
      refine Runs.step ?_; step as ⟨s, es⟩
      have sv : s.val = k.val + (1024 - t.val : ℕ) := by omega
      split <;> rename_i d
      swap
      · have d : s.val < r.core.bar.val := not_le.1 d
        rw [skip _ _ _ _ _ _ _ fun u hu => by have := (List.mem_range'_1.1 hu).1; omega, bind_tc_ok]
        exact Runs.ok ⟨h, rfl, by dsimp only; omega⟩
      have d : r.core.bar.val ≤ s.val := d
      rw [List.range'_succ, List.foldlM_cons]
      dsimp only
      rw [if_neg (by omega), ← Option.map_eq_map, bind_map_left, bind_assoc,
        show t.val = (UScalar.cast .U16 t).val by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega]
      refine Runs.bind (trial_runs r h hr hc ef bd _) ?_
      rintro ⟨⟨pass, pk⟩, T'⟩ ⟨_, _⟩ - ⟨rfl, rfl, h'⟩
      have cv : (UScalar.cast .U16 t).val = t.val := by rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      have bv := IScalar.cast_fromBool_val_eq .I64 pass
      have bb : 0 ≤ pass.toInt ∧ pass.toInt ≤ 1 := by cases pass <;> decide
      simp only [uncurry_apply_pair, bind_assoc, cv]
      refine Runs.step ?_; step as ⟨k', ek⟩
      refine Runs.step ?_; step as ⟨x, ex, lx⟩
      refine Runs.step ?_; step as ⟨v', ev⟩
      refine Runs.step ?_; step as ⟨t', et⟩
      have := ih T' k' v' t' (by omega) h' (by omega) (by omega) (by rw [ev]; simp only [List.length_append, Slice.length] at *; omega)
      rw [et, ek, bv, ev, bytes_append, ex] at this
      simpa [install.rate_loop.body, lift, ← ph.1, bytes_take, List.slice] using this
  rw [List.range_eq_range']
  refine Runs.map (key 1024 T 0#i64 _ 0#usize rfl h le_rfl le_rfl le_rfl) ?_
  rintro ⟨T', k, v⟩ _ - ⟨h', rfl, lv⟩
  simp only [uncurry_apply_pair]
  split <;> rename_i d
  · exact (spec_ok _).2 ⟨(if_pos d).symm, h'⟩
  step as ⟨s2, e2⟩
  refine spec_bind (Glaze.draw_new_spec (labels "glaze-joined/rate-picks" (by simp)) _ (by simp [e2, Array.make] at lv ⊢; omega)) fun x hx => ?_
  refine drawn x hx _ (fun a => ok (some (k, a), T')) _ fun a ea => (spec_ok _).2 ⟨?_, h'⟩
  rw [if_neg (show ¬ k.val < r.core.bar.val from d), Option.map_some, ea, e2]; simp [parts, digest, Array.make]

variable {r : rows.Row} (hc : rows.record r ⦃ v => bytes v.val = record r ⦄)
include hc
theorem name_spec (bd pd) : install.name r bd pd ⦃ a => bytes a.val = steeringName r (bytes bd.val) (bytes pd.val) ⦄ := by
  unfold install.name
  step with hc as ⟨a, ea⟩
  have la : a.val.length < 2 ^ 10 := by rw [← bytes_length, ea]; exact record_length r
  simp only [lift, bind_tc_ok]
  refine spec_bind (Glaze.draw_new_spec (labels "glaze-joined/steer-name" (by simp)) _ (by simp; omega)) fun x hx => ?_
  step as ⟨s, back, es, ls, eb⟩
  have ls : s.length = 64 := by simpa using ls
  step with Glaze.fill_spec x s hx as ⟨d1, y, h1, h2, _⟩
  rw [ls] at h1 h2
  obtain ⟨-, h⟩ := Glaze.Centred.put_at (l := (Array.repeat 65#usize r.core.number).val) (i := 1) rfl y.val 64 h1 (by simp)
  rw [← eb, List.take_of_length_le (by simp)] at h
  rw [h, h2, steeringName, le_one, ← ea]
  simp [parts, digest, Array.repeat_val, List.replicate]
omit hc in
theorem off_plain (f : form.Form) : core.cmp.PartialEq.ne.trait_default form.Form.Insts.CoreCmpPartialEqForm f form.Form.PLAIN =
    ok (decide (¬ (f.kind.val = 1 ∧ f.level.val = 192))) := by
  have e : form.Form.Insts.CoreCmpPartialEqForm.eq f form.Form.PLAIN = ok (decide (f.kind.val = 1 ∧ f.level.val = 192)) := by
    unfold form.Form.Insts.CoreCmpPartialEqForm.eq form.Form.PLAIN form.PLAIN
    split <;> simp_all [UScalar.eq_equiv]
  rw [ne_of_eq form.Form.Insts.CoreCmpPartialEqForm e]; simp
theorem kept_spec (bd) : install.kept_digest r bd ⦃ a => bytes a.val = keptDigest r (bytes bd.val) ⦄ := by
  unfold install.kept_digest keptDigest
  rw [off_plain, bind_tc_ok]
  by_cases c : r.form.kind.val = 1 ∧ r.form.level.val = 192
  · rw [if_neg (by simpa using c), if_pos c, spec_ok]
  rw [if_pos (decide_eq_true c), if_neg c]
  step as ⟨s, es⟩
  step with hc as ⟨a, ea⟩
  have la : a.val.length < 2 ^ 10 := by rw [← bytes_length, ea]; exact record_length r
  step as ⟨s2, e2⟩
  refine spec_bind (Glaze.draw_new_spec (labels "glaze-joined/pass" (by simp)) _ (by simp [e2, es, Array.make]; omega)) fun x hx => ?_
  refine drawn x hx _ _ _ fun y ey => (spec_ok _).2 ?_
  rw [ey, e2, es, ← ea]; simp [parts, digest, Array.make]
omit hc

theorem within_spec (x : Slice Ints) (n : Usize) (a b : I64) : keys.within x n a b ⦃ r => r = true ↔
    x.val.length = n.val ∧ ∀ y ∈ x.val, ∀ v ∈ ip y, a.val ≤ v ∧ v ≤ b.val ⦄ := by
  have hN := N_val
  unfold keys.within keys.within_loop0
  refine spec_mono (all_loop _ (fun j => ∀ i < 256, a.val ≤ ((x.val[j]!).val[i]!).val ∧ ((x.val[j]!).val[i]!).val ≤ b.val) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' s _ hj e
    have hj : j.val < x.val.length := by simpa using hj
    simp only [keys.within_loop0.body, e, bind_tc_ok]
    unfold keys.within_loop0_loop0
    refine spec_bind (all_loop _ (fun i => a.val ≤ ((x.val[j.val]!).val[i]!).val ∧ ((x.val[j.val]!).val[i]!).val ≤ b.val) _ _ _ (by simp) ?_ ?_)
      fun t ht => (spec_ok _).2 ⟨_, rfl, by simpa [hN] using ht⟩
    · intro i it it' s _ hi e
      rw [hN] at hi
      simp only [keys.within_loop0_loop0.body, e, bind_tc_ok]
      step with slice_read x j hj as ⟨row, er⟩
      step with read_spec row i hi as ⟨y, ey⟩
      rw [← er, ← ey]
      split
      · rename_i c
        step with slice_read x j hj as ⟨row', er'⟩
        step with read_spec row' i hi as ⟨y', ey'⟩
        rw [er', ← er, ← ey] at ey'
        exact ⟨_, rfl, by rw [Bool.and_eq_true, decide_eq_true_iff, ey']; exact and_congr_right fun _ => (and_iff_right c).symm⟩
      · rename_i c
        rw [bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by rw [Bool.and_false]; exact ⟨nofun, fun z => absurd z.2.1 c⟩⟩
    · intro it it' s e; simp [keys.within_loop0_loop0.body, e]
  · intro it it' s e; simp [keys.within_loop0.body, e]
  · rw [hr, decide_eq_true_iff, UScalar.eq_equiv]
    refine and_congr (by simp) ⟨fun h y hy v hv => ?_, fun h j _ hj i hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
      rw [Glaze.ip_get, ← getElem!_pos x.val j hj]; exact h j (Nat.zero_le _) (by simpa using hj) i hi
    · have hj : j < x.val.length := by simpa using hj
      rw [← Glaze.ip_get _ i hi, getElem!_pos x.val j hj]; exact h _ (List.getElem_mem _) _ (Vector.getElem_mem hi)
theorem key_fits_spec (r : rows.Row) (p : glaze.fips.Public) : keys.key_fits r p ⦃ b => b = true ↔ KeyFits r p ⦄ := by
  have e : glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq p.format r.core.format = ok (decide (p.format = r.core.format)) := by
    cases p.format <;> cases r.core.format <;>
      simp [glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, glaze.params.Format.read_discriminant]
  unfold keys.key_fits KeyFits
  step as ⟨k, ek⟩
  rw [e, bind_tc_ok, ← ek]
  by_cases c : p.format = r.core.format
  · rw [if_pos (decide_eq_true c)]
    split
    · rename_i d
      step with within_spec p.t0.deref k (-4095)#i64 4096#i64 as ⟨b, hb⟩
      rw [hb, deref_val]
      exact ⟨fun z => ⟨c, by rw [← d]; simp, z.1, z.2⟩, fun z => z.2.2⟩
    · rename_i d
      exact (spec_ok _).2 ⟨nofun, fun z => absurd (UScalar.eq_of_val_eq (by simpa using z.2.1)) d⟩
  · rw [if_neg (by simpa using c)]
    exact (spec_ok _).2 ⟨nofun, fun z => absurd z.1 c⟩

end Refine.GlazeJoined.Steers
