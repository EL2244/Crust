import Digest.Proof.Pack
import Refine.Aggregate.Proof.Messages.Formed
import Refine.Aggregate.Statement.Lists
import Refine.Mldsa.Main
open aggregate_verify.api.public_key aggregate_verify.key_list aggregate_verify.register.signature

namespace Refine.Aggregate.Ball
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify Fips204

theorem after_succ (x : ℕ → Fin 256) (n : ℕ) (h : 8 ≤ n) : ballAfter 49 x (n + 1) = ballStep 49 x (ballAfter 49 x n) (x n) := by
  rw [ballAfter, ballAfter, show n + 1 - 8 = n - 8 + 1 by omega, List.range'_concat, List.map_append, List.foldl_append,
    show 8 + 1 * (n - 8) = n by omega]
  rfl

theorem after_full (x : ℕ → Fin 256) {n m : ℕ} (h8 : 8 ≤ n) (hm : n ≤ m) (h : (ballAfter 49 x n).2 = 256) :
    ballAfter 49 x m = ballAfter 49 x n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [after_succ x m (by omega), ih, ballStep, if_neg (by omega)]

theorem verify_bound (b : Bound) (n m : ℕ) (h8 : 8 ≤ n) (hb : b.ball = 256) (hm : m = min n 256) (pk M sig : Common.Bytes) :
    verifyInternal ml65 real { b with ball := m } pk M sig = some true ↔
      verifyInternal ml65 real b pk M sig = some true ∧ (ballAfter 49 (real.H (sig.take 48)) n).2 = 256 := by
  have key : ∀ a, sampleInBall ml65 real { b with ball := m } (sig.take 48) = some a ↔
      sampleInBall ml65 real b (sig.take 48) = some a ∧ (ballAfter 49 (real.H (sig.take 48)) n).2 = 256 := fun a => by
    rw [sampleInBall_eq_some (by decide), sampleInBall_eq_some (by decide), hb]
    simp only [show ml65.tau = 49 from rfl]
    generalize real.H (sig.take 48) = x
    rcases le_total n 256 with c | c
    · rw [hm, min_eq_left c]
      exact ⟨fun h => by rw [after_full _ h8 c h.1]; exact ⟨h, h.1⟩, fun h => by rw [← after_full _ h8 c h.2]; exact h.1⟩
    · rw [hm, min_eq_right c]
      exact ⟨fun h => ⟨h, by rw [after_full _ (by norm_num) c h.1]; exact h.1⟩, fun h => h.1⟩
  have e : (sigDecode ml65 sig).1 = sig.take 48 := by rewrite [Fips204.sigDecode_fun]; rfl
  have a : ∀ r, expandA ml65 real { b with ball := m } r = expandA ml65 real b r := fun _ => rfl
  simp only [verifyInternal, verifyMu_eq, e, a]
  split
  · simp
  · cases (sigDecode ml65 sig).2.2 with
    | none => simp
    | some h =>
      simp only [Option.elim_some, Option.bind_eq_some_iff, key]
      exact ⟨fun ⟨A, hA, c, ⟨h1, h2⟩, h3⟩ => ⟨⟨A, hA, c, h1, h3⟩, h2⟩, fun ⟨⟨A, hA, c, h1, h3⟩, h2⟩ => ⟨A, hA, c, ⟨h1, h2⟩, h3⟩⟩

theorem ball_fits_spec (c : Slice U8) (cap : Usize) (h8 : 8 ≤ cap.val) (h : cap.val ≤ 264) :
    ball_fits c cap ⦃ r => r = true ↔ (ballAfter 49 (real.H (Rust.bytes c.val)) cap.val).2 = 256 ⦄ := by
  unfold ball_fits
  step*
  have hb : Rust.bytes (to_slice_mut_back s2).val = real.h (Rust.bytes c.val) 264 := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [__post, s1_post, Array.repeat_val, List.length_replicate]),
      __post1, Refine.Mldsa.read_h, s1_post, Array.repeat_val, List.length_replicate, List.nil_append]
    rfl
  generalize to_slice_mut_back s2 = a at hb
  have ha : ∀ t (ht : t < a.val.length), a.val[t].val = (real.H (Rust.bytes c.val) t).val := fun t ht => by
    have := congrArg (·[t]?) hb
    have l : t < 264 := by simpa using ht
    rw [Xof.h, List.getElem?_ofFn, dif_pos l, Rust.bytes, List.getElem?_map, List.getElem?_eq_getElem ht] at this
    exact congrArg Fin.val (Option.some.inj this)
  unfold ball_fits_loop
  refine spec_bind (Rust.range_loop _ cap.val (fun i (k : Usize) => 8 ≤ i ∧ k.val + 207 = (ballAfter 49 (real.H (Rust.bytes c.val)) i).2 ∧
    k.val ≤ 49) (fun k : Usize => k.val + 207 = (ballAfter 49 (real.H (Rust.bytes c.val)) cap.val).2) _ _ rfl (by simpa using h8)
    ⟨by simp, by simp [ballAfter], by simp⟩ ?_ ?_) fun k hk => (spec_ok _).2 (by simp only [decide_eq_true_eq]; scalar_tac)
  · rintro i it it' k hi e ⟨i8, hk, k49⟩
    simp only [ball_fits_loop.body, e, bind_tc_ok, after_succ _ _ i8, ballStep]
    split
    · step as ⟨y, hy⟩
      have ey : y.val = (real.H (Rust.bytes c.val) i.val).val := by rw [hy]; exact ha _ _
      simp only [lift, bind_tc_ok]
      have hz : (core.convert.num.FromUsizeU8.from y).val = y.val := by simp
      step as ⟨w, hw⟩
      split
      · step as ⟨k', hk'⟩
        exact ⟨_, rfl, by omega, by rw [if_pos ⟨by scalar_tac, by scalar_tac⟩]; dsimp only; omega, by scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [if_neg (fun q => by scalar_tac)]; exact hk, k49⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [if_neg (fun q => by scalar_tac)]; exact hk, k49⟩
  · rintro it k e ⟨_, hk, _⟩
    simp only [ball_fits_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk⟩

open Aggregate.Reader Refine.Aggregate Classical in
theorem screened : Screened := by
  intro r m i sig hm
  have clone : api.message.Message.Insts.CoreCloneClone.clone m = ok m := by
    unfold api.message.Message.Insts.CoreCloneClone.clone
    obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 m.words fun _ _ => rfl)
    simp [e, Rust.array_clone, lift]
  have eq : ∀ s : header.Version, header.Version.Insts.CoreCmpPartialEqVersion.eq s .Module = ok (decide (s = .Module)) := by
    intro s
    cases s <;> simp [header.Version.Insts.CoreCmpPartialEqVersion.eq, read_discriminant, header.Version.read_discriminant]
  unfold api.two_layer.check_signature KeyList.header KeyList.check_signature KeyList.key
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, header.Header.impl.version, eq, base.demand_eq, bind_tc_ok,
    lift, header.Header.impl.id, clone, PublicKey.as_bytes]
  by_cases hs : r.val.header.version = .Module
  swap
  · simp [hs, Exactly, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [hs, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, true_and]
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice PublicKey) r.val.keys.deref
      (UScalar.cast .Usize i) = ok r.val.keys.val[i.val]? := by
    have : (UScalar.cast .Usize i).val = i.val := by simp
    simp [core.slice.Slice.get, core.slice.index.Usize.get, this, alloc.vec.Vec.deref]
  rw [get]
  cases r.val.keys.val[i.val]? with
  | none => simp [Exactly, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some pk =>
  simp only [core.option.Option.ok_or, bind_tc_ok, Option.mem_def, Option.some.injEq, exists_eq_left']
  by_cases hl : sig.val.length = 3309
  swap
  · have : ¬ sig.len = SIG_BYTES := fun q => hl (by simpa [SIG_BYTES] using congrArg UScalar.val q)
    simp only [this, decide_false, Bool.false_eq_true, if_false, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok, Exactly]
    rw [verifyInternal, verifyMu_eq, if_pos (.inr (by rw [bytes_length]; exact hl))]
    simp
  have : sig.len = SIG_BYTES := UScalar.eq_of_val_eq (by simpa [SIG_BYTES] using hl)
  simp only [this, decide_true, if_true, bind_tc_ok, Array.to_slice_mut]
  step as ⟨s1, h1⟩
  generalize hc : (Array.repeat 3309#usize 0#u8).from_slice s1 = copy
  have ec : copy.val = sig.val := by rw [← hc, h1, Array.from_slice_val _ _ (by simpa using hl)]
  step as ⟨s3, h3, l3⟩
  step as ⟨valid, hv⟩
  have lm : (msgOf m).length = m.len.val := by rw [← h3]; simpa using l3
  have hv' : valid = true ↔ verifyInternal ml65 real Refine.Digest.used (bytes pk.val) (msgOf m) (bytes sig.val) = some true := by
    rw [hv, ← h3, ← ec]; simp only [Array.val_to_slice]; rfl
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ verifyInternal ml65 real
    { Refine.Digest.used with ball := if (msgOf m).length ≤ 71 then 256 else 136 } (bytes pk.val) (msgOf m) (bytes sig.val) = some true)
    ?_ fun b hb => ?_
  · rw [verify_bound Refine.Digest.used (if (msgOf m).length ≤ 71 then 264 else 136) _ (by split <;> omega) rfl (by split <;> rfl),
      ← hv']
    split
    · step as ⟨s5, h5⟩
      step as ⟨s6, h6, l6⟩
      have cap : stream_cap s6.len ⦃ n => n.val = if (msgOf m).length ≤ 71 then 264 else 136 ⦄ := by
        unfold stream_cap ONE_BLOCK_M_PRIME
        split <;> rw [spec_ok] <;> [rw [if_pos (by scalar_tac)]; rw [if_neg (by scalar_tac)]] <;> rfl
      step with cap as ⟨n, hn⟩
      refine spec_mono (ball_fits_spec s5 n (by rw [hn]; split <;> omega) (by rw [hn]; split <;> omega)) fun q hq => ?_
      rw [hq, hn, h5, Array.val_to_slice, ec, List.slice, List.drop_zero, Nat.sub_zero, Rust.bytes_take]
      exact ⟨fun z => ⟨‹_›, z⟩, fun z => z.2⟩
    · simp_all
  · cases b
    · simpa [Exactly, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hb
    · simp only [if_true, bind_tc_ok, spec_ok, Exactly]
      exact ⟨hb.1 rfl, trivial, trivial, trivial, ec⟩

end Refine.Aggregate.Ball
