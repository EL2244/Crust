import Refine.NunatakCores.Proof.Coordinator.Sums.Xor
import Refine.NunatakCores.Proof.Coordinator.Sums.Tags
import Refine.NunatakCores.Proof.View
import Refine.NunatakCores.Proof.Profile
import Refine.Mldsa.Proof.Verify
/-! # Sums of answers, replies and the signature -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof Sums

theorem Sums.ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem Sums.error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl
/-- Assemble, then verify. -/
theorem Sums.signing (key : mldsa.verify.PublicKey) (pk : Bytes) (A : Vector (Vector Fips204.Rq 5) 6) (c : Mldsa.Poly) (ct mu : Array U8 64#usize)
    (z : Array Mldsa.Poly 5#usize) (w1 : Array Mldsa.Poly 6#usize) (sig : Slice U8) (k1 : key.set = .MlDsa65) (hA : Mldsa.IsMatrix key.a A)
    (hk : Mldsa.IsPublic key pk) (hc : Mldsa.Red c) (hz : Mldsa.AllRed z.val 5) (hs : sig.val.length = (Mldsa.par .MlDsa65).sigLen) :
    (do let (made, s6) ← key.assemble_for c ct.to_slice z.to_slice w1.to_slice sig
        if made = true then do
          let b ← key.verify_mu mu (alloc.vec.Vec.deref ⟨s6⟩)
          if b = true then ok (core.result.Result.Ok (some ⟨s6⟩)) else ok (core.result.Result.Ok none)
        else ok (core.result.Result.Ok none) : Result (core.result.Result (Option (alloc.vec.Vec U8)) Abort)) ⦃ r =>
      ∃ x, r = .Ok x ∧ x.map (bytes ·.val) = (Mldsa.assembleOn Fips204.ml65 A (Mldsa.centre1 (Mldsa.rq c)) pk ((bytes ct.val).take 48)
        (Mldsa.vq z.val 5) (Mldsa.vi w1.val 6)).filter fun s => Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used pk (bytes mu.val) s = some true ⦄ := by
  obtain ⟨set, a, t1, tr⟩ := key
  cases k1
  step with Mldsa.assemble_for_spec ⟨.MlDsa65, a, t1, tr⟩ A c ct.to_slice z.to_slice w1.to_slice sig
    ⟨hk.1, hA, hk.2.2.1, hk.2.2.2.1, rfl⟩ hc as ⟨made, s, h1, h2, h3⟩
  simp only [to_slice_val] at h1 h3
  split
  · rename_i m
    have e : Mldsa.assembleOn Fips204.ml65 A (Mldsa.centre1 (Mldsa.rq c)) pk ((bytes ct.val).take 48) (Mldsa.vq z.val 5) (Mldsa.vi w1.val 6) =
      some (bytes s.val) := h3 m
    step with Mldsa.verify_mu_spec _ mu _ hk as ⟨b, hb⟩
    have hb : b = true ↔ Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used pk (bytes mu.val) (bytes s.val) = some true := by
      rw [deref_val] at hb; exact hb
    rw [e]
    split
    · rename_i g
      exact (spec_ok _).2 ⟨_, rfl, by rw [Option.filter_some, if_pos (by simpa using hb.1 g)]; rfl⟩
    · rename_i g
      exact (spec_ok _).2 ⟨_, rfl, by rw [Option.filter_some, if_neg (by simpa using fun x => g (hb.2 x))]; rfl⟩
  · rename_i m
    have e : Mldsa.assembleOn Fips204.ml65 A (Mldsa.centre1 (Mldsa.rq c)) pk ((bytes ct.val).take 48) (Mldsa.vq z.val 5) (Mldsa.vi w1.val 6) = none := by
      refine Option.not_isSome_iff_eq_none.1 fun x => m (h1.2 ⟨?_, hs, hz, ?_, x⟩)
      · rw [ct.property]; show 48 ≤ 64; norm_num
      · rw [w1.property]; exact le_rfl
    exact (spec_ok _).2 ⟨_, rfl, by rw [e]; rfl⟩
theorem Sums.reply_whole {p : profile.Profile} (h : Row p) (s : ℕ) (h0 : s ≠ 0) : (replyBytes p s * 8 / 23 * 23 + 7) / 8 = replyBytes p s := by
  obtain ⟨-, ⟨k, hk⟩, -⟩ := h.block_eq
  unfold replyBytes
  rw [if_neg h0]
  split <;> omega
/-- The view takes the common part. -/
theorem Sums.ending (W : Words64) (c : Coordinator) (f : coordinator.Live) (v : alloc.vec.Vec U8) (pr : alloc.vec.Vec (alloc.vec.Vec U8))
    (hp : Row c.group.profile) (hL : IsLimits c.limits c.group.profile (tOf c.group)) (hf : FitLive c.group.profile f)
    (hv : v.val.length ≤ 2 ^ 13) (hs : pr.val = [] ∨ Sizes (strings pr.val) (T c.group.profile) 64) :
    (do let (r, v1) ← view.View.take f.view c.limits f.sent (alloc.vec.Vec.deref v)
        ok (r, { f with view := v1, common := v, «private» := pr })) ⦃ r f' => f'.of = f.of ∧ f'.sent = f.sent ∧
      match (do let (view, passes) ← take c.group.profile (tOf c.group) (NunatakCores.live f).view (NunatakCores.live f).sent (bytes v.val)
                pure ({ NunatakCores.live f with common := bytes v.val, sums := strings pr.val, view }, passes) : Except Abort (Live × Bool)) with
      | .ok (s, passes) => r = .Ok passes ∧ NunatakCores.live f' = s ∧ FitLive c.group.profile f'
      | .error e => r = .Err e ⦄ := by
  step with take_spec W f.view f.sent _ hp hL hf.2.1 as ⟨r, v1, h1, h2⟩
  rw [deref_val] at h2
  dsimp only [NunatakCores.live]
  cases e : take c.group.profile (tOf c.group) (shown f.view) f.sent.val (bytes v.val) with
  | error x => rw [e] at h2; exact h2.1
  | ok x =>
    obtain ⟨s, b⟩ := x
    rw [e] at h2
    exact ⟨h2.1, by rw [← h2.2], hf.1, h1, hv, hs⟩

/-- add, on T answers that hold the step's bytes from place i on. After a refusal only the attempt's name and step are read. -/
@[step] theorem add_live_spec (W : Words64) (c : Coordinator) (f : coordinator.Live) (answers : Slice (alloc.vec.Vec U8)) (i : Usize)
    (hp : Row c.group.profile) (hL : IsLimits c.limits c.group.profile (tOf c.group)) (hf : FitLive c.group.profile f)
    (hs : f.sent.val ≤ c.group.profile.stages.val + 1) (ht : answers.val.length = T c.group.profile) (hi : i.val < 2 ^ 20)
    (ha : ∀ a ∈ answers.val, i.val + sentBytes c.group.profile f.sent.val ≤ a.val.length) :
    Coordinator.add c f answers i ⦃ r f' => f'.of = f.of ∧ f'.sent = f.sent ∧
      match (NunatakCores.live f).add c.group (strings answers.val) i.val with
      | .ok (s, passes) => r = .Ok passes ∧ NunatakCores.live f' = s ∧ FitLive c.group.profile f'
      | .error e => r = .Err e ⦄ := by
  have M := Take.usize_max W
  have hf8 := hp.f_le
  have hb := hp.block_eq
  have hr := replyBytes_le hp f.sent.val
  unfold Coordinator.add Live.add
  step with reply_bytes_spec W f.sent hp hL as ⟨len, hl⟩
  have ha1 : ∀ a ∈ answers.val, i.val + len.val ≤ a.val.length := fun a h => by
    have := ha a h; unfold sentBytes at this; rw [hl]; unfold replyBytes at *; split_ifs at * <;> omega
  have es : (NunatakCores.live f).sent = f.sent.val := rfl
  split
  · rename_i h0
    have h0 : f.sent.val = 0 := by scalar_tac
    step with xor_spec answers i len ha1 as ⟨v, v1, v2⟩
    rw [if_neg (by scalar_tac)]
    refine spec_mono (ending W c f v f.«private» hp hL hf (by omega) hf.2.2.2) ?_
    rintro ⟨r, f'⟩ h
    simp only [es, if_pos h0, if_neg (show ¬ c.group.profile.stages.val < f.sent.val by omega), ← hl, ← v2]
    exact h
  · rename_i h0
    have h0 : f.sent.val ≠ 0 := by scalar_tac
    step as ⟨n8, e8⟩
    step as ⟨n, en⟩
    have whole : (n.val * 23 + 7) / 8 = len.val := by rw [en, e8, hl]; exact reply_whole hp _ h0
    step with sum_spec W answers i n (by omega) (by rw [whole]; exact ha1) as ⟨r, hr'⟩
    rw [whole, en, e8] at hr'
    simp only [es, if_neg h0, ← hl]
    rcases Take.cases hr' with ⟨rfl, e⟩ | ⟨x, l, rfl, e, hx⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e, orElse, ok_bind, error_bind]
    · have hx : nats x.val = l := hx
      obtain ⟨ls, -, el⟩ := Option.map_eq_some_iff.1 e
      have xl : x.val.length = n.val := by rw [← nats_length, hx, ← el, added_length, en, e8]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with put_values_spec W (alloc.vec.Vec.new U8) x.deref 23#usize (by simp) (by rw [deref_val]; omega) (by simp) (fun y hy =>
        lt_trans (added_lt (m := q) (by norm_num) ls y.val (by rw [el, ← hx]; exact List.mem_map.2 ⟨y, deref_val x ▸ hy, rfl⟩)) (by show _ < 2 ^ 23; norm_num)) as ⟨v, hv⟩
      have hv : bytes v.val = pack 23 l := by rw [hv, deref_val, hx]; simp
      have vl : v.val.length = len.val := by rw [← bytes_length, hv, ← whole, ← xl, ← nats_length, hx]; simp [pack]
      simp only [e, Option.map_some, orElse, ← hv]
      split
      · rename_i h1
        have h1 : c.group.profile.stages.val < f.sent.val := by scalar_tac
        step as ⟨j, ej⟩
        step with tags_spec W answers j (by rw [ht]; simp [T]) (fun a h => by
          have := ha a h; unfold sentBytes at this; rw [ej, hl, ht]; unfold replyBytes T at *; split_ifs at * <;> omega) as ⟨r, hr2⟩
        rw [ej] at hr2
        simp only [if_pos h1]
        rcases Take.cases hr2 with ⟨rfl, e2⟩ | ⟨pr, l2, rfl, e2, h2⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e2, ok_bind, error_bind]
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          have := tagSums_sizes e2
          rw [← h2, show (strings answers.val).length = T c.group.profile by simpa [strings]] at this
          refine spec_mono (ending W c f v pr hp hL hf (by omega) (.inr this)) ?_
          rintro ⟨r, f'⟩ h
          simp only [e2, ← h2]
          exact h
      · rename_i h1
        have h1 : ¬ c.group.profile.stages.val < f.sent.val := by scalar_tac
        refine spec_mono (ending W c f v f.«private» hp hL hf (by omega) hf.2.2.2) ?_
        rintro ⟨r, f'⟩ h
        simp only [if_neg h1]
        exact h
/-- finish, on T answers that hold at least the bytes of a release. -/
@[step] theorem finish_live_spec (W : Words64) (c : Coordinator) (f : coordinator.Live) (mu : Array U8 64#usize) (answers : Slice (alloc.vec.Vec U8))
    (hg : FitGroup c.group) (hk : c.key.set = .MlDsa65 ∧ c.key.a = c.group.a ∧ Mldsa.IsPublic c.key (bytes c.group.pk.val))
    (hL : IsLimits c.limits c.group.profile (tOf c.group)) (hf : FitLive c.group.profile f) (hn : 1280 ≤ f.g.val.length)
    (ha : ∀ a ∈ answers.val, sentBytes c.group.profile (c.group.profile.stages.val + 2) ≤ a.val.length) :
    Coordinator.finish c f mu answers ⦃ r => Matches (fun x y => x.map (bytes ·.val) = y) r
      ((NunatakCores.live f).finish c.group (bytes mu.val) (strings answers.val)) ⦄ := by
  have hp := hg.row
  obtain ⟨k1, k2, k3⟩ := hk
  unfold Coordinator.finish Live.finish
  step with release_bits_spec W hp as ⟨o, ho⟩
  step with released_spec W c.group.profile answers o ho (fun b hb => (hp.release.1 b hb).2) (fun e a h => by
    have := ha a h; unfold sentBytes at this; rw [if_neg (by omega), if_neg (by omega), e] at this; exact this) as ⟨r, hr⟩
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨x, l, rfl, e, hx, xl⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e, orElse, ok_bind, error_bind, Matches]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with response_spec W f.view f.g.deref x.deref hp hL hf.2.1 (by rwa [deref_val]) (by rw [deref_val]; omega) as ⟨z, hz, rz⟩
    have eg : (NunatakCores.live f).g.map (·.val) = nats f.g.val := by simp [NunatakCores.live, bytes, nats]
    rw [deref_val, deref_val, hx] at hz
    simp only [e, orElse, eg, show (NunatakCores.live f).view = shown f.view from rfl, ok_bind, ← hz]
    cases z with
    | none => simp [ok_bind, error_bind, Matches]
    | some z =>
      simp only [Option.map_some]
      step as ⟨n, hn⟩
      step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n rfl as ⟨sig, hs, ls⟩
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      refine spec_mono (signing c.key _ (matrix c.group) f.view.c f.view.c_tilde mu z f.view.w1 sig.slice k1 (k2 ▸ hg.matrix.2) k3 hf.2.1.c.1
        (rz z rfl) (by rw [← hn]; exact ls)) ?_
      rintro _ ⟨y, rfl, hy⟩
      exact hy

end Refine.NunatakCores.Proof.Coord
