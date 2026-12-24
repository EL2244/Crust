import Refine.Serac.Proof.Coordinator.Sums.Tags
import Refine.Serac.Proof.Coordinator.Digests
import Refine.Serac.Proof.Answer.Relay
import Refine.Serac.Proof.Answer.Statistic
import Refine.Serac.Proof.Release
import Refine.Serac.Proof.Release.Base
import Refine.NunatakCores.Proof.Coordinator.Sums
import Refine.Mldsa.Proof.Ring
/-! # Sums of answers, replies and the signature -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof
open Refine.NunatakCores (block)
open Refine.NunatakCores.Proof.Coord.Sums (map_loop ext_nats nats_get unpackQ_lt get_lt is_ok_spec)
open Refine.NunatakCores.Proof.Coord.Sums (ok_bind error_bind)
open Refine.NunatakCores.Proof (block_spec' wordAt vq_eq byPlace_congr allUnder_iff)
open Fips204 (ml65 real verifyMu centre norm)
open Refine.Mldsa (used centre1 assembleOn)

theorem try_ok {α : Type} (x : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result α Abort) = ok (.Continue x) := rfl
theorem try_err {α : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Abort) = ok (.Break (.Err e)) := rfl

/-- The common part of a reply, and what the view makes of it. -/
def commonOf (p : Profile) (S : ℕ) (answers : List Bytes) (step : ℕ) : Except Abort Bytes :=
  if step = 0 then .ok (topReply p S answers) else orElse .Malformed ((stageReply p S answers).bind fun a =>
    (if step = stages p then maskReply p S answers else some []).map (a ++ ·))
def shows (p : Profile) (x : Live) (common : Bytes) : Except Abort (Live × Bool) :=
  take p x.view x.sent common >>= fun y => .ok ({ x with view := y.1, d := next x.d common, common }, y.2)
theorem add_eq (p : Profile) (S : ℕ) (all : List Bytes) (x : Live) {answers} (e : answers = unsealAll p S x.d x.sent all) :
    x.add p S all = commonOf p S answers x.sent >>= fun common =>
    (if x.sent = stages p ∧ p.kind = .First then orElse .Malformed (tagReplies p S answers) else .ok x.sums) >>= fun sums =>
      shows p { x with sums } common := by
  unfold Live.add commonOf
  rw [← e]
  have two (a : Prop) : a = True ∨ a = False := by by_cases h : a <;> simp [h]
  rcases two (x.sent = 0) with z | z <;> rcases two (x.sent = stages p) with y | y <;> rcases two (p.kind = .First) with k | k <;>
    simp only [z, y, k, if_true, if_false, and_self, and_true, and_false] <;>
    cases stageReply p S answers <;> cases maskReply p S answers <;> rfl

theorem show_spec (W : Words64) (c : Coordinator) (x : coordinator.Live) (v : alloc.vec.Vec U8) (hc : FitCoordinator c)
    (hx : FitLive c.group.profile c.signers.val x) (hv : v.val.length ≤ 2 ^ 13) :
    Coordinator.show c x v ⦃ r x' => x'.of = x.of ∧ x'.sent = x.sent ∧
      match shows c.group.profile (live x) (bytes v.val) with
      | .ok (s, passes) => r = .Ok passes ∧ live x' = s ∧ FitLive c.group.profile c.signers.val x'
      | .error e => r = .Err e ⦄ := by
  unfold Coordinator.show
  step with reply_spec as ⟨a, ha⟩
  step with take_spec W x.view x.sent _ hc.group.row hc.limits hx.view as ⟨r, v1, h1, h2⟩
  rw [deref_val] at ha h2
  dsimp only [live, shows]
  cases e : take c.group.profile (shown x.view) x.sent.val (bytes v.val) with
  | error y =>
    rw [e] at h2
    simp [h2.1, try_err, Take.passed_on, error_bind]
  | ok y =>
    obtain ⟨s, b⟩ := y
    rw [e] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have fit : FitLive c.group.profile c.signers.val { x with view := v1, d := a, common := v } := ⟨hx.of, h1, hv, hx.sums, hx.red⟩
    simp only [try_ok, bind_tc_ok, ok_bind]
    cases b
    · simp only [Bool.false_eq_true, if_false, rule.CLOSE, view.Limits.holds]
      refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
      simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨rfl, rfl, by simp, by rw [ha], fit⟩
    · exact (spec_ok _).2 ⟨rfl, rfl, rfl, by rw [ha], fit⟩

theorem common_spec (W : Words64) (c : Coordinator) (x : coordinator.Live) (answers : Messages) (hc : FitCoordinator c)
    (hx : FitLive c.group.profile c.signers.val x) (hs : x.sent.val ≤ stages c.group.profile)
    (hl : (strings answers.val).map List.length =
      (listed c.signers.val).map (bare c.group.profile (blocks c.group.profile c.signers.val) x.sent.val)) :
    Coordinator.common c x answers ⦃ r => Matches (fun v b => bytes v.val = b ∧ v.val.length ≤ 2 ^ 13) r
      (commonOf c.group.profile c.signers.val (strings answers.val) x.sent.val) ⦄ := by
  have hp := hc.group.row
  have hv : x.view.parts.deref.val.map part = blocks c.group.profile c.signers.val := by rw [deref_val]; exact hx.view.parts
  unfold Coordinator.common commonOf
  step with members_spec as ⟨sg, s1, s2⟩
  have ha : Heard c.signers.val _ sg.deref answers := ⟨by rw [deref_val]; exact s1, by rw [deref_val]; exact s2, hl⟩
  split <;> rename_i z
  · have z : x.sent.val = 0 := by scalar_tac
    rw [z] at ha
    step with tops_spec W c.limits _ _ answers hp hc.limits hv ha as ⟨v, v1, v2⟩
    rw [if_pos z]; exact ⟨v1, v2⟩
  have z : x.sent.val ≠ 0 := by scalar_tac
  rw [if_neg z]
  refine spec_bind (block_spec' hp.cores) fun n hn => ?_
  step with blocks_spec W _ _ answers n _ hp hv ha (fun j => by
    unfold bare stageEnd; rw [if_neg z, if_pos hs]; omega) hn as ⟨r, hr⟩
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, rfl, vl⟩
  · simp [try_err, Take.passed_on, e, orElse, Matches]
  simp only [try_ok, bind_tc_ok, e, Option.bind_some]
  split <;> rename_i y
  · have y : x.sent.val = stages c.group.profile := by scalar_tac
    step with masked_spec W _ _ answers _ hp hv ha (fun j => by
      unfold bare stageEnd; rw [if_neg z, if_pos hs, if_pos y]; omega) as ⟨r, hr⟩
    rw [if_pos y]
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨d, l, rfl, e, dl, rfl⟩
    · simp [try_err, Take.passed_on, e, orElse, Matches]
    simp only [try_ok, bind_tc_ok, e, lift]
    refine spec_bind (putP_spec W v (Array.make 1#usize [d]).to_slice (by omega) (by simp) (by simpa [RedP] using dl)) fun o ho => (spec_ok _).2 ?_
    have ho : bytes o.val = bytes v.val ++ pack 49 [d.val] := by simpa [nats] using ho
    refine ⟨ho, ?_⟩
    rw [← bytes_length, ho]; simp [pack]; omega
  · have y : x.sent.val ≠ stages c.group.profile := fun e => y (by scalar_tac)
    rw [if_neg y]
    exact (spec_ok _).2 ⟨by simp, by omega⟩

/-- add, on answers with the lengths of the step. After a refusal only the attempt's name and step are read. -/
theorem add_live_spec (W : Words64) (c : Coordinator) (x : coordinator.Live) (answers : Messages) (hc : FitCoordinator c)
    (hx : FitLive c.group.profile c.signers.val x) (hs : x.sent.val ≤ stages c.group.profile)
    (hl : (strings answers.val).map List.length = (listed c.signers.val).map (sends c.group.profile c.signers.val x.sent.val)) :
    Coordinator.add c x answers ⦃ r x' => x'.of = x.of ∧ x'.sent = x.sent ∧
      match (live x).add c.group.profile c.signers.val (strings answers.val) with
      | .ok (s, passes) => r = .Ok passes ∧ live x' = s ∧ FitLive c.group.profile c.signers.val x'
      | .error e => r = .Err e ⦄ := by
  have hp := hc.group.row
  have st := hp.stages.1
  rw [show sends c.group.profile c.signers.val x.sent.val = sentBytes _ _ x.sent.val from funext fun j => if_pos (.inr hs)] at hl
  have cnt : answers.val.length = T c.group.profile := by
    simpa [strings, listed_length hc.signers] using congrArg List.length hl
  unfold Coordinator.add
  refine spec_bind (Sealing.open_spec W c.signers x.d x.sent answers hp hc.limits hc.signers cnt fun a ha => ?_) fun opened eo => ?_
  · obtain ⟨j, -, ej⟩ := List.mem_map.1 (hl ▸ List.mem_map_of_mem (f := List.length) (List.mem_map_of_mem (f := fun v : alloc.vec.Vec U8 => bytes v.val) ha))
    rw [sentBytes_eq, bytes_length] at ej
    omega
  rw [add_eq _ _ _ _ eo, show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice _) opened () = ok opened.slice from rfl, bind_tc_ok]
  replace hl := unsealAll_lengths (S := c.signers.val) (d := bytes x.d.val) hl
  rw [← eo] at hl
  clear cnt eo
  generalize ea : opened.slice = answers
  rw [show opened.val = answers.val from congrArg (·.val) ea] at hl ⊢
  have cnt : answers.val.length = T c.group.profile := by
    simpa [strings, listed_length hc.signers] using congrArg List.length hl
  step with common_spec W c x answers hc hx hs hl as ⟨r, hr⟩
  simp only [show (live x).sent = x.sent.val from rfl]
  generalize commonOf .. = o at hr ⊢
  rcases r with v | e <;> rcases o with e' | b <;> simp only [Matches] at hr
  swap
  · simp [try_err, Take.passed_on, error_bind, hr]
  obtain ⟨rfl, vl⟩ := hr
  simp only [try_ok, bind_tc_ok, ok_bind]
  have plain (h : ¬ (x.sent.val = stages c.group.profile ∧ c.group.profile.kind = .First)) := spec_mono (show_spec W c x v hc hx vl) fun _ k => k
  split <;> rename_i y
  swap
  · have n := fun k : x.sent.val = stages c.group.profile ∧ c.group.profile.kind = .First => y (UScalar.eq_of_val_eq k.1)
    rw [if_neg n]; exact plain n
  have y : x.sent.val = stages c.group.profile := congrArg UScalar.val y
  step as ⟨b, hb⟩
  split <;> rename_i k
  swap
  · have n := fun k' : x.sent.val = stages c.group.profile ∧ c.group.profile.kind = .First => k (hb.2 k'.2)
    rw [if_neg n]; exact plain n
  have k := hb.1 k
  have ft := (hp.first k).1
  rw [if_pos ⟨y, k⟩]
  step with members_spec as ⟨sg, s1, s2⟩
  step with tags_spec W _ sg.deref answers _ hp (by rw [deref_val]; exact hx.view.parts)
    ⟨by rw [deref_val]; exact s1, by rw [deref_val]; exact s2, hl⟩ (by omega) (fun j => by
      unfold stageEnd; rw [if_neg (by omega), if_pos hs, if_pos y, if_pos k, cnt, ft]; omega) as ⟨r, hr⟩
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨pr, l, rfl, e, rfl⟩
  · simp [try_err, Take.passed_on, error_bind, e, orElse]
  simp only [try_ok, bind_tc_ok, e, orElse, ok_bind]
  have sz := NunatakCores.Proof.Coord.tagSums_sizes e
  rw [List.length_map, List.length_zip, strings_length, cnt, listed_length hc.signers, min_self] at sz
  exact show_spec W c { x with «private» := pr } v hc ⟨hx.of, hx.view, hx.common, .inr sz, hx.red⟩ vl

/-! ## The signature -/
theorem flat_polys (s : Slice Mldsa.Poly) (h : s.val.length = 5) : core.slice.SliceArray.as_flattened_mut s ⦃ r back =>
    r.val.length = 1280 ∧ ∀ y : Slice U32, y.val.length = 1280 → (back y).val.length = 5 ∧ ∀ l < 1280, wordAt (back y).val l = (y.val[l]!).val ⦄ := by
  have := @usize_big
  have len : (s.val.flatMap (·.val)).length = 1280 := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun a _ => by simp]; simp [h]
  unfold core.slice.SliceArray.as_flattened_mut core.slice.SliceArray.as_flattened
  rw [dif_pos (len.trans_le (by omega)), bind_tc_ok]
  refine (spec_ok _).2 ⟨by simpa using len, fun y hy => ⟨by simp [h], fun l hl => ?_⟩⟩
  have l' : ((y.val.drop (256 * (l / 256))).take 256).length = 256 := by rw [List.length_take, List.length_drop]; omega
  rw [wordAt, getElem!_pos _ (l / 256) (by simp [h]; omega)]
  simp only [Slice.from_val, List.getElem_mapIdx]
  split
  · have : l % 256 < 256 := by omega
    simp [List.getElem!_eq_getElem?_getD, this, Nat.div_add_mod]
  · exact absurd l' ‹_›

/-- The signature that the sum z gives, if Verify accepts it. -/
def signed (g : key.Group) (M : Option (Bytes × Bytes)) (x : Live) (z : List Fq) : Option Bytes :=
  M.bind fun M => (assembleOn ml65 (matrix g) (centre1 x.view.c) (bytes g.pk.val) (x.view.ct.take 48) (byPlace 5 (z[·]!))
    x.view.w1).filter fun sig => verifyMu ml65 real used (bytes g.pk.val) M.2 sig = some true
theorem finish_spec (c : Coordinator) (x : coordinator.Live) (z : Slice U32) (hc : FitCoordinator c)
    (hx : FitLive c.group.profile c.signers.val x) (hz : z.val.length = 1280) (hr : Red z.val) (hk : c.counts.passed.val < 2 ^ 63) :
    Coordinator.finish c x z ⦃ o c' => c' = { c with counts := { c.counts with passed := c'.counts.passed } } ∧
      c'.counts.passed.val = c.counts.passed.val + (if norm (centre (byPlace 5 ((resQ z.val)[·]!))) < 2 ^ 21 then 1 else 0) ∧
      o.map (bytes ·.val) = signed c.group (c.message.map fun m => (bytes m.1.val, bytes m.2.val)) (live x) (resQ z.val) ⦄ := by
  unfold Coordinator.finish
  dsimp only
  generalize Array.repeat 5#usize (Array.repeat 256#usize 0#u32) = A
  obtain ⟨k1, k2, k3⟩ := hc.key
  step as ⟨n, hn⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 n rfl as ⟨sig, hs, ls⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Array.to_slice_mut]
  step with flat_polys A.to_slice (by simp) as ⟨s1, back, l1, hb⟩
  have : s1.length = z.length := by simp [Slice.length, l1, hz]
  step as ⟨s2, e2⟩
  subst e2
  obtain ⟨b1, b2⟩ := hb s2 hz
  generalize hP : A.from_slice (back s2) = P
  have eP : P.val = (back s2).val := by rw [← hP, Array.from_slice_val _ _ (by simpa using b1)]
  have red : Mldsa.AllRed P.val 5 := allUnder_iff.2 ⟨by simp, fun l hl => by
    rw [eP, b2 l hl, getElem!_pos s2.val l (by omega)]; exact hr _ (List.getElem_mem _)⟩
  have ez : Mldsa.vq P.val 5 = byPlace 5 ((resQ s2.val)[·]!) := by
    rw [vq_eq]
    refine byPlace_congr fun l hl => ?_
    rw [eP, b2 l hl, getElem!_pos s2.val l (by omega), getElem!_pos _ l (by simp [resQ]; omega)]; simp [resQ, res]
  step with Mldsa.vector_norm_spec P.to_slice 5#usize (by rw [to_slice_val]; exact red) as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have h2 : i2.val = 2 ^ 21 := by rw [h2]; simp [U32.size, U32.numBits]
  have flag : (UScalar.cast_fromBool .U64 (decide (i1 < i2))).val = if norm (centre (byPlace 5 ((resQ s2.val)[·]!))) < 2 ^ 21 then 1 else 0 := by
    rw [← ez, UScalar.cast_fromBool_val_eq]
    have h1 : i1.val = norm (centre (Mldsa.vq P.val 5)) := by rw [to_slice_val] at h1; exact h1
    by_cases k : i1 < i2
    · rw [decide_eq_true k, if_pos (by rw [← h1, ← h2]; exact k)]; rfl
    · rw [decide_eq_false k, if_neg (by rw [← h1, ← h2]; exact k)]; rfl
  step as ⟨i4, h4⟩
  · rw [flag]; split <;> scalar_tac
  rw [flag] at h4
  have hA := k2 ▸ hc.group.matrix.2
  obtain ⟨group, ⟨set, a, t1, tr⟩, _, _, _, _, _, _, _, _, _, _, _, message, _⟩ := c
  cases k1
  step with Mldsa.assemble_for_spec ⟨.MlDsa65, a, t1, tr⟩ (matrix group) x.view.c x.view.c_tilde.to_slice P.to_slice x.view.w1.to_slice sig.slice
    ⟨k3.1, hA, k3.2.2.1, k3.2.2.2.1, rfl⟩ hx.view.c.1 as ⟨made, s, m1, m2, m3⟩
  simp only [to_slice_val] at m1 m3
  clear hc hx hk k2 flag hb
  dsimp only at k3 h4
  rcases message with _ | ⟨h, mu⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact (spec_ok _).2 ⟨rfl, h4, rfl⟩
  simp only [branch_some, bind_tc_ok]
  split
  · rename_i m
    have e : assembleOn ml65 (matrix group) (centre1 (live x).view.c) (bytes group.pk.val) ((live x).view.ct.take 48)
      (Mldsa.vq P.val 5) (live x).view.w1 = some (bytes s.val) := m3 m
    rw [ez] at e
    step with Mldsa.verify_mu_spec _ mu _ k3 as ⟨b, hb⟩
    have hb : b = true ↔ verifyMu ml65 real used (bytes group.pk.val) (bytes mu.val) (bytes s.val) = some true := by
      rw [deref_val] at hb; exact hb
    split <;> rename_i g <;> refine (spec_ok _).2 ⟨rfl, h4, ?_⟩ <;>
      rw [signed, Option.map_some (a := (h, mu)), Option.bind_some, e, Option.filter_some]
    · rw [if_pos (by simpa using hb.1 g)]; rfl
    · rw [if_neg (by simpa using fun y => g (hb.2 y))]; rfl
  · rename_i m
    have e : assembleOn ml65 (matrix group) (centre1 (live x).view.c) (bytes group.pk.val) ((live x).view.ct.take 48)
        (Mldsa.vq P.val 5) (live x).view.w1 = none := by
      refine Option.not_isSome_iff_eq_none.1 fun y => m (m1.2 ⟨?_, by rw [← hn]; exact ls, red, ?_, y⟩)
      · rw [x.view.c_tilde.property]; show 48 ≤ 64; norm_num
      · rw [x.view.w1.property]; exact le_rfl
    refine (spec_ok _).2 ⟨rfl, h4, ?_⟩
    rw [signed, Option.map_some (a := (h, mu)), Option.bind_some, ← ez, e]; rfl

/-- How round goes on from the result of take, on the board b with no attempt in flight. -/
def Outcome (c : Coordinator) (s : Except Abort Next × Board) (b : Board) (x : coordinator.Live) :
    core.result.Result (Bool × Option (alloc.vec.Vec U8)) Abort → Prop
  | .Ok (_, some sig) => s = (.ok (.signed (bytes sig.val)), { b.close (live x) with message := none, told := [], lastKit := none })
  | .Ok (true, none) => FitLive c.group.profile c.signers.val x ∧ s = Board.goOn c { b with current := some (live x) }
  | .Ok (false, none) => s = (b.close (live x)).goOn c
  | .Err e => s = b.refuse (live x) e

theorem released_length [serac.Ext] {n vw S all z} (h : released n vw S all = some (.ok z)) : z.length = 1280 := by
  unfold released at h
  split at h
  · obtain ⟨y, e, k⟩ := Option.map_eq_some_iff.1 h
    cases k
    have (l : List (Bytes × ℕ)) (g : Bytes × ℕ → ℕ) (k : Bytes × ℕ → Bytes) : ∀ a y, l.foldlM (fun z x => underLock vw (g x) (k x) (-1) z) a = some y →
        y.length = a.length := by
      induction l with
      | nil => intro a y e; cases e; rfl
      | cons x l ih =>
        intro a y e
        obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
        rw [ih u y e2, Release.underLock_length e1]
    simpa using this _ _ _ _ _ e
  · cases h
theorem answered_length {vw reply S kit all z} (h : answered vw reply S kit all = some (.ok z)) : z.length = 1280 := by
  unfold answered at h
  dsimp only at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, _, -, h⟩ := h
    unfold orElse at h
    split at h
    · rename_i e
      cases h
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      simp
    · cases h

/-- From the sum of the responses on. -/
theorem ending_spec (c : Coordinator) (x : coordinator.Live) (r : core.result.Result (alloc.vec.Vec U32) Abort) (y : Except Abort (List Fq))
    (hc : FitCoordinator c) (hx : FitLive c.group.profile c.signers.val x) (hk : c.counts.passed.val < 2 ^ 63)
    (hr : Matches (fun v z => Red v.val ∧ resQ v.val = z) r y) (hy : ∀ z, y = .ok z → z.length = 1280) :
    (do let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => do
          let (o, self1) ← Coordinator.finish c x (alloc.vec.Vec.deref val)
          ok (core.result.Result.Ok (false, o), self1, x)
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × Option (alloc.vec.Vec U8)) (core.convert.FromSame Abort) residual
          ok (r1, c, x)) ⦃ r c' x' => c' = { c with counts := { c.counts with passed := c'.counts.passed } } ∧ x'.sent = x.sent ∧ x'.of = x.of ∧
      Outcome c (match (generalizing := false) y with | .ok z => (board c).finish c (live x) z | .error e => (board c).refuse (live x) e) (board c') x' r ⦄ := by
  rcases r with v | e <;> rcases y with e' | z <;> simp only [Matches] at hr
  · obtain ⟨red, rfl⟩ := hr
    simp only [try_ok, bind_tc_ok]
    step with finish_spec c x v.deref hc hx (by simpa [resQ] using hy _ rfl) (by rwa [deref_val]) hk as ⟨o, d, e1, e2, e3⟩
    rw [deref_val] at e2 e3
    refine ⟨e1, ?_⟩
    have eb : board d = { board c with counts := { (board c).counts with
        passed := (board c).counts.passed + if norm (centre (byPlace 5 ((resQ v.val)[·]!))) < 2 ^ 21 then 1 else 0 } } := by
      rw [e1]; simp [board, counts, e2]
    have fin : (board c).finish c (live x) (resQ v.val) = match signed c.group (c.message.map fun m => (bytes m.1.val, bytes m.2.val)) (live x) (resQ v.val) with
        | some sig => (.ok (.signed sig), { (board d).close (live x) with message := none, told := [], lastKit := none })
        | none => ((board d).close (live x)).goOn c := by rw [eb]; rfl
    rw [fin, ← e3]
    cases o <;> rfl
  · subst hr
    simp only [try_err, Take.passed_on, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩

variable [X : serac.Ext]
/-- The steps after the stages. -/
theorem release_spec (W : Words64) (c : Coordinator) (x : coordinator.Live) (own : Messages) (s) (hc : FitCoordinator c)
    (hx : FitLive c.group.profile c.signers.val x) (hs : stages c.group.profile < x.sent.val) (hk : c.counts.passed.val < 2 ^ 63)
    (hl : (strings own.val).map List.length = (listed c.signers.val).map (sends c.group.profile c.signers.val x.sent.val))
    (ha : Armed c { board c with current := some (live x) }) (h : (board c).release c (live x) (strings own.val) = some s) :
    Coordinator.release c x own ⦃ r c' x' => c' = { c with counts := { c.counts with passed := c'.counts.passed } } ∧ x'.sent = x.sent ∧ x'.of = x.of ∧
      Outcome c s (board c') x' r ⦄ := by
  have hp := hc.group.row
  have st := hp.stages
  have big := @usize_big
  have cnt : own.val.length = T c.group.profile := by simpa [strings, listed_length hc.signers] using congrArg List.length hl
  unfold Coordinator.release
  unfold Board.release at h
  dsimp only at h
  step with kindEq_spec as ⟨b, hb⟩
  split <;> rename_i k
  · have k := hb.1 k
    rw [if_pos (.inl k), if_pos k] at h
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
    refine spec_bind (unlocks_holds W c.limits _ x.d c.signers own y hp hc.limits hc.signers cnt (fun m hm => ?_) e) fun r hr => ?_
    · have : (bytes m.val).length ∈ (strings own.val).map List.length := List.mem_map_of_mem (List.mem_map_of_mem hm)
      obtain ⟨j, -, ej⟩ := List.mem_map.1 (hl ▸ this)
      rw [sends, if_pos (.inl k), sentBytes, if_neg (c := x.sent.val = 0) (by omega), if_neg (c := x.sent.val ≤ _) (by omega), bytes_length] at ej
      omega
    · exact ending_spec c x r y hc hx hk hr fun z ez => released_length (ez ▸ e)
  have k2 : c.group.profile.kind ≠ .Second := mt hb.2 k
  have k1 : c.group.profile.kind = .First := (kind_cases _).resolve_right k2
  obtain ⟨a1, a2⟩ := ha k1 (live x) rfl hs
  have kit : Sized x.kit (1 + T c.group.profile, 63 + T c.group.profile) :=
    ⟨by simpa [live, both, elsSix] using a1.1, by simpa [live, both, elsK] using a1.2, hx.red.1⟩
  step as ⟨i, hi⟩
  split <;> rename_i g
  · have g : stages c.group.profile + 1 < x.sent.val := by scalar_tac
    rw [if_pos (.inr g), if_neg k2] at h
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
    refine spec_bind ((opens_holds W _ x.kit own kit).2 c.limits x.d x.common.deref c.signers y hc.signers.1 cnt (by rw [deref_val]; exact e))
      fun r hr => ending_spec c x r y hc hx hk hr fun z ez => answered_length (ez ▸ e)
  have g : x.sent.val = stages c.group.profile + 1 := by
    have : x.sent.val ≤ i.val := by scalar_tac
    simp only [stages] at *; omega
  rw [if_neg (by rintro (u | u); exact k2 u; simp only [live] at u; omega)] at h
  cases h
  obtain ⟨a2, a3⟩ := a2 g
  step as ⟨o, o1, o2⟩
  rw [deref_val] at o1 o2
  rw [show lastOf (·.id = (live x).pool) (board c).pools = o.map (·.val) from o1.symm]
  rcases o with _ | i
  · exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
  have li := o2 i rfl
  refine spec_bind ((statistics_holds W c.limits _ hp hc.limits).1 x.view.c hx.view.c.1 hx.view.c.2.1) fun t ht => ?_
  step as ⟨κ, eκ⟩
  have mem : κ ∈ c.pools.val := eκ ▸ List.getElem_mem _
  have a3 := a3 (stock κ) (List.mem_map_of_mem mem)
  have at' : (some i.val).bind ((board c).pools[·]?) = some (stock κ) := by simp [board, li, eκ]
  refine spec_bind ((opens_holds W _ x.kit own kit).1 t _ _ x.view.d κ.sums x.nonce ht hx.view.d
    ⟨by simpa [stock, both, elsSix] using a3.1, by simpa [stock, both, elsK] using a3.2, (hc.pools κ mem).1⟩
    ⟨by simpa [live, both, elsSix] using a2.1, by simpa [live, both, elsK] using a2.2, hx.red.2⟩) fun r hr => ?_
  simp only [Option.map_some, at']
  change Matches _ r (orElse _ (openReply _ (chal (live x).view.c) (live x).view.d (stock κ).sums (live x).kit (live x).nonce _)) at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [try_err, Take.passed_on, bind_tc_ok, e]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
  simp only [try_ok, bind_tc_ok, e]
  refine (spec_ok _).2 ⟨rfl, rfl, rfl, ⟨hx.of, hx.view, ?_, hx.sums, hx.red⟩, by rw [← show bytes v.val = l from hv]; rfl⟩
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨all, -, rfl⟩ := Option.map_eq_some_iff.1 ey
  have (l : List Both) : ∀ a : Both, (l.foldl Both.add a).p.length ≤ a.p.length ∧ (l.foldl Both.add a).k.length ≤ a.k.length := by
    induction l with
    | nil => exact fun _ => ⟨le_rfl, le_rfl⟩
    | cons u l ih => exact fun a => ⟨(ih _).1.trans (by simp [Both.add]), (ih _).2.trans (by simp [Both.add])⟩
  generalize weigh .. = w at hv
  obtain ⟨p1, p2⟩ := this all ⟨[w.1], [w.2]⟩
  show v.val.length ≤ _
  rw [← bytes_length, show bytes v.val = _ from hv, Both.write, List.length_append, sixesBytes_length, List.length_flatMap,
    List.map_congr_left (g := fun _ => 32) fun a _ => Release.kBytes_length a]
  simp only [List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul] at p1 p2 ⊢
  omega

end Refine.Serac.Proof.Coord
