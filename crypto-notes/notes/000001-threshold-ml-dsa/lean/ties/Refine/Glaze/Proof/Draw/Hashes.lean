import Refine.Glaze.Proof.Draw.Stream
import Refine.Glaze.Proof.Reader
/-! # The digests of the session -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

private theorem le_succ_mod (n k : ℕ) : le n (k % 256 ^ n) = le n k := by
  induction n generalizing k with
  | zero => simp [le]
  | succ n ih =>
    rw [le_succ, le_succ, pow_succ', Nat.mod_mul_right_div_self, ih]
    congr 1
    exact Fin.ext (Nat.mod_mul_right_mod _ _ _)
/-- A number as two bytes, and as eight. -/
theorem two_bytes (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = two x.val := by
  rw [u16_to_le, UScalar.cast_val_eq, two, ← le_succ_mod 2 x.val]; rfl
theorem eight_bytes (x : Usize) : bytes (core.num.U64.to_le_bytes (UScalar.cast .U64 x)).val = eight x.val := by
  rw [u64_to_le, usize_cast_u64, eight]

@[step] theorem pad_commit_spec (pool) (party block : Usize) (seed) : session.pad_commit pool party block seed ⦃ r =>
    bytes r.val = padCommit cshake (bytes pool.val) party.val block.val (bytes seed.val) ⦄ := by
  unfold session.pad_commit
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec (named _ (by simp)) _ (by simp)) fun r hr => ?_
  simpa [parts, two_bytes, padCommit] using hr
@[step] theorem group_digest_spec (g : session.Group) (h : g.public.pk.length < 2 ^ 30) :
    session.group_digest g ⦃ r => bytes r.val = digest cshake "glaze/pool-group" [(setting g).pk] ⦄ := by
  unfold session.group_digest session.key_name
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, setting] using hr
private theorem ofFn_get {α : Type} [Inhabited α] (n : ℕ) (l : List α) (h : l.length = n) :
    List.ofFn (fun j : Fin n => l[j.val]!) = l := by
  subst h
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp
private theorem putF3_three (a : Std.Array Fp 3#usize) : putF3 (threeOf a) = putF (a.val.map fp) := by
  rw [putF3, threeOf, three, LinearEquiv.apply_symm_apply, ofFn_get 3 _ (by simp)]
@[step] theorem check_commit_spec (hw : Words64) (pool) (party : Usize) (share salt) (h : Canons share.val) :
    session.check_commit pool party share salt ⦃ r =>
      bytes r.val = checkCommit cshake (bytes pool.val) party.val (threeOf share) (bytes salt.val) ⦄ := by
  unfold session.check_commit
  have e : session.FP_BYTES.val = 6 := by simp [session.FP_BYTES]
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step with put_fps_spec hw (alloc.vec.Vec.with_capacity U8 i) share.to_slice (by simpa using h) (by simp) as ⟨b, hb⟩
  have hl : b.val.length = 18 := by
    have := congrArg List.length hb
    simpa [text, putF_length] using this
  refine spec_mono (digest_spec (named _ (by simp)) _ (by simp [hl])) fun r hr => ?_
  simp only [text, with_capacity_val, bytes_nil, List.nil_append, to_slice_val] at hb
  simpa [parts, two_bytes, checkCommit, putF3_three, hb] using hr
@[step] theorem mu_spec (p : fips.Public) (M : Slice U8) :
    fips.mu p M ⦃ r => bytes r.val = read (Fips204.real.H (bytes p.tr.val ++ [0, 0] ++ bytes M.val)) 0 64 ⦄ := by
  unfold fips.mu
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx⟩
  step with Mldsa.with_spec x _ hx as ⟨x1, h1⟩
  step with Mldsa.with_spec x1 _ h1 as ⟨x2, h2⟩
  step with Mldsa.with_spec x2 _ h2 as ⟨x3, h3⟩
  refine spec_mono (Mldsa.digest64_spec x3 h3) fun r hr => ?_
  have e : bytes (Array.repeat 2#usize 0#u8).val = [0, 0] := by simp [bytes]; rfl
  rw [hr, Mldsa.shake256_eq, to_slice_val, to_slice_val, e, List.nil_append]

private theorem content_set {x l ps} (h : Fed x l ps) (set : Slice Usize) :
    session.content_of_loop0 ⟨set, 0⟩ x ⦃ y => Fed y l (ps ++ (nats set.val).map two) ⦄ := by
  unfold session.content_of_loop0
  refine yields_loop _ set.val (fun pre y => Fed y l (ps ++ (nats pre).map two)) _ ?_ ?_ (yields_slice_zero set) [] x rfl
    (by simpa [nats] using h)
  · intro s s' y e hy
    simpa [session.content_of_loop0.body, e] using hy
  · intro pre a rest s s' y _ e hy
    simp only [session.content_of_loop0.body, e, lift, bind_tc_ok]
    step with fed_array hy as ⟨z, hz⟩
    exact .inl ⟨z, rfl, by simpa [nats, two_bytes] using hz⟩
private theorem content_cms {x l ps} (h : Fed x l ps) (cms : Slice (Std.Array U8 64#usize)) :
    session.content_of_loop1 ⟨cms, 0⟩ x ⦃ y => Fed y l (ps ++ strs cms.val) ⦄ := by
  unfold session.content_of_loop1
  refine yields_loop _ cms.val (fun pre y => Fed y l (ps ++ strs pre)) _ ?_ ?_ (yields_slice_zero cms) [] x rfl
    (by simpa [strs] using h)
  · intro s s' y e hy
    simpa [session.content_of_loop1.body, e] using hy
  · intro pre a rest s s' y _ e hy
    simp only [session.content_of_loop1.body, e, lift, bind_tc_ok]
    step with fed_array hy as ⟨z, hz⟩
    exact .inl ⟨z, rfl, by simpa [strs] using hz⟩
@[step] theorem content_of_spec (pool toss) (block : Usize) (set : Slice Usize) (mu) (cms : Slice (Std.Array U8 64#usize))
    (sums : Slice U8) (h : sums.length < 2 ^ 61) : session.content_of pool toss block set mu cms sums ⦃ r => bytes r.val =
      digest cshake "glaze/content" ([bytes pool.val, bytes toss.val, two block.val] ++ (nats set.val).map two ++ [bytes mu.val] ++
        strs cms.val ++ [bytes sums.val]) ⦄ := by
  unfold session.content_of
  simp only [lift, bind_tc_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  refine spec_bind (fed_labelled "glaze/content" _ (by rw [to_slice_val]; decide) (by decide) (by decide)) fun x h0 => ?_
  step with fed_array h0 as ⟨x1, h1⟩
  step with fed_array h1 as ⟨x2, h2⟩
  step with fed_array h2 as ⟨x3, h3⟩
  step with content_set h3 set as ⟨x4, h4⟩
  step with fed_array h4 as ⟨x5, h5⟩
  step with content_cms h5 cms as ⟨x6, h6⟩
  step with fed_string h6 sums h as ⟨x7, h7⟩
  refine spec_mono (fed_digest h7) fun r hr => ?_
  simpa [two_bytes] using hr

theorem strs_index {N : Usize} (l : List (Std.Array U8 N)) (i : ℕ) (h : i < l.length) : (strs l)[i]! = bytes l[i].val := by
  rw [getElem!_pos _ _ (by simpa [strs] using h)]; simp [strs]
private theorem nats_index {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [nats]
@[step] theorem toss_seed_spec (p : session.Pool) (g : session.Group) (x : Slice Seed) (h1 : p.roots.length = p.set.length)
    (h2 : p.toss_commits.length = p.set.length) (h3 : x.length = p.set.length) : session.Pool.toss_seed p g x ⦃ r =>
      let P := poolOf p
      bytes r.val = digest cshake "glaze/toss" ((setting g).tr :: (setting g).tag.toList ++ [P.id] ++ (List.range P.set.length).flatMap fun i =>
        [two P.set[i]!, P.roots[i]!, P.tossCommits[i]!, (strs x.val)[i]!]) ⦄ := by
  unfold session.Pool.toss_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (fed_labelled "glaze/toss" _ (by rw [to_slice_val]; decide) (by decide) (by decide)) fun y g0 => ?_
  step with fed_array g0 as ⟨y0, g0'⟩
  refine spec_bind (Pₘ := fun z => Fed z "glaze/toss" ((setting g).tr :: (setting g).tag.toList)) ?_ fun y1 g1 => ?_
  · simp only [setting]
    cases g.«name» with
    | none => simpa using g0'
    | some n => exact spec_mono (fed_string g0' n.to_slice (by simp)) fun z hz => by simpa using hz
  generalize (setting g).tr :: (setting g).tag.toList = pre at g1 ⊢
  step with fed_array g1 as ⟨y2, g2⟩
  refine spec_bind (Pₘ := fun z => Fed z "glaze/toss" (pre ++ [bytes p.id.val] ++ (List.range p.set.val.length).flatMap fun i =>
    [two (nats p.set.val)[i]!, (strs p.roots.val)[i]!, (strs p.toss_commits.val)[i]!, (strs x.val)[i]!])) ?_ ?_
  · unfold session.Pool.toss_seed_loop
    refine index_loop _ (fun k z => Fed z "glaze/toss" (pre ++ [bytes p.id.val] ++ (List.range k).flatMap fun i =>
      [two (nats p.set.val)[i]!, (strs p.roots.val)[i]!, (strs p.toss_commits.val)[i]!, (strs x.val)[i]!])) _ _ _ _ (by simp)
      (by simpa using g2) ?_ ?_
    · intro i it it' z hi e hz
      have hi : i.val < p.set.val.length := by simpa using hi
      simp only [session.Pool.toss_seed_loop.body, e, lift, bind_tc_ok]
      step as ⟨a, ha⟩
      step with fed_array hz as ⟨z1, k1⟩
      step as ⟨b, hb⟩
      step with fed_array k1 as ⟨z2, k2⟩
      step as ⟨c, hc⟩
      step with fed_array k2 as ⟨z3, k3⟩
      step as ⟨d, hd⟩
      step with fed_array k3 as ⟨z4, k4⟩
      refine ⟨z4, rfl, ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, nats_index _ _ hi, strs_index _ _ (by scalar_tac),
        strs_index _ _ (by scalar_tac), strs_index _ _ (by scalar_tac), ← ha, ← hb, ← hc, ← hd]
      simpa [two_bytes] using k4
    · intro it it' z e hz
      simpa [session.Pool.toss_seed_loop.body, e] using hz
  · intro z hz
    refine spec_mono (fed_digest hz) fun r hr => ?_
    simpa [poolOf] using hr
@[step] theorem head_of_spec (O : Outside) (hH : O.H = cshake) (g : session.Group) (content) (pick : steer.Pick) :
    session.head_of g content pick ⦃ r => bytes r.val = Pool.head O (setting g) (bytes content.val) (pickOf pick) ⦄ := by
  unfold session.head_of Pool.head
  simp only [setting, hH]
  cases g.«name» with
  | none => simp
  | some n =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, lift, bind_tc_ok, Option.map_some,
      reduceCtorEq]
    have : ∃ s p, params.Format.set g.row.format = ok s ∧ mldsa.params.Set.params s = ok p ∧
        p.hash.val = (par (setOf g.row.format)).lambda / 4 ∧ p.hash.val ≤ 64 := by
      cases g.row.format <;> exact ⟨_, _, rfl, rfl, rfl, by decide⟩
    obtain ⟨s, p, e1, e2, e3, e4⟩ := this
    simp only [e1, e2, bind_tc_ok]
    step as ⟨t, et⟩
    refine spec_mono (digest_spec (named _ (by simp)) _ (by clear et; simp; scalar_tac)) fun r hr => ?_
    simpa [parts, pickOf, et, ← e3, bytes, List.map_take] using hr
@[step] theorem check_seed_spec (p : session.Pool) (toss) (x : Slice Seed) (h2 : p.check_commits.length = p.set.length)
    (h3 : x.length = p.set.length) : session.Pool.check_seed p toss x ⦃ r =>
      let P := poolOf p
      bytes r.val = digest cshake "glaze/check" ([P.id, bytes toss.val] ++ (List.range P.set.length).flatMap fun i =>
        [two P.set[i]!, P.checkCommits[i]!, (strs x.val)[i]!]) ⦄ := by
  unfold session.Pool.check_seed
  simp only [lift, bind_tc_ok]
  refine spec_bind (fed_labelled "glaze/check" _ (by rw [to_slice_val]; decide) (by decide) (by decide)) fun y g0 => ?_
  step with fed_array g0 as ⟨y1, g1⟩
  step with fed_array g1 as ⟨y2, g2⟩
  refine spec_bind (Pₘ := fun z => Fed z "glaze/check" ([bytes p.id.val, bytes toss.val] ++ (List.range p.set.val.length).flatMap fun i =>
    [two (nats p.set.val)[i]!, (strs p.check_commits.val)[i]!, (strs x.val)[i]!])) ?_ ?_
  · unfold session.Pool.check_seed_loop
    refine index_loop _ (fun k z => Fed z "glaze/check" ([bytes p.id.val, bytes toss.val] ++ (List.range k).flatMap fun i =>
      [two (nats p.set.val)[i]!, (strs p.check_commits.val)[i]!, (strs x.val)[i]!])) _ _ _ _ (by simp)
      (by simpa using g2) ?_ ?_
    · intro i it it' z hi e hz
      have hi : i.val < p.set.val.length := by simpa using hi
      simp only [session.Pool.check_seed_loop.body, e, lift, bind_tc_ok]
      step as ⟨a, ha⟩
      step with fed_array hz as ⟨z1, k1⟩
      step as ⟨b, hb⟩
      step with fed_array k1 as ⟨z2, k2⟩
      step as ⟨d, hd⟩
      step with fed_array k2 as ⟨z4, k4⟩
      refine ⟨z4, rfl, ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, nats_index _ _ hi, strs_index _ _ (by scalar_tac),
        strs_index _ _ (by scalar_tac), ← ha, ← hb, ← hd]
      simpa [two_bytes] using k4
    · intro it it' z e hz
      simpa [session.Pool.check_seed_loop.body, e] using hz
  · intro z hz
    refine spec_mono (fed_digest hz) fun r hr => ?_
    simpa [poolOf] using hr

private theorem le_take (n m k : ℕ) (h : m ≤ n) : (le n k).take m = le m k := by
  simp [le, ← List.map_take, List.take_range, Nat.min_eq_left h]
private theorem putF_append (a b : List F) : putF (a ++ b) = putF a ++ putF b := by simp [putF]
private theorem view_row (hw : Words64) (l : Slice Fp) (b : Vec U8) (hl : Canons l.val) (l4 : l.val.length = 4) (hb : b.val.length < 2 ^ 60) :
    link.view_loop0_loop0 ⟨l, 0⟩ b ⦃ v => text v = text b ++ putF (l.val.map fp) ⦄ := by
  unfold link.view_loop0_loop0
  have hm := hw.max
  refine yields_loop _ l.val (fun pre v => text v = text b ++ putF (pre.map fp)) _ ?_ ?_
    (yields_slice_zero l) [] b rfl (by simp [putF])
  · intro s s' y e hy
    simpa [link.view_loop0_loop0.body, e] using hy
  · intro pre a rest s s' y hp e hy
    have h4 : pre.length < 4 := by have := congrArg List.length hp; simp at this; omega
    have hy' : y.val.length = b.val.length + 6 * pre.length := by
      have := congrArg List.length hy
      simpa [text, putF_length] using this
    simp only [link.view_loop0_loop0.body, e, lift, bind_tc_ok]
    step with to_u64_spec a (hl a (by simp [hp])) as ⟨i, hi⟩
    step as ⟨s6, hs6⟩
    step as ⟨z, hz⟩
    refine .inl ⟨z, rfl, ?_⟩
    have : bytes s6.val = le 6 (fp a).val := by
      rw [hs6, ← hi, ← le_take 8 6 _ (by omega), ← u64_to_le, ← bytes_take]; simp [List.slice]
    simp only [text] at hy ⊢
    rw [hz, bytes_append, hy, this, List.map_append, putF_append]
    simp [putF]
private theorem ofFn_four (a : Std.Array Fp 4#usize) : List.ofFn (fourOf a) = a.val.map fp := by
  exact ofFn_get 4 _ (by simp)
@[step] theorem view_spec (hw : Words64) (toss check) (links : Slice (Std.Array Fp 4#usize)) (h : Rows links.val)
    (hl : links.length < 2 ^ 40) : link.view toss check links ⦃ r => bytes r.val =
      digest cshake "glaze/check-view" [bytes toss.val, bytes check.val, putFours (links.val.map fourOf)] ⦄ := by
  unfold link.view
  have hm := hw.max
  simp only [lift, bind_tc_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  refine spec_bind (fed_labelled "glaze/check-view" _ (by rw [to_slice_val]; decide) (by decide) (by decide)) fun y g0 => ?_
  step with fed_array g0 as ⟨y1, g1⟩
  step with fed_array g1 as ⟨y2, g2⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (Pₘ := fun v => text v = putFours (links.val.map fourOf) ∧ v.val.length = 24 * links.val.length) ?_ ?_
  · unfold link.view_loop0
    refine yields_loop _ links.val (fun pre v => text v = putFours (pre.map fourOf) ∧ v.val.length = 24 * pre.length) _ ?_ ?_
      (yields_slice_zero links) [] _ rfl (by simp [putFours, text])
    · intro s s' y e hy
      simpa [link.view_loop0.body, e] using hy
    · intro pre a rest s s' y hp e ⟨hy, hy'⟩
      have h4 : pre.length < links.val.length := by simp [hp]
      simp only [link.view_loop0.body, e, bind_tc_ok, SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
      refine spec_bind (view_row hw _ y (by simpa using h a (by simp [hp])) (by simp) (by scalar_tac)) fun z hz => ?_
      rw [Slice.from_val] at hz
      rw [spec_ok]
      refine .inl ⟨z, rfl, by
        rw [hz, hy, ← ofFn_four]
        simp only [putFours, List.map_append, List.map_singleton, List.flatMap_append, List.flatMap_singleton], ?_⟩
      have := congrArg List.length hz
      simp [text, putF_length] at this
      simp; omega
  · rintro v ⟨hv, hv'⟩
    step with fed_string g2 (alloc.vec.Vec.deref v) (by simp; scalar_tac) as ⟨y3, g3⟩
    refine spec_mono (fed_digest g3) fun r hr => ?_
    rw [hr, ← hv]; simp [text]

end Refine.Glaze
