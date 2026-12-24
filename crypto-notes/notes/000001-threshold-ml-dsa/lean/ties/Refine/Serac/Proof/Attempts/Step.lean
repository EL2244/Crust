import Refine.Serac.Proof.Attempts.Joined
import Refine.Serac.Proof.Attempts.Digits
/-! # A step of a batch of attempts -/
noncomputable section
namespace Refine.Serac.Proof.Step
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.NunatakCores (Cores block chain lines runs pairs placesIn groupsIn inSlot size keeps deg lists slotF place byPlace)
open Refine.NunatakCores.Proof hiding bind_ok
open Refine.NunatakCores.Prep (Mat times plus minus scaled asQ sixteenth toSlot fromSlot placed weighed lineSums HoldsQ HoldsN HoldPlanes chunk
  rankOf polysAt At Left BitOf nats_get red_get map_res_get mulA)
open nunatak_cores.layout (Origin Fresh Slot)
open Turn Attempts
open Refine.SeedEngine.Batch.Proof (round_spec)
open Refine.NunatakCores.Prep (placed_map)
variable {r r' : run.Run} {sh : key.Share} {y y' : State}

theorem mild_joined (sh L y) : Mild (joined sh L y) := (mild_newBlocks _ _ _).then fun _ => Mild.then (by
  split
  · exact mild_pure _
  · exact Reads.mild (reads_terms _ _ _ _) fun _ => (mild_hand _ _ _ _).then fun _ => mild_pure _) fun _ => (mild_tagged _ _ _ _ _).then fun _ => mild_pure _
theorem placed_red {o n} {new t : List U32} (h1 : Red new) (h2 : Red t) : Red (placed o n new t) := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  simp only [placed, List.getElem_mapIdx]
  split
  · exact red_get h1 _
  · exact h2 _ (List.getElem_mem _)
/-- The tags on residues, if there are any. -/
theorem tags_spec (W : Words64) (b : attempts.Batch) {u} (hs : FitShare sh) (P : Prepares sh b y)
    (h : Attempts.tagged b.layout .F (y.count sh.group.profile) (·.residues.1) (fun v => dataF ((List.range (y.count sh.group.profile)).map fun k =>
      dot (elsF (chunk sh.tags.1.val 256 v)) ((List.range 256).map (slotF (polysAt 5 [] 0) ((polysAt 6 y.core k).map Fips204.ntt))))) b.run = some (.ok u, r')) :
    (do
      let e ← alloc.vec.Vec.is_empty Global b.layout.tags
      if e then ok b else attempts.Batch.tag_residues b sh) ⦃ b' => b'.run = r' ∧ b'.layout = b.layout ∧ Prepares sh b' y ⦄ := by
  step as ⟨e, he⟩
  split
  · have : b.layout.tags.val = [] := by simp_all
    rw [Attempts.tagged, this] at h
    cases pure_some h
    exact (spec_ok _).2 ⟨rfl, rfl, P⟩
  · refine spec_mono (tag_residues_spec W b hs P.layout.1 (by simp_all) (Att.Shaped.count hs.group.row P.layout.1).2.2.1 P.core.1 P.core.2 h) ?_
    rintro _ rfl
    exact ⟨rfl, rfl, P.layout, P.core, P.bits, P.noise⟩
theorem joined_spec (W : Words64) (b : attempts.Batch) (hs : FitShare sh) (P : Prepares sh b y) (h : joined sh b.layout y b.run = some (.ok y', r')) :
    attempts.Batch.joined b sh ⦃ b' => b'.run = r' ∧ b'.layout = b.layout ∧ Prepares sh b' y' ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have hp := hs.group.row
  have hL := P.layout.1
  obtain ⟨-, -, c3, c4, -⟩ := Att.Shaped.count hp hL
  have sm := Att.Shaped.short hp hL
  have := Att.counts_add y.carried
  have bl := hp.cores.block_eq
  obtain ⟨core, r1, h1, h⟩ := bind_value h
  obtain ⟨new, r1', h0, h1⟩ := bind_value h1
  cases pure_some h1
  obtain ⟨y1, r2, h2, h⟩ := bind_value h
  obtain ⟨_, r3, h3, h⟩ := bind_value h
  cases pure_some h
  have lb : y.carried.length * block sh.group.profile.cores = y.count sh.group.profile * 1536 := by
    rw [State.count, ← bl.1, ← Nat.mul_assoc, ← c4]
  unfold attempts.Batch.joined
  refine spec_bind (block_spec' hp.cores) fun i hi => ?_
  have en := hL.order.2.1
  have : b.layout.new.val * i.val ≤ 384 * 1536 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, e1⟩
  step as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (slots_loop W b ⟨v⟩ hp P (by rw [hv, e1, en, hi]) h0) ?_
  rintro ⟨a, v1, sums⟩ ⟨rfl, s1, s2, s3⟩
  refine spec_bind (block_spec' hp.cores) fun i2 hi2 => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut,
    bind_tc_ok, unc]
  refine spec_bind (place_blocks W hp hL i2 sums.val.deref _ hi2 (by rw [hi2, lb, ← P.core.2]; exact P.core.1.length)
    (by rw [deref_val, s1.length, s2, hi2])) fun s es => ?_
  rw [deref_val, hi2] at es
  have hc : HoldsQ s.val (placed (origins y.carried) (block sh.group.profile.cores) new y.core) :=
    ⟨es ▸ placed_red s1.1 P.core.1.1, by rw [es, placed_map res rfl, s1.2]; exact congrArg _ P.core.1.2⟩
  have lc : (placed (origins y.carried) (block sh.group.profile.cores) new y.core).length = y.count sh.group.profile * 1536 := by
    rw [← P.core.2]; simp [placed]
  have lz : (y.bits.map (·.map fun _ => ([] : List K))).map List.length = b.layout.slots.val.map fun x => (lists x.carried.val)[1]!.length := by
    rw [← P.bits.2]; simp [Function.comp_def]
  have rk := P.layout.2
  cases er : b.rank with
  | none =>
    rw [er] at rk
    rw [← rk] at h2
    cases pure_some h2
    simp only [bind_tc_ok, unc]
    exact tags_spec W ⟨_, b.layout, none, _, v1, b.y, b.low⟩ hs ⟨⟨hL, rk⟩, ⟨hc, lc⟩, ⟨s3, lz⟩, P.noise⟩ h3
  | some j =>
    rw [er] at rk
    rw [← rk] at h2
    obtain ⟨t, ht, h2⟩ := (reads_terms _ _ _ _).bind h2
    obtain ⟨_, r4, h4, h2⟩ := bind_value h2
    cases pure_some h2
    simp only [bind_assoc]
    generalize placed (origins y.carried) _ new y.core = core at hc lc ht h3
    refine spec_bind (terms_spec W (y := ⟨y.carried, core, y.bits.map (·.map fun _ => []), y.y, y.low⟩) ⟨_, b.layout, some j, _, v1, b.y, b.low⟩ j hs hL c3 c4 hc lc P.noise.1 P.noise.2 ht) ?_
    rintro ⟨out, b1⟩ ⟨o1, o2, o3⟩
    dsimp only at o1 o2 o3
    rw [o2]
    simp only [unc, hand_residues_eq h4 out o1.length o1.1 o1.2, bind_tc_ok]
    exact tags_spec W ⟨_, b.layout, some j, _, v1, b.y, b1.low⟩ hs ⟨⟨hL, rk⟩, ⟨hc, lc⟩, ⟨s3, lz⟩, P.noise.1, by rw [o3]; exact ⟨by simp [Red], rfl⟩⟩ h3

theorem Prepares.on {b : attempts.Batch} (P : Prepares sh b y) (r : run.Run) : Prepares sh { b with run := r } y := ⟨P.layout, P.core, P.bits, P.noise⟩
theorem work_spec (W : Words64) (b : attempts.Batch) {z} (hs : FitShare sh) (P : Prepares sh b y) (h : work sh b.layout y b.run = some z) :
    attempts.Batch.work b sh ⦃ a b' => match z.1 with
      | .ok y' => a = .Ok () ∧ b'.run = z.2 ∧ b'.layout = b.layout ∧ Prepares sh b' y'
      | .error e => a = .Err e ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have hp := hs.group.row
  obtain ⟨⟨hr, hx⟩, h⟩ := need_bind (plan_bind (done_bind h))
  have m1 : Mild (if b.run.done.val = 0 then joined sh b.layout y else pure y) := .ite (mild_joined _ _ _) (mild_pure _)
  obtain ⟨y1, r1, h1, h⟩ := m1.calm.bind h
  have p1 := m1.plan h1
  unfold attempts.Batch.work
  simp only [run.Run.impl.done, run.Run.impl.plan, bind_tc_ok]
  refine spec_bind (Pₘ := fun b' : attempts.Batch => b'.run = r1 ∧ b'.layout = b.layout ∧ Prepares sh b' y1) ?_ ?_
  · split <;> rename_i t
    · rw [if_pos (by scalar_tac)] at h1; exact joined_spec W b hs P h1
    · rw [if_neg (by scalar_tac)] at h1; cases pure_some h1; exact (spec_ok _).2 ⟨rfl, rfl, P⟩
  rintro b1 ⟨rfl, l1, P1⟩
  rw [← l1, ← p1] at hx h
  simp only [unc]
  refine spec_bind (round_spec _ _ (hx _ (by simp))) fun i ei => ?_
  have split2 : ∃ r2, (if b.run.done.val = i.val then digits sh b1.layout y1 else pure ()) b1.run = some (.ok (), r2) ∧ r2.plan = b1.run.plan ∧
      (if b1.layout.tags.val ≠ [] ∧ b.run.done.val + 1 = (Batch.step b1.run.plan b1.layout.tags.val[0]!.bits.1.val).round.val then
        (do settle; bitTags sh b1.layout y1; pure y1) else pure y1) r2 = some z := by
    rw [ei]
    dsimp only at h
    by_cases t : b.run.done.val = (Batch.step b1.run.plan b1.layout.difference.1.val).round.val <;> [rw [if_pos t] at h; rw [if_neg t] at h]
    · obtain ⟨_, r2, h2, h⟩ := (mild_digits _ _ _).calm.bind h
      exact ⟨r2, by rw [if_pos t]; exact h2, (mild_digits _ _ _).plan h2, h⟩
    · exact ⟨_, by rw [if_neg t]; rfl, rfl, h⟩
  obtain ⟨r2, h2, p2, h⟩ := split2
  refine spec_bind (Pₘ := fun x : attempts.Batch × key.Share => x = ({ b1 with run := r2 }, sh)) ?_ ?_
  · split <;> rename_i t
    · rw [if_pos (by scalar_tac)] at h2
      refine spec_bind (rounded_spec W b1 hp P1.layout.1 (Att.Shaped.count hp P1.layout.1).2.2.1 h2) fun b2 e => (spec_ok _).2 (by rw [e])
    · rw [if_neg (by scalar_tac)] at h2; cases pure_some h2; exact (spec_ok _).2 rfl
  rintro _ rfl
  simp only [unc]
  have P2 := Prepares.on P1 r2
  step as ⟨e, he⟩
  split
  · rw [if_neg (by simp_all)] at h
    cases pure_some h
    exact (spec_ok _).2 ⟨rfl, rfl, l1, P2⟩
  have ne : b1.layout.tags.val ≠ [] := by simp_all
  have : 0 < b1.layout.tags.val.length := List.length_pos_iff.2 ne
  step as ⟨i1, e1⟩
  step as ⟨t, et⟩
  rw [getElem!_pos b1.layout.tags.val 0 this, ← et] at h
  refine spec_bind (round_spec _ _ (p2 ▸ hx _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (et ▸ List.getElem_mem _))))) fun i2 e2 => ?_
  rw [p2] at e2
  split <;> rename_i c
  swap
  · rw [if_neg fun u => c (by rw [e2]; scalar_tac)] at h
    cases pure_some h
    exact (spec_ok _).2 ⟨rfl, rfl, l1, P2⟩
  rw [if_pos ⟨ne, by rw [← e2, ← e1, c]⟩] at h
  rcases bind_some h with ⟨err, r3, h3, rfl⟩ | ⟨_, r3, h3, h⟩
  · rw [settle_eq h3]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  · have m : Mild (bitTags sh b1.layout y1) := Reads.mild (Reads.mapM fun w _ => (reads_point w).then (reads_planes _)) fun _ =>
      Reads.mild (reads_need _) fun _ => mild_tagged _ _ _ _ _
    obtain ⟨_, r4, h4, h⟩ := m.calm.bind h
    cases pure_some h
    rw [settle_eq h3]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, unc]
    refine spec_bind (tag_bits_spec W { b1 with run := r3 } hs P1.layout.1 ne h4) ?_
    rintro _ rfl
    exact (spec_ok _).2 ⟨rfl, rfl, l1, Prepares.on P1 r4⟩

end Refine.Serac.Proof.Step
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical Attempts
open Refine.NunatakCores.Proof (bind_ok)

theorem attempts_step [X : serac.Ext] (W : Words64) {sh : key.Share} {b : attempts.Batch} {y : State} (reply : Slice U8) (hs : FitShare sh)
    (P : Prepares sh b y) (k a) (h : Attempts.round sh b.layout y b.run k reply = .ok (some a)) : attempts.Batch.step b sh k reply ⦃ r b' =>
      Matches (fun u v => u = v.1 ∧ b'.run = v.2.1 ∧ b'.layout = b.layout ∧ Prepares sh b' v.2.2) r a ⦄ := by
  obtain ⟨⟨o, r1⟩, h1, h⟩ := bind_ok h
  unfold attempts.Batch.step
  rw [h1]
  cases o with
  | Err e =>
    cases Result.ok_injective h
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, Matches]
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Step.unc]
    dsimp only at h
    cases hw : work sh b.layout y r1 with
    | none => rw [hw] at h; cases Result.ok_injective h
    | some z =>
      refine spec_bind (Step.work_spec W { b with run := r1 } hs (Step.Prepares.on P r1) hw) ?_
      rintro ⟨o, b1⟩ k1
      obtain ⟨e | y', r2⟩ := z <;> rw [hw] at h <;> dsimp only at h k1
      · cases Result.ok_injective h
        subst k1
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, Matches]
      · obtain ⟨rfl, rfl, k2, k3⟩ := k1
        obtain ⟨⟨o, r3⟩, h3, h⟩ := bind_ok h
        simp only [Step.unc, bind_tc_ok, h3]
        cases o <;> cases Result.ok_injective h
        · exact (spec_ok _).2 ⟨rfl, rfl, k2, Step.Prepares.on k3 r3⟩
        · exact (spec_ok _).2 rfl

end Refine.Serac.Proof
