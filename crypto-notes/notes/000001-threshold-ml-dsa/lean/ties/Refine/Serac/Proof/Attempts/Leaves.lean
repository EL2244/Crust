import Refine.Serac.Proof.Attempts.Left
import Refine.Serac.Proof.Attempts.Ready
/-! # The form of what a pass leaves -/
noncomputable section
namespace Refine.Serac.Proof.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.SeedEngine.Batch.Build (word vec word_val word_eq word_of_val)
open Refine.NunatakCores (lists keeps runs placesIn groupsIn block deg pairs spread Cores)
open Refine.NunatakCores.Proof (mem_listed listed_length inSlot_length inSlot_nodup mem_inSlot)
open Refine.NunatakCores.Prep (toSlot fromSlot placed originsOf HoldsQ HoldsN HoldPlanes chunk rankOf Void)
open nunatak_cores.layout (Origin Fresh Slot)
open serac.attempts (Layout)
open Refine.Serac.Attempts
variable {r r' : run.Run} {sh : key.Share} {L : Layout} {y : State}

theorem made_form {new ready} (e : made sh L y r = some (.ok (new, ready), r')) :
    List.Forall₂ (fun x z => z.1 = x.2 ∧ z.2.signers = L.signers.val ∧ z.2.stage = x.2 % stages sh.group.profile) (y.carried.zipIdx.filter (!·.1)) new ∧
      ready.length ≤ y.count sh.group.profile ∧ (ready ≠ [] → L.signers.val.testBit sh.me.val) := by
  obtain ⟨new', f1, e⟩ := (Reads.mapM fun _ _ => (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).then fun _ => reads_pure _).bind e
  obtain ⟨all, f2, e⟩ := (Reads.mapM fun _ _ => Reads.mapM fun _ _ => reads_readyAt _ _ _).bind e
  cases pure_some e
  have a := mapM_reads (fun _ _ => (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).then fun _ => reads_pure _) f1
  have b := mapM_reads (fun _ _ => Reads.mapM fun _ _ => reads_readyAt _ _ _) f2
  refine ⟨?_, ?_⟩
  · rw [← List.zipIdx_map_fst 0 (List.filter _ _), List.forall₂_map_left_iff]
    refine a.imp fun x z h => ?_
    obtain ⟨_, -, h⟩ := (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).bind h
    cases pure_some h
    exact ⟨rfl, rfl, rfl⟩
  · unfold rankOf at b
    split at b
    · obtain ⟨o, _, one, none', rfl⟩ := List.forall₂_cons_left_iff.1 b
      cases none'
      exact ⟨by simpa using (range_reads (fun _ => reads_readyAt _ _ _) one).1.le, fun _ => ‹_›⟩
    · cases b; simp
theorem leaves [X : serac.Ext] : Attempts.Leaves := fun W sh b y reply o τ names a F P ht hs hz hc e => by
  refine spec_mono (finish_spec W F P reply e) ?_
  rintro _ m x rfl
  obtain ⟨⟨u, r₁⟩, -, e2⟩ := NunatakCores.Proof.bind_ok e
  cases u with
  | Err _ => obtain rfl : .error _ = a := by simpa using Result.ok_injective e2
             cases m
  | Ok d =>
  obtain ⟨⟨z, r₂⟩, e3, rfl⟩ := Option.map_eq_some_iff.1 (Result.ok_injective e2)
  cases z with
  | error _ => cases m
  | ok z =>
  obtain ⟨-, m1, m2⟩ := m
  obtain ⟨f1, f2, f3⟩ := made_form e3
  obtain ⟨ll, at'⟩ := carries_at hz
  have lv := hz.2
  simp only [deref_val, ← hc] at ll at' lv
  have σ := F.group.row.stages.1
  have ln : (named o).length = names.val.length := by simp [named, ht, partsOf]
  have idx : x.blocks.val.map (·.1.val) = (y.carried.zipIdx.filter (!·.1)).map (·.2) := by
    refine List.ext_getElem (by simp [m1.length_eq, f1.length_eq]) fun i h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    have g := m1.length_eq ▸ h1
    simp only [List.getElem_map]
    exact (List.forall₂_iff_get.1 m1 |>.2 i h1 g).1.trans (List.forall₂_iff_get.1 f1 |>.2 i h2 g).1
  refine ⟨⟨?_, fun z hz => ?_⟩, ⟨?_, fun z hz => ?_⟩, ?_, fun z hz => ?_⟩
  · rw [m1.length_eq, ← f1.length_eq, ln, ← ll]; exact (List.length_filter_le ..).trans (by simp)
  · obtain ⟨_, -, g⟩ := forall₂_mem m1 z hz; exact g.2.2
  · rw [m2.length_eq, ln]; exact f2.trans (by rw [State.count, ll, Nat.mul_div_cancel _ σ])
  · obtain ⟨w, hw, g⟩ := forall₂_mem m2 z hz; exact ⟨g.2, hs ▸ f3 (List.ne_nil_of_mem hw)⟩
  · refine List.Nodup.of_map (·.val) ?_
    rw [List.map_map, Function.comp_def, idx]
    exact ((List.filter_sublist.map _).nodup (by rw [List.zipIdx_map_snd]; exact List.nodup_range'))
  · obtain ⟨w, hw, g1, g2, -⟩ := forall₂_mem m1 z hz
    obtain ⟨v, hv, g3, g4, g5⟩ := forall₂_mem f1.flip w hw
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hv
    obtain ⟨lt, h3⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 h1)
    have ei : z.1.val = v.2 := g1.trans g3
    have d : v.2 / stages sh.group.profile < names.val.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have r := Nat.mod_lt v.2 σ
    have := at' _ _ d r
    rw [Nat.div_add_mod', getElem!_pos y.carried _ lt, h3] at this
    refine ⟨by rw [g2.2.1, g5, ei], UScalar.eq_of_val_eq (by rw [g2.1, g4, hs]), ?_⟩
    have l1 : 1 + v.2 % stages sh.group.profile < names.val[v.2 / stages sh.group.profile].val.length := by rw [lv _ (List.getElem_mem d)]; omega
    rw [getElem!_pos names.val[v.2 / stages sh.group.profile].val _ l1, show v.1 = false by simpa using h2] at this
    simp only [ei, named, ht, partsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem d, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem l1, Option.not_isSome_iff_eq_none.1 (Bool.eq_false_iff.1 this.symm), Option.map_none]

end Refine.Serac.Proof.Att
