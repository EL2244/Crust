import Refine.Serac.Proof.Honest.TrueTop
import Refine.Serac.Proof.Honest.TrueCheck
import Refine.Serac.Proof.Lengths
/-! # The sums hold the true values -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms (entry)
open Common (Bytes)
open Fips204 (Rq)
namespace Tru
variable {g : key.Group} {S O : ℕ} {sh : ℕ → key.Share} {layer : ℕ → List Bytes} {h : ℕ → Holding} {v : Values}

theorem down (hs : Shared g S sh h v O) (sub : members S ⊆ members O) : Shared g S sh h v S :=
  { hs with
    kit := fun j hj => hs.kit j (sub hj)
    test := ⟨fun i hi => Lies.mono (hs.test.1 i hi) le_rfl sub, fun i hi => Lies.mono (hs.test.2.1 i hi) le_rfl sub,
      Lies.mono hs.test.2.2 le_rfl sub⟩
    products := fun a ha => Lies.mono (hs.products a ha) le_rfl sub }

theorem rest_length (hs : Shared g S sh h v O) (c : Rq) {s j : ℕ} (hs' : s < stages g.profile) (hj : j ∈ members S) :
    (restOf (sh j) c ((h j).x s)).length = block g.profile.cores := by
  rw [restOf, NunatakCores.shifted, List.length_mapIdx, ((hs.fit j hj).2 s hs').1.points.1]

theorem stage_true (t : Team g S sh layer) (hs : Shared g S sh h v O) (c : Rq) {s : ℕ} (hs' : s < stages g.profile) :
    ((blocks g.profile S).flatMap fun x => (List.range x.2.1).map fun k =>
      (sumOver x.2.2 fun j => weight pointQ 0 x.2.2 j * (restOf (sh j) c ((h j).x s))[x.1 + k]!).val) =
    (List.range (block g.profile.cores)).map fun k => (entry (v.low c) (s * block g.profile.cores + k)).val := by
  have be := t.row.cores.block_eq
  rw [← blocks_tile (S := S) t.row, List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  rw [List.range'_eq_map_range, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have kl := List.mem_range.1 hk
  have within := blocks_within t.row x hx
  obtain ⟨sub, -, card⟩ := (inBounds_holds _ S t.row t.signers).2.2.2.1 x hx
  set n := block g.profile.cores
  have lt : s * n + (x.1 + k) < 6 * 256 := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hs')
    rw [Nat.succ_mul, show stages g.profile * n = 1536 from be.1] at this
    omega
  have lies := hs.low t c ⟨_, lt⟩
  have d1 : (s * n + (x.1 + k)) / n = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have d2 : (s * n + (x.1 + k)) % n = x.1 + k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [show block g.profile.cores = n from rfl, d1, d2] at lies
  rw [Function.comp, Terms.Proof.entry_of_lt _ lt, sumOver, rebuildQ (Lies.mono lies le_rfl sub) (show f g.profile < _ by omega)]
end Tru

theorem trueSums_holds : TrueSums := by
  intro g S O sh layer h v d c p t sub hs
  have can := cancels g S sh layer t d
  have sz := t.row.sizes
  have card : f p < (members S).card := by rw [t.signers.1]; exact sz.2.2.1
  have sig : ∀ j ∈ members S, Signs (sh j).group.profile (sh j).me.val S := fun j hj => by
    rw [t.group hj, t.me hj]; exact ⟨t.signers, (mem_members.1 hj).2⟩
  refine ⟨Tru.top_true t hs d, fun s hs' b hb => ⟨fun more => ?_, fun m hm => ?_⟩⟩
  · rw [can.2.1 s _ b more _ hs' (fun j hj => Tru.rest_length hs c hs' hj) hb rfl, Tru.stage_true t hs c hs']
  have lb : ∀ j ∈ members S, (b j).length = stageEnd p S j := fun j hj => by
    have := (lengths_holds (sh j) (layer j) S d (t.own j hj).2.2 (sig j hj)).2.2.1 s _
      (by rw [t.group hj]; exact Tru.rest_length hs c hs' hj) _ (hb j hj)
    rwa [t.group hj, t.me hj] at this
  refine ⟨fun more => ?_, fun tg own first tagged sent => ?_⟩
  · rw [can.2.2.1 _ b m more _ lb hm rfl, sumOver, rebuildP ((Tru.down hs sub).masked (fun j hj => (t.own j hj).2.2) c) card]
  · obtain ⟨sums, e, add⟩ := can.2.2.2.1 c (fun j => (h j).a) (fun j => b j ++ m j) own tg ((listed S).map fun j => b j ++ m j ++ tg j) first
      (fun j hj => ⟨(hs.fit j hj).1, by
        rw [List.length_append, lb j hj, (lengths_holds (sh j) (layer j) S d (t.own j hj).2.2 (sig j hj)).2.2.2.1 _ _ (hm j hj)]⟩)
      sent (by simp [Rising])
    exact ⟨sums, e, fun k hc shows l hl => Tru.check_true t first tagged hc shows hl (add l hl)⟩

end Refine.Serac.Proof.Honest
