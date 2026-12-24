import MoulinHelped.Proof.KeyConsistency.StepLateRecsBase
import MoulinHelped.Proof.KeyConsistency.StepWorldTots
import MoulinHelped.Proof.Simulation.LinkBase
open MoulinMajority
noncomputable section
namespace MoulinHelped.Key.SW
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles}

theorem total_curve' (ok : G.Ok) {ρ : ℕ} (ht : (Task.keygen ρ : Task G).Ok) {v : Party G → OutputShares} {x : Output} {c : ℕ → Vals}
    (h : ∀ j ∈ G.members ρ \ G.corrupt, v j x = curve (G.f ρ) c (G.point j)) : secretOf (G.members ρ) (G.f ρ) v x = c 0 := by
  set S := (((G.members ρ \ G.corrupt).sort (· ≤ ·)).take (G.f ρ + 1)).toFinset with hSdef
  have hS : S ⊆ G.members ρ := fun j hj => (Finset.mem_sdiff.1 (least_sub _ _ hj)).1
  have hcard : G.f ρ + 1 ≤ #S := by
    have fb := f_bounds ok ht rfl
    have cl := corrupt_le ok ht
    simp only [Task.f, Task.committee, Task.parties] at fb cl
    have hsd : G.f ρ + 1 ≤ #(G.members ρ \ G.corrupt) := by
      have := Finset.card_sdiff_add_card_inter (G.members ρ) G.corrupt
      omega
    rw [hSdef, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)),
      List.length_take, Finset.length_sort]
    omega
  have hc := through_curve (x := G.point) ((point_injOn ok ρ).mono hS) (fun a _ => (point_le ok a).2) hcard c 0
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply] at hc ⊢
  rw [← hSdef, Finset.sum_congr rfl fun j hj => by rw [h j (least_sub _ _ hj)], hc]
  simp only [curve, Nat.cast_zero]
  rw [Finset.sum_range_succ']
  simp

theorem fit_of_well (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) :
    ∀ (no : ℕ) (I : SessionId G) (v : Party G → OutputShares), z.1.committed[no]? = some (I, v) → I.1 matches .keygen _ →
      ∀ d : Transcript G, d.sid = some I → ∀ x ∈ [Output.key, .tieMask], ∃ c : ℕ → Vals, c 0 = z.1.tots d x ∧
        ∀ j ∈ I.1.parties \ G.corrupt, z.1.keepAt d j x = curve I.1.f c (G.point j) := by
  intro no I v hno hm d hd x hx
  obtain ⟨ρ, hρ⟩ : ∃ ρ, I.1 = .keygen ρ := by revert hm; cases I.1 <;> simp
  have hlen := hw.owes.length_eq
  have hnl : no < ds.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hno).1
  obtain ⟨C, hC⟩ : ∃ C, (z.1.crowds ds)[no]? = some C := by
    rw [crowds_get]; exact ⟨_, by rw [List.getElem?_eq_getElem hnl]; rfl⟩
  obtain ⟨-, -, -, I', v', hno', hCI⟩ := crowd_at hw hC
  rw [hno] at hno'; cases hno'
  replace hCI := hCI (.inr (.inr ⟨ρ, hρ⟩))
  have hCt : C.t = .keygen ρ := by show C.base.task = _; rw [← rid_fst hCI, hρ]
  have hI : I ∈ z.1.committed.map (·.1) := List.mem_map.2 ⟨_, List.mem_of_getElem? hno, rfl⟩
  obtain ⟨b, hb, hbr, hbk⟩ := (hw.sane.passed.2 I).1 hI
  have hx1 : x ≠ .pad := by simp at hx; rcases hx with rfl | rfl <;> exact fun e => nomatch e
  have hx2 : x ≠ .wideMask := by simp at hx; rcases hx with rfl | rfl <;> exact fun e => nomatch e
  obtain ⟨c, hc⟩ := hw.fit C (List.mem_of_getElem? hC) (by rw [hCt])
  have hke := keepAt_eq passed planned ok hw hC hCt (hd.trans hCI.symm) ⟨b, hb, hbr.trans hCI.symm, hbk⟩
  have ht : (Task.keygen ρ : Task G).Ok := by
    obtain ⟨ca, hca⟩ := List.mem_iff_getElem?.1 hb
    have := (hw.sane.runs ca b hca).task.1
    rwa [← rid_task hbr, hρ] at this
  have hcur : ∀ j ∈ G.members ρ \ G.corrupt, z.1.keepAt d j x = curve (G.f ρ) (fun k => c k x) (G.point j) := by
    intro j hj
    have hj' : j ∈ C.t.parties \ G.corrupt := by rw [hCt]; exact hj
    rw [hke j hj' x hx1, hc j hj' x hx1 hx2, hCt]; rfl
  refine ⟨fun k => c k x, ?_, ?_⟩
  · show c 0 x = secretOf d.task.parties d.task.f (z.1.keepAt d) x
    rw [← rid_task hd, hρ]
    exact (total_curve' ok ht hcur).symm
  · rw [hρ]; exact hcur
end MoulinHelped.Key.SW
