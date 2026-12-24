import Refine.Freshet.Proof.Prepare.Parts
import Refine.Freshet.Proof.Prepare.Lot
import Refine.Freshet.Proof.Steer
import Refine.RangeKeys.Proof.Openings
/-! # What a plan keeps, and the number of nonces -/
noncomputable section
namespace Refine.Freshet.Prepare.Tabulate
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (Within modQ modB WordsK)
open Refine.RangeKeys (fq Red AllRed rowsOf Wide Gives Replies A64 Strings vget sget vempty vpush vfill vmut dext aext vext less more times
  yes no party_loop upto_succ one_yes one_no mem_upto upto_get upto_ext owned_get nats_get new_val flat_loop take_succ! set_get! idx_get
  get_mem mem_nats flatMap_const bytes_eq_nil range_cut)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes padFrom robust)
variable {O : Oracles} {g : Group} {grp : shape.Group}


theorem rising_le {S : List ℕ} (h : g.s.Rising S) : S.Nodup ∧ S ⊆ g.s.parties ∧ S.length ≤ g.s.n := by
  have nd : S.Nodup := h.1.imp ne_of_lt
  have sub : S ⊆ g.s.parties := fun i hi => mem_upto.2 (h.2 i hi)
  exact ⟨nd, sub, by simpa [Setting.parties] using (List.subperm_of_subset nd sub).length_le⟩
/-- The passing dealers are counted parties, each once. -/
theorem passing_facts {x : coordinator.Planned} (h : CoPlannedGood g x) : (nats x.plan.passing.val).Nodup ∧
    nats x.plan.passing.val ⊆ nats x.counted.dealers.val ∧ nats x.plan.passing.val ⊆ g.s.parties ∧
    x.plan.passing.val.length ≤ g.s.n ∧ (shapeOf x.counted.dealt.shape).Fits g := by
  obtain ⟨hc, ⟨⟨-, -, p3, -, p5, -⟩, -⟩, -⟩ := h
  obtain ⟨-, r2, r3⟩ := rising_le hc.2.1
  have := (List.subperm_of_subset p3 p5).length_le.trans r3
  exact ⟨p3, p5, List.Subset.trans p5 r2, by simpa [planOf] using this, hc.1.1⟩
theorem sorted_mono {l : List Sorted} {sh : Shape} {S T : List ℕ} (h : SortedFor g l sh S) (hT : T ⊆ S) : SortedFor g l sh T :=
  ⟨h.1, fun i hi => h.2 i (hT hi)⟩
/-- The place of party i in a list with one entry for each party. -/
theorem party_at (i : U8) (h : i.val ∈ g.s.parties) :
    ∃ j : Usize, (UScalar.cast .Usize i - 1#usize : Result Usize) = ok j ∧ j.val = i.val - 1 ∧ i.val - 1 < g.s.n := by
  have := mem_parties.1 h
  obtain ⟨j, e, hj⟩ := less (UScalar.cast .Usize i) (k := i.val - 1) (by scalar_tac)
  exact ⟨j, e, hj, by omega⟩

theorem tabling_nonces_spec (hw : Wide) (h : GroupIs grp g) (x : coordinator.Tabling) (hx : TablingGood g x) :
    x.nonces grp ⦃ r => r.val = (tablingOf x).nonces g ⦄ := by
  obtain ⟨-, -, -, p4, p5⟩ := passing_facts hx.1
  have := h.setting.ok.2
  unfold coordinator.Tabling.nonces
  refine spec_mono (nonces_spec hw h p5 _ (by rw [vec_len_val]; omega)) fun r hr => ?_
  rw [hr, vec_len_val, ← nats_length]; rfl

end Refine.Freshet.Prepare.Tabulate
