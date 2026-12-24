import Refine.Serac.Proof.Sources.Drawn
import Refine.Serac.Proof.Profile.Facts
import Refine.SeedEngine.Proof.Program.Apart
import Refine.SeedEngine.Proof.Program.Calls
import Refine.SeedEngine.Proof.Draw
/-! # The claim on the draws of a release -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Refine.SeedEngine Refine.SeedEngine.Batch Sources
variable [X : serac.Ext]

theorem sources_of (hC : Build.Calls) (hA : Build.Apart) (hD : DrawsOutside) : Sources := by
  intro W aes ha hl sh k S vw slot row fit ⟨⟨e1, e2, e3⟩, _, _, e4, _⟩ chosen hs those id h1 h2
  have z := row.sizes
  have len : those.val.length = f sh.group.profile + 1 := by
    rw [← nats_length, h1, keepers, List.length_take, chosen.length]; omega
  have sub : ∀ v ∈ those.val, v.val ∈ listed S := fun v hv => List.mem_of_mem_take (h1 ▸ List.mem_map_of_mem hv : v.val ∈ keepers sh S)
  obtain ⟨_, er, w, wide, rfl, hw, p1, p2, pc, p3, p4, p5, pg, p6, p7, p8, p9, p10⟩ := spec_imp_exists (sources_spec W hC hA k.terms those slot fit.fit.valid
    (by rw [e1, e2, e3]; exact (by decide : ∀ l ∈ allRows, l[3]! = 1 ∨ 3 * l[2]! < l[1]!) _ row.mem)
    (by rw [e2]; exact len) (by rw [e2]; exact z.2.1) (.of_map _ (show (nats those.val).Nodup from h1 ▸ (listed_nodup S).sublist (List.take_sublist ..)))
    (fun v hv => by rw [e1]; exact chosen.lt (Finset.mem_filter.2 ((Batch.Proof.mem_listed.1 (sub v hv)).imp_left Finset.mem_range.2))) (by rw [e3]; exact hs))
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (hD W _ aes ha hl w.plan k id p1 p2 fit p3.symm (by simp [pc, show k.tag.digest.val = [] from fit.fit.tag.1]) fit.fit.tag.2.2.1 p4 p5 (pg k))
  refine ⟨w, o, er, eo, ?_⟩
  have κ : slots sh.group.profile = k.terms.slots.val := by rw [e3]
  rw [← h1, ← h2, ← len, κ, ← e4]
  exact drawn_of (fun w lt => let h := ho w lt; ⟨h.1, h.2.1, h.2.2.1⟩) p3 (by simp) (by omega) (by omega) hw p6 p7 p8 p9 p10
theorem sources_holds : Sources := sources_of Build.Code.calls_holds Build.apart_holds Batch.Proof.drawsOutside_holds

end Refine.Serac.Proof
