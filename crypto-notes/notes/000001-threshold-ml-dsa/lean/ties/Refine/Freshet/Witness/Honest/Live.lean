import Refine.Freshet.Witness.Honest.StandIns
import Refine.Freshet.Witness.Run.Strings
/-! # Runs on the standards' hashes meet all conditions -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Common Rust Spec Classical
open Fips204.Keccak (cshake256)

set_option maxRecDepth 100000 in
theorem seed_check : (Fips204.Twin.matrix Fips204.ml65 (Freshet.Run.gB "freshet/rho" (.replicate 32 7) 32) fun _ => true) = true := by
  decide +kernel
/-- ExpandA ends on the seed that the domain of sevens gives. -/
theorem expands : (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used
    (.ofFn (fix 32 (bytesG (oracles cshake256) "freshet/rho" (.replicate 32 7) 32)))).isSome := by
  have e : bytesG (oracles cshake256) "freshet/rho" (.replicate 32 7) 32 = Freshet.Run.gB "freshet/rho" (.replicate 32 7) 32 := by
    rw [Freshet.Run.gB, Fips204.Twin.now_eq]
    refine List.ext_getElem (by simp [bytesG, Refine.Nilas.first]) fun i h1 _ => Fin.ext ?_
    have hi : i < 32 := by simpa [bytesG, Refine.Nilas.first] using h1
    simp only [bytesG, Refine.Nilas.first, le, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact Freshet.Run.g_byte (by decide) _ (by omega)
  obtain ⟨A, hA, -⟩ := Fips204.Twin.matrix_spec seed_check
  rw [ofFn_fix 32 _ (Sharing.bytesG_length ..), e]
  exact Option.isSome_iff_exists.2 ⟨_, Fips204.expandA_keeps _ _ _ (by unfold Fips204.Bound.Le; decide) _ hA⟩

theorem honestLive : HonestLive := fun hw => ⟨_, oracles cshake256, hashed fun _ _ => rfl, fun n ok => by
  obtain ⟨grp, g, M, -, l⟩ := made hw ok rfl expands
  obtain ⟨x, -, -, -, -, -, -, -, U, -, hs, -⟩ := id M
  have ok := U.group.setting.ok
  have sp := ok.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u, v, a, b, c, d, e, -⟩ := fair_all ok (signs g.m) (by omega) shapes_fit.2
  exact ⟨grp, g, signs g.m, M, ⟨u, v, a, b, c, d, e⟩, fun u v e hf hv => ran hs hf (A := True) (fun _ _ h a => ⟨a trivial, h (a trivial)⟩)
    (fun _ => vouches hs hf e l) fun V => ⟨good V, played U V hv (A := False) (fun _ _ h _ => h) False.elim⟩⟩⟩

end Refine.Freshet.Prepare.Honest
