import Refine.MoulinHelpedSealed.Witness.Zero
import Refine.MoulinHelpedSealed.Witness.Idle
/-! # A secret can be guessed -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Common.Hop MoulinHelped.Witness
open MoulinHelped.Sessions (mine startsBatch)
set_option exponentiation.threshold 2100

theorem falls : Falls := fun wide => by
  obtain ⟨N, key, kept, suits, fits, -, -, t0, -, drawn, -, held, -⟩ := zero wide
  let j : Party big := ⟨1, by decide⟩
  obtain ⟨v, mk⟩ := held j (by decide)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 mk
  let d : Refine.Helped.Drawn := fun | .inl z => Chain.table z | .inr f => ofBytes f 0
  refine ⟨big, N, Refine.Helped.Witness.scheme, _, _, _, n, both fun k => (v k).1, fun k => (v k).2, suits, Refine.Helped.Witness.sized, fits, by decide,
    fun a ma r => chance_pos _ r _ _ d ?_⟩
  let o := table (G := big) (tablesOf Refine.Helped.Witness.scheme r d)
  rw [idle]; erw [fixed_bind]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, drawn o fun _ => rfl, ?_⟩
  have honest : ¬ (⟨(kept.map (·.2.1), ()), big.corrupt.toList.map .corrupt⟩ : Log (layered N.form)).Corrupt j := fun h => by
    obtain ⟨i, hi, e⟩ := List.mem_map.1 h; cases e; exact absurd (mem_toList.1 hi) (by decide)
  have at' : (mine kept j)[n]? = some (j, key, v) := by simp [mine, List.getElem?_map, hn]
  have calm : Budget (⟨(kept.map (·.2.1), ()), big.corrupt.toList.map .corrupt⟩ : Log (layered N.form)) := fun _ _ _ _ _ _ _ _ m => by simp at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
  rcases ma with rfl | rfl | rfl
  · have : (kept.map (·.2.1))[n]? = some key := by simp [List.getElem?_map, hn]
    simp only [found, this, Option.elim_some]
    refine (PMF.mem_support_pure_iff ..).2 (eq_true ⟨⟨⟨?_, ?_⟩, ?_⟩, calm⟩).symm
    · simp [size]
    · simp [size]
    · rw [t0]; show Common.image (0 : Mat) 0 = 0; funext k; simp [Common.image, Mat.app, modq, ringMul]
  · exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨⟨j, honest, (j, key, v), at', rfl, rfl⟩, calm⟩).symm
  · exact (PMF.mem_support_pure_iff ..).2 (eq_true ⟨⟨j, honest, (j, key, v), at', rfl, fun _ => rfl⟩, calm⟩).symm
end Refine.MoulinHelpedSealed
