import MoulinMajority.Witness.Packed.LoadRun
import MoulinMajority.Witness.Runs.Load2
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}

theorem loadCalm (hk : KeyFive g five z key) {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x) :
    LCalm g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 2 := by
  have hq : ∀ j, EveryL (Calm1L (ta key)) Witness.Served (loadQ z key T δ j) :=
    fun j => EveryL.map _ (everyL_loading _ j _ _ _)
  have hks : ∀ j, Witness.Kinds [((ta key).parties, true), ((ta key).parties, false)] (loadQ z key T δ j) :=
    fun j => Kinds.map _ (kinds_loading _ j _ _ _)
  have hnf : ∀ n < 2, ∀ j ∈ three, lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) n j ≠ .fail := by
    intro n hn j hj
    obtain ⟨A, hone⟩ := loadOne hk ha
    obtain ⟨c, k, -, -, h1, -⟩ := hone j hj
    obtain ⟨F, K, hFK, -⟩ := loadQ_fly (z := z) (key := key) (T := T) (δ := δ) j
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · rw [lq_zero, hFK]; intro h; cases h
    · rw [h1]; intro h; cases h
  exact lcalm_ofQ (ta key) g (loadOwn z key T δ) (loadQ z key T δ) 2 hq
    (fun n hn j hj => fly_of_nofailQ (ta key) g _ _ _ hq hks _ (by simpa using hn) j (hnf n hn j hj))
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofQ (ta key) g _ _ _ hq hks _ n i j hi hj)

end MoulinMajority.Packed.Wit
