import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
import Refine.MoulinMajorityFull.Proof.CheckPads
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem onLink_of_mrel {ρ : ℕ} {i : Party G} {x : link.Link} {H : Here G} {o : PartyState G} (htok : (Task.keygen ρ : MoulinMajority.Task G).Ok)
    (hR : MRel .early false (.keygen ρ) i x H) (hn : H.l.n = 16) (ho : H.own = o) :
    Check.OnLink (Task.keygen ρ) i 17 o .early (fun H => H.bare = false) 0 x H := by
  obtain ⟨⟨hL, -, hbare, hsh⟩, ht, hi, hst, -, hAG, hSA, hruns, htr, hshow, hkeys⟩ := hR
  refine ⟨hL, ht, hi, by omega, htr, ho, fun _ => hkeys rfl, fun h => absurd rfl h, hst,
    by decide, fun f hf => ?_, by omega, hsh, hbare, by rw [ht, hi]; exact hshow, fun h => nomatch h⟩
  exact Check.padReady_of (by rw [ht]; exact htok) hAG hf (fun hd => by rw [ht, hi] at hd; exact hSA hd f hf)
    (by rw [ht, hi]; exact hruns)
omit X in
theorem lasts_bare : Check.Lasts (G := G) (fun H => H.bare = false) := by
  intro H H' y hb hf
  show (lateMid y.r H').bare = false
  rw [← hf.bare] at hb
  simpa [lateMid] using hb
end Refine.MoulinMajorityFull
