import Refine.Nilas.Proof.Signs.Outputs
import Fips204.Main
/-! # The crate's own bodies meet the premises of the claims on correctness -/
noncomputable section
namespace Refine.Nilas.Signs
open Aeneas Aeneas.Std Result Common Rust nilas Fips204
open Refine.Mldsa (par)

theorem sig_length {p X b pk mu σ} (h : verifyMu p X b pk mu σ = some true) : σ.length = p.sigLen := by
  unfold verifyMu at h
  split at h
  · cases h
  · next c => by_contra e; exact c (.inr e)

theorem realSigns : RealSigns := fun O hr => by
  refine ⟨fun hE => ⟨hr.h, fun ρ A h r c k => by rw [hr.mat ρ A h]; rfl, hE, hr.stock⟩, fun X s seed id hX hs e => ?_⟩
  obtain ⟨h1, h2⟩ := post_of ((identities O 0 ⟨0, 0, 0, []⟩).1 X s seed hX) e
  obtain rfl := h2 id rfl
  refine ⟨rfl, fun m rnd σ hσ => ?_⟩
  have stock : Stock (par id.set) := by cases id.set <;> simp [Stock, par]
  obtain ⟨c1, c2⟩ := Fips204.Main.correct _ stock real Mldsa.used (bytes id.public.val) (bytes id.secret.val)
  obtain ⟨made, full⟩ := Option.filter_eq_some_iff.1 ((hr.keygen ..).symm.trans h1.symm)
  obtain ⟨-, l, paired⟩ := c1 _ made
  rw [Option.mem_def, hr.sign, if_pos l] at hσ
  have v := (c2 l paired m _ [] [] σ).2.1 hσ
  refine ⟨(sig_length v).trans ?_, (hr.verify ..).2 ⟨of_decide_eq_true full, v⟩⟩
  revert hs
  cases id.set
  exacts [fun h => absurd rfl h, fun _ => rfl, fun _ => rfl]
end Refine.Nilas.Signs
