import MoulinCores.Proof.Engine.Keyed.Terms

/-! # Control: with one digest for all titles the pads repeat -/
noncomputable section
namespace MoulinCores.Run.Keyed.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine
open MoulinCores.Wire (Label With)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (L : Later K) {Q : Type} {A : Q → Type}

/-- **Control.** Let `digest` give one value for all titles. Then a signer adds the same pad to its terms in a stage of all attempts and views of one crew, so the
difference of two messages is the difference of the terms. The bound pays for this case in full, since any two titles of the run then collide. -/
theorem shared_pad (one : ∀ t t', L.digest t = L.digest t') (k : p.Party → L.Key) (c : p.Crew) (j : p.Party) (s : ℕ) :
    (∃ P : Vec 6 Fq × Fp, ∀ g a v holds lead x y seed, send c holds lead x y j (.stage a s v) (fun i => padFor (m := With (R := F.rings) Q A)
      (fun z => pure (L.pad (k i) z)) s(j, i) (L.digest (title p g (.stage a s v)), c) (.stage a s v)) seed =
        pure ((Label.stage a s v).gather c j (term c holds lead x y 0 (Classical.arbitrary _) j (.stage a s v)) + P)) ∧
    ∀ log : List (Title F.Dg), ∀ t ∈ log, ∀ t' ∈ log, t ≠ t' → ∃ t ∈ log, ∃ t' ∈ log, t ≠ t' ∧ (L.digest t = L.digest t' ∨ L.name t = L.name t') := by
  let d := L.digest (none, none, .top 0 [])
  let pads (i : p.Party) : Vec 6 Fq × Fp := if i = j then 0 else L.pad (k i) (s(j, i), .stage s, d, c)
  refine ⟨⟨(Label.stage 0 s { msg := [] }).gather (R := F.rings) c j fun O => ∑ i ∈ O.erase j, signed j i (pads i), fun g a v holds lead x y seed => ?_⟩,
    fun log t ht t' ht' e => ⟨t, ht, t', ht', e, .inl (one t t')⟩⟩
  rw [one (title p g _) (none, none, .top 0 [])]
  simp only [send, padFor]
  erw [show (fun i : p.Party => if i = j then (pure 0 : With (R := F.rings) Q A (Vec 6 Fq × Fp)) else pure (L.pad (k i) (s(j, i), .stage s, d, c))) =
    fun i => pure (pads i) from funext fun i => (apply_ite pure ..).symm, each_pure]
  rw [pure_bind, ← gather_add]
  rfl

end MoulinCores.Run.Keyed.Witness
