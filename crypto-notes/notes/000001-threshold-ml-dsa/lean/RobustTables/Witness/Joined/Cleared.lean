import RobustTables.MainJoined
import RobustTables.Witness.Joined.Gathers
import RobustTables.Witness.Joined.Met
import RobustTables.Witness.Run.Prepare

/-! # Joined accounts beside the run: the premises on a cleared tally, and the price in numbers -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly Finset Function Classical SeedEngine MoulinTables MoulinTables.Wire Firm
open MoulinCores (bits)
open RobustTools (Claim Checks)
open Adaptive.Records (Scheme)
section
open Firm.Joint
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
/-- **The premises of `JoinedCleared` on the world, the view, the replies and the rows hold together** on a batch with no fold, for any values under the run, some coins and independent bundles
that share no element. That such bundles may cover round 1 is shown in `singles_cover` and `bundles_met`. -/
theorem cleared_met (U : Sets p.Party p.f) (ε : ℝ) (fine : X.Fine C U.1 ε) (ok : J.Ok C) (b : Name) (plain : J.R.blocks b = none) (θ : Name → List J.Bundle)
    (free : ∀ B ∈ θ b, Free B) (apart : Apart (θ b)) (under : Course.Under) (g : J.R.Dg) (coins : J.R.Coins) :
    ∃ (W : J.World C) (G : J.R.Ground) (u : J.R.Sight) (d : ℕ → J.R.Dg) (m : ℕ → p.Party → J.R.Msg) (e : p.Party → J.R.Λ)
      (h : p.Party → (J.accounting C).Hand) (y : p.Party → (J.accounting C).Part), G.under = under ∧ Ties W G b ∧ (∀ j c, (h j c).1 = hand U W j c) ∧
      u.said.length = Course.Sight.rounds J.R b ∧
      let v (n : ℕ) : J.R.Sight := { u with last := d n, said := u.said.take n }
      (∀ n (hn : n < u.said.length), (v n).Takes b u.said[n].1 ∧ Gathers (θ b) b (v n) (m n) u.said[n].1) ∧
      ∀ j ∈ X.crew b, Checks.Sound (G := (J.accounting C).toChecks)
        (flat C (joinedRun θ b j ⟨u, (List.range u.said.length).map fun n => (v n, m n j), some (e j)⟩)) (h j) (y j) := by
  let G : J.R.Ground := ⟨under, Run.blankKnown J.R, Run.blankOffer J.R, 0, fun a => { slot := J.R.slotOf a }⟩
  let W : J.World C := ({ named := fun | some (.attempt a) => G.named a | _ => {}, points := 0, side := {}, nonce := under.x },
    { under := under, known := some G.known, offers := fun _ => some (G.offer, G.masks) })
  have T : Ties W G b := ⟨rfl, rfl, rfl, fun a _ => ⟨rfl, rfl, rfl⟩⟩
  let u₀ : J.R.Sight := ⟨g, g, []⟩
  let m (j : p.Party) : J.R.Msg := RobustTools.Wording.real W.2.words (u₀.sending C U.1 G b j)
  obtain ⟨e₀, he⟩ := gathers_met ok.course free apart u₀ m ∅
  let u : J.R.Sight := ⟨g, g, [(.first e₀ ∅, coins)]⟩
  let e (j : p.Party) : J.R.Λ := RobustTools.Tallying.real W.2.tally (.enter u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U)) ()
  let h (j : p.Party) : (J.accounting C).Hand := fun c => (hand U W j c, 0)
  let r (j : p.Party) : J.Record := ⟨u, [(u₀, m j)], some (e j)⟩
  refine ⟨W, G, u, fun _ => g, fun _ => m, e, h, fun j => Groups.part (G := (J.accounting C).toChecks) (joinedRun θ b j (r j)) [] (h j), rfl, T, fun _ _ => rfl,
    by simp [u, Course.Sight.rounds, plain], fun n hn => ?_, fun j hj => ?_⟩
  · obtain rfl : n = 0 := by simpa [u] using hn
    exact ⟨⟨rfl, empty_subset _⟩, he⟩
  · refine (MainJoined.joinedRunRows p X J C U ε W G θ b j (r j) (h j) fine ok hj T fun _ => rfl).2 ⟨fun y hy => ?_, fun _ he => ?_⟩
    · obtain rfl := List.mem_singleton.1 hy
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain rfl : e j = _ := Option.some.inj he
      rfl
end
open Firm.Knit
set_option exponentiation.threshold 1100 in
/-- **On the data of the witnesses, with digests of 64 bytes, the prices of accounts and of the run are the terms for signatures and at most `2^-123`,** at `2^128` calls and `2^120` moves. -/
theorem price_met {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {θ C U Γ} (fits : KnitFits J θ C U Γ 64) (E G) :
    price (J := J) (C := C) E G (bits 256) (2 ^ 128) (2 ^ 120) + J.R.price C (2 ^ 128 + 2 ^ 120) ((J.Y.most + 2) * 2 ^ 120) ≤
      ∑ j, (J.Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + bits 123 := by
  have n := MainJoined.joinedNumbers.2 p X J.R C fits.holders fits.run.least.1.ge fits.run.digests.ge
  rw [fits.most, price, fits.digests.1, fits.digests.2]
  rw [Batch.Numbers.b 125, Batch.Numbers.b 254] at n
  rw [Batch.Numbers.b 256]
  have : ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 256) + ((2 ^ 128 : ℕ) + (2 ^ 120 : ℕ)) ^ 2 / ((2 ^ (8 * 64) : ℕ) : ℝ) + ((2 ^ 128 : ℕ) + (2 ^ 120 : ℕ)) ^ 2 / ((2 ^ (8 * 64) : ℕ) : ℝ) ≤ 1 / 2 ^ 125 + 1 / 2 ^ 254 := by norm_num
  norm_num at this n ⊢
  linarith

end RobustTables.Witness.Knitted
