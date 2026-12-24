import ExactSeeds.SlotRuns.Witness.ControlsCoversViews
import ExactSeeds.SlotRuns.Proof.Premises
/-! # The controls on covers at the sizes of the design -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine

/-- An engine at the sizes of the design with nothing packed, whose set `C⁺` is the corrupt set. -/
theorem unpacked {N f T κ : ℕ} (v : (crowd N f T).Valid) (k : 1 ≤ κ) (s : N + κ ≤ 256) (C : Finset (Fin N)) (c : #C = f) :
    ∃ G : Engine (crowd N f T), G.Fits C (q ^ 11) ∧ G.Sized ∧ G.kappa = κ ∧ G.plus.1 = C ∧ 0 < G.most ∧ (∀ L, G.admits L) ∧
      ∀ c x, ¬ G.packs c x := by
  obtain ⟨G, z, most, -, -, kap, -, -, -, all, -, packs, -, -, fits⟩ :=
    Proof.premisesMet _ κ false false false false v rfl k s nofun nofun
  obtain ⟨U, fit⟩ := fits C c.le
  exact ⟨{ G with plus := U }, fit, ⟨z.1, z.2, z.3, z.4, z.5, z.6⟩, kap, (eq_of_subset_of_card_le fit.corrupt (U.2.trans c.symm).le).symm,
    (Nat.two_pow_pos 16).trans_eq most.symm, all, fun c x h => nomatch ((packs c x).1 h).1⟩
/-- **The premises of the control on covers and of its contrast hold together.** Let `N` holders, all online, with `f` corrupt have
`κ ≤ min(N - 2f, f + 1)` slots, as 1 of 4 on 2 and 8 of 25 on 9. An engine at the sizes of the design meets all rules, packs Fetch, and has views on
which a place of Fetch stands alone in its bundle. -/
theorem covers_met (N f κ : ℕ) (k : 1 ≤ κ) (few : κ ≤ f + 1) (room : 2 * f + κ ≤ N) (s : N + κ ≤ 256) (C : Finset (Fin N)) (c : #C = f) :
    ∃ G : Engine (crowd N f N), G.Fits C (q ^ 11) ∧ G.Sized ∧ G.kappa = κ ∧ G.plus.1 = C ∧ G.Spare ∧ Lone G := by
  obtain ⟨G, fit, z, kap, plus, most, all, none⟩ := unpacked (crowd_valid (by omega) le_rfl (by omega)) k s C c
  have sp : (repack G (powersetCard (G.kappa + 1) univ)).Spare :=
    spare_iff.2 ⟨rfl, kap ▸ room, kap ▸ few, keyed_all (show G.kappa + f ≤ N by omega) rfl⟩
  exact ⟨_, ⟨fit.profile, repack_valid fit.engine (fun _ => none _ _) _ sp, fit.corrupt, fit.size⟩, ⟨z.1, z.2, z.3, z.4, z.5, z.6⟩, kap, plus, sp,
    repack_lone fit.engine rfl most all _⟩
/-- **The premises of the control on fewer preparers hold together.** Among five holders with four online and holder 0 corrupt, an engine
at the sizes of the design with nothing packed meets all rules. With Fetch packed on two slots and the keys of two anchors it meets the rules for
packed places but that all preparers are online, and the keys among holders 0, 1, 3 and 4 all have the corrupt holder. -/
theorem fewer_met : ∃ G₀ : Engine (crowd 5 1 4), G₀.Fits {0} (q ^ 11) ∧ G₀.Sized ∧ (∀ c x, ¬ G₀.packs c x) ∧
    let G := repack G₀ twoAnchors
    G.plus.1 = {0} ∧ 2 * 1 + G.kappa = 4 ∧ Keyed G ∧ Lone G ∧ ∀ u : G.Sight, u.req.O = {0, 1, 3, 4} → Exposed {0} u := by
  obtain ⟨G, fit, z, kap, plus, most, all, none⟩ := unpacked (N := 5) (f := 1) (T := 4) (κ := 2)
    (crowd_valid (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) {0} rfl
  have h := four_of_five (repack G twoAnchors) kap rfl
  exact ⟨G, fit, z, none, plus, congrArg (2 * 1 + ·) kap, h.1.2.2.1, repack_lone fit.engine rfl most all _, h.2.1⟩
/-- **The premises of the control on halves hold together.** Let `3f + 2` holders, all online, have `f ≤ 63` corrupt, as 1 of 5 and 3 of 11. An
engine at the sizes of the design on `f + 2` slots with nothing packed meets all rules. With Fetch packed and a key for each set of `f + 3` holders
it meets the rules for packed places but `κ ≤ f + 1`. Two disjoint sets of honest parties then each complete a bundle of Fetch. -/
theorem halves_met (f : ℕ) (s : f ≤ 63) (C : Finset (Fin (3 * f + 2))) (c : #C = f) :
    ∃ G₀ : Engine (crowd (3 * f + 2) f (3 * f + 2)), G₀.Fits C (q ^ 11) ∧ G₀.Sized ∧ (∀ c x, ¬ G₀.packs c x) ∧
    let G := repack G₀ (powersetCard (f + 3) univ)
    G.kappa = f + 2 ∧ Keyed G ∧ C ⊆ G.plus.1 ∧ Lone G ∧ Split G C univ := by
  obtain ⟨G, fit, z, kap, -, most, all, none⟩ := unpacked (κ := f + 2) (crowd_valid (by omega) le_rfl (by omega)) (by omega) (by omega) C c
  have lone := repack_lone fit.engine rfl most all (powersetCard (f + 3) univ)
  have key : Keyed (repack G (powersetCard (f + 3) univ)) :=
    keyed_all (show G.kappa + f ≤ 3 * f + 2 by omega) (show _ = powersetCard (G.kappa + 1) _ by rw [kap]; rfl)
  exact ⟨G, fit, z, none, kap, key, fit.corrupt, lone, split lone kap (card_fin _) (subset_univ _) c⟩
end ExactSeeds.SlotRuns.Witness
