import MoulinHelped.Witness.Packed.KeyN
open Common
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof

theorem key_reachedN {G : Setup} (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) {T : Table G} {δ : Row → ℕ → Pair}
    (hδ : ∀ r : Row, δ r ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither r).support) (hT : More.Fit t δ T) :
    ∃ n key w s, (∃ xs, PathN Chain.table Play.init xs (w, (s, false))) ∧ More.Keyed Chain.table t T δ n key w s := by
  obtain ⟨xs, n, key, w, s, hp, hk⟩ := Packed.Wit.keyN_at hG t htm ht hne hnb hR hδ hT
  exact ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩
end MoulinHelped.Fast.Witness
