import Refine.Gyre.Proof.Each
import Refine.Gyre.Witness.Many
import Gyre.Party.Many.Witness.Each
/-! # Witness: the premises under a cap for each process can be met together on the code -/
noncomputable section
namespace Refine.Gyre.Witness.Many
open Common
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Many

/-- In the setting of `joint`, the premises but the word size hold at `2 ^ 74` moves for each adversary within the caps, on tables and on bytes. -/
theorem each (wide : Bool) (enc₀) (he : Function.Injective enc₀) : Stock stock ∧ (∃ X : Party.Table → gyre.Ext, ∀ g, Answers (X := X g) (oracles stock g)) ∧
    (∀ 𝒜 : Many.Adversary (setup wide), Bounded 𝒜 (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80) → Spread 𝒜 →
      Each.Premises wide (setup wide) stock (2 ^ 30) Many.decoder enc₀ 𝒜 (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80) Mldsa.used.tries) ∧
    (∀ 𝒜 : Raw.Attacker (setup wide), Raw.Bounded 𝒜 (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80) →
      (∀ k n, (𝒜 k).Calls (Sum.elim (Move.feeds n) fun _ => false) (2 ^ 64 - 1)) →
      Each.Premises wide (setup wide) stock (2 ^ 30) Many.decoder enc₀ (Party.Many.decoded (Raw.plain 𝒜)) (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80) Mldsa.used.tries) ∧
    ∃ 𝒜 : Many.Attacker (setup wide), (∀ k c, (𝒜 k).Calls (· matches .deliver ..) c → 2 ^ 74 ≤ c) ∧
      Each.Premises wide (setup wide) stock (2 ^ 30) Many.decoder enc₀ (Party.Many.decoded 𝒜) (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80) Mldsa.used.tries := by
  obtain ⟨a, b, c, d, e, f, g, i, j, -⟩ := joint wide enc₀ he _ (Party.Many.Witness.bounded _ ⟨0, (by decide : 0 < 153)⟩ Party.Witness.committee)
  have all (𝒜 : Many.Adversary (setup wide)) (h : Bounded 𝒜 (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80)) (s : Spread 𝒜) :
      Each.Premises wide (setup wide) stock (2 ^ 30) Many.decoder enc₀ 𝒜 (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80) Mldsa.used.tries :=
    ⟨c, d, e, f, g, i, j, h, s, by norm_num [callsOf, setup], by norm_num [movesOf], by decide⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ 74 := ⟨_, rfl⟩
  refine ⟨a, b, all, fun 𝒜 h s => all _ (Raw.counts _ 𝒜 _ _ _ _ h) (Each.rawSpread _ 𝒜 s), fun _ => Party.Many.Witness.flood (· / 2 ^ 34) ([], [], []) n,
    fun _ c h => hn ▸ Party.Many.Witness.flood_all _ _ (fun _ => rfl) n c h, ?_⟩
  unfold Party.Many.decoded; simp only [Party.Many.Witness.flood_map]
  exact all _ (hn ▸ Party.Many.Witness.flood_bounded _ _ (by omega) (by omega)) fun _ => Party.Many.Witness.flood_spread _ n
end Refine.Gyre.Witness.Many
