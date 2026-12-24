import MoulinMajority.Sealed.OnBytes.Moves.Vetted.Proof
/-! # The theorems on the game that refuses an untrusted start -/
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Vetted
open Common
theorem rule_passes : Passes := passes
theorem layer_counts : Keeps := keeps
theorem unforgeable : Unforgeable := fun G T K n M S A s ev co f c p => let k := (keeps G T K _).2 n M S A
  ((passes G T K).1 A).1.trans (Making.unforgeable G T K n M S _ s ev co f (k.2 c) (k.1 p))
theorem unforgeable_here : UnforgeableHere := fun G T K n M S A s ev co f c p => let k := (keeps G T K _).2 n M S A
  ((passes G T K).1 A).2.trans (Making.unforgeable_here G T K n M S _ s ev co f (k.2 c) (k.1 p))
theorem secret : Secret := fun G T K n M S pre A s ev co f c p => let k := (keeps G T K _).2 n M S A
  ((passes G T K).2 A).trans (Making.secret G T K n M S pre _ s ev co f (k.2 c) (k.1 p))
theorem unforgeable_by : UnforgeableBy := fun G T K n d h M S A s ev co f hv hb p => let g := vet_gains hv hb p.1
  (Real.sqrt_le_sqrt ((passes G T K).1 A).1).trans (Making.unforgeable_by G T K n d h M S _ s ev co f g.1 g.2 (((keeps G T K _).2 0 M S A).1 p))
theorem unforgeable_here_by : UnforgeableHereBy := fun G T K n d h M S A s ev co f hv hb p => let g := vet_gains hv hb p.1
  (Real.sqrt_le_sqrt ((passes G T K).1 A).2).trans (Making.unforgeable_here_by G T K n d h M S _ s ev co f g.1 g.2 (((keeps G T K _).2 0 M S A).1 p))
theorem secret_by : SecretBy := fun G T K n d h M S pre A s ev co f hv hb p => let g := vet_gains hv hb p.1
  (Real.sqrt_le_sqrt ((passes G T K).2 A)).trans (Making.secret_by G T K n d h M S pre _ s ev co f g.1 g.2 (((keeps G T K _).2 0 M S A).1 p))
theorem unforgeable_quantum : UnforgeableQuantum := fun G T K n d h M S A s ev co f caps p => unforgeable_by G T K n d h M S _ s ev co f
  ((Hop.tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
theorem unforgeable_here_quantum : UnforgeableHereQuantum := fun G T K n d h M S A s ev co f caps p => unforgeable_here_by G T K n d h M S _ s ev co f
  ((Hop.tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
theorem secret_quantum : SecretQuantum := fun G T K n d h M S pre A s ev co f caps p => secret_by G T K n d h M S pre _ s ev co f
  ((Hop.tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
theorem refuses : Refuses := fun _ _ _ c i run => ⟨fun _ _ _ _ _ no => stops c i run _ fun v =>
  let ⟨j, r, x, y, n, m, k, e⟩ := v _ rfl; no j r x y n m k e, passes_on c i run⟩
end MoulinMajority.Sealed.OnBytes.Moves.Making.Vetted
