import MoulinMajority.Sealed.OnBytes.Chosen.Statement
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Under
import MoulinMajority.Sealed.OnBytes.Tables.Claims
import Common.Hops.Back
/-! # The claims on bytes, from the step to the process and the claims on the process -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open RealKem (rootTerm' addedTerm' kemTerm)
variable {T : Site} {K : MoulinMajority.Kem}
section Terms
variable (n d h m c : ℕ) (G) (M : ℕ)
theorem root_nonneg : 0 ≤ rootTerm' ((Gains.quantum n d h).under (· + 1) m) G c M := by
  simp only [rootTerm', Chosen.rootTerm, Gains.under, Gains.quantum]; positivity
theorem added_nonneg : 0 ≤ addedTerm' ((Gains.quantum n d h).under (· + 1) m) G c M := by
  simp only [addedTerm', Chosen.addedTerm, Gains.under, Gains.quantum]; positivity
end Terms
theorem kem_nonneg {W : Wire G} (win : Goal (layered W) α) (M S A) : 0 ≤ kemTerm K W win M S A :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (by positivity) (add_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)))
theorem relay_gains (r : Relays) {M S} {A : Threshold.Adversary (onBytes T K G) α} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A)
    (hb : v.Back Threshold.Move.isOracle A) (hA : Paced A M S) : (v.under (· + 1) (4 * M)).Bounds Threshold.Move.isOracle ((relay T K G α).run A) ∧
      (v.under (· + 1) (4 * M)).Back Threshold.Move.isOracle ((relay T K G α).run A) :=
  have e : Nonempty (relay T K G α).σ := ⟨(fun _ => [], fun _ => [])⟩
  ⟨(tools.passes _ _ _ _ _ _ _ _ (relay T K G α) _ _ _ (r G T K α).2.1).1 e A v _ ((r G T K α).2.2 0 M S A hA).1 hv,
    Hop.back.1 _ _ _ _ _ _ _ _ (relay T K G α) _ _ _ A v _ (r G T K α).2.1 e ((r G T K α).2.2 0 M S A hA).1 hb⟩
theorem unforgeable_of (t : ToProcess) (r : Relays) (u : RealKem.Unforgeable) : Unforgeable := fun G T K n M S A s f c p => by
  intro _ _ _
  have k := (r G T K _).2.2 n M S A p
  exact ((t G T K f.1.1).1 A).trans (add_le_add (u G K (T.wire K) _ _ S _ s f (k.2.2 c) k.2.1) le_rfl)
theorem here_of (t : ToProcess) (r : Relays) (u : RealKem.UnforgeableHere) : UnforgeableHere := fun G T K n M S A s f c p => by
  intro _ _ _
  have k := (r G T K _).2.2 n M S A p
  exact ((t G T K f.1.1).2.1 A).trans (add_le_add (u G K (T.wire K) _ _ S _ s f (k.2.2 c) k.2.1) le_rfl)
theorem secret_of (t : ToProcess) (r : Relays) (u : RealKem.Secret) : Secret := fun G T K n M S pre A s f c p => by
  intro _ _ _
  have k := (r G T K _).2.2 n M S A p
  exact ((t G T K f.1.1).2.2 A).trans (add_le_add (u G K (T.wire K) _ _ S pre _ s f (k.2.2 c) k.2.1) le_rfl)
theorem unforgeableBy_of (t : ToProcess) (r : Relays) (u : RealKem.UnforgeableUnder) : UnforgeableBy := fun G T K n d h M S A s f hv hb p => by
  intro m N v c B
  have g := relay_gains r hv hb p
  refine near_add ((t G T K f.1.1).1 A) (u G K (T.wire K) n d h _ _ S _ s f g.1 g.2 ((r G T K _).2.2 0 M S A p).2.1) ?_ (root_nonneg ..) (by positivity)
  exact add_nonneg (add_nonneg (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg ..)) (collide_nonneg ..)) (add_nonneg (added_nonneg ..) (kem_nonneg ..))
theorem hereBy_of (t : ToProcess) (r : Relays) (u : RealKem.UnforgeableHereUnder) : UnforgeableHereBy := fun G T K n d h M S A s f hv hb p => by
  intro m N v c B
  have g := relay_gains r hv hb p
  refine near_add ((t G T K f.1.1).2.1 A) (u G K (T.wire K) n d h _ _ S _ s f g.1 g.2 ((r G T K _).2.2 0 M S A p).2.1) ?_ (root_nonneg ..) (by positivity)
  exact add_nonneg (add_nonneg (add_nonneg (loss_nonneg fun _ => add_nonneg (nma_nonneg _) (search_nonneg ..)) (collide_nonneg ..))
    (by unfold checkError; positivity)) (add_nonneg (added_nonneg ..) (kem_nonneg ..))
theorem secretBy_of (t : ToProcess) (r : Relays) (u : RealKem.SecretUnder) : SecretBy := fun G T K n d h M S pre A s f hv hb p => by
  intro m N v c B
  have g := relay_gains r hv hb p
  refine near_add ((t G T K f.1.1).2.2 A) (u G K (T.wire K) n d h _ _ S pre _ s f g.1 g.2 ((r G T K _).2.2 0 M S A p).2.1) ?_ (root_nonneg ..) (by positivity)
  exact add_nonneg (loss_nonneg fun _ => add_nonneg (add_nonneg (nma_nonneg _) (by positivity)) (search_nonneg ..)) (add_nonneg (added_nonneg ..) (kem_nonneg ..))
theorem quantum_of (u : UnforgeableBy) : UnforgeableQuantum := fun G T K n d h M S A s f caps p =>
  u G T K n d h M S _ s f ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
theorem hereQuantum_of (u : UnforgeableHereBy) : UnforgeableHereQuantum := fun G T K n d h M S A s f caps p =>
  u G T K n d h M S _ s f ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
theorem secretQuantum_of (u : SecretBy) : SecretQuantum := fun G T K n d h M S pre A s f caps p =>
  u G T K n d h M S pre _ s f ((tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) ((Hop.back.2.1 _ _ _ _ Threshold.Move.isOracle).2 A n d h caps) p
end MoulinMajority.Sealed.OnBytes.Chosen.Making
