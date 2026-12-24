import OutsideTables.Proof.Sampled.Below
import MoulinTables.Proof.KeyValues
import MoulinTables.Proof.Sampled.Chains

/-! # The joined bound on messages -/
noncomputable section
namespace OutsideTables.Sampled
open Common Common.KeyOnly Function Classical Wire
open MoulinCores (Costs costs_iff)
open MoulinCores.Joined (Below aside_sample)
open MoulinTables (KeyShown maskedKey feigning Under drawn roundings)
open MoulinTables.Sampled
open Finset hiding image
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ)

def ending (key : Key) (r : (Bytes × Sig) × Book p) : P Prop :=
  accepts call 55 key.pub.pk r.1.1 r.1.2 >>= fun b => pure (b ∧ r.2.key ≠ none ∧ r.1.1 ∉ r.2.signed)
theorem aside_ending (key : Key) (c : Run R ((Bytes × Sig) × Both R)) :
    (aside Table.law c >>= fun r => ending key (r.1, r.2.1.book)) = aside Table.law ((fun r => (r.1, r.2.1.book)) <$> c) >>= ending key := by
  simp only [aside, serve_map, bind_map_left]
theorem game_eq (A : Player R (Bytes × Sig)) : Wire.game C C' Cs cap A = sample (ideal Stock.key) >>= fun key =>
    aside Table.law ((fun r => (r.1, r.2.1.book)) <$> A.serve (hostOf (move C C' Cs cap key)) ({}, {})) >>= ending key := by
  rw [Wire.game]
  refine congrArg _ (funext fun key => Eq.trans ?_ (aside_ending key _))
  refine congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) rfl
  rintro (x | x) s <;> rfl
theorem shown_eq (ν) (A : KeyShown → Player R (Bytes × Sig)) : gameShown ν C C' Cs cap A = sample (ideal Stock.key) >>= fun key =>
    sample (maskedKey key.2) >>= fun w =>
      aside Table.law ((fun r => (r.1, r.2.1.book)) <$> (A w).serve (hostOf (moveWith ν C C' Cs cap key)) ({}, {})) >>= ending key := by
  rw [gameShown]
  refine congrArg _ (funext fun key => congrArg _ (funext fun w => Eq.trans ?_ (aside_ending key _)))
  refine congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g (A w) _)) (funext₂ ?_)) rfl
  rintro (x | x) s <;> rfl
theorem calls_moving (μ) {A : Player R α} {o : Bytes ⊕ Move R → Bool} (ho : ∀ a b ν ν', o (.inr (.hand a b ν)) = o (.inr (.hand a b ν'))) {n}
    (h : Law.Calls o A n) : Law.Calls o (moving μ A) n := by
  rw [moving_eq]
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | x
  · exact Costs.call le_rfl
  · cases x with
    | hand a b ν => exact fun _ _ => Costs.call (by rw [ho])
    | _ => exact Costs.call le_rfl
theorem ratio {sampler μ F} (A : KeyShown → Player R (Bytes × Sig)) (under : Under 17 p.dev sampler μ F) :
    Pr (gameShown sampler C C' Cs cap A) ≤ 1.0018 * F ^ (cap * p.M) * Pr (Wire.game C C' Cs cap (moving μ (feigning A))) := by
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (Under.one_le under))
  refine Below.pr (by positivity) ?_
  rw [shown_eq, game_eq, ← factor_eq F0, moving_eq, via_feigning]
  simp only [serve_feigning, _root_.map_bind, aside_sample, LawfulMonad.bind_assoc, ← moving_eq]
  exact below_shown MoulinTables.keyRatio fun key w => (((below C C' Cs cap key under (A w)).serve _ _).map _).left _

theorem _root_.OutsideTables.Wire.shown : Shown := by
  refine fun p R C C' Cs cap => ⟨fun _ _ _ A under => ratio C C' Cs cap A under, fun key x s z => ?_⟩
  obtain ⟨W, V⟩ := s
  cases x with
  | hand a b ν => simp only [with_hand, move_hand, noise_eq, z a b ν rfl, Pi.zero_apply]
  | _ => rfl
theorem _root_.OutsideTables.Wire.joinedNumbers (wire : UnforgeableOnMessages) : JoinedNumbers := by
  intro p R d C C' Cs cap A h g m u ε ε' a fine fit dev hQ calls
  have k {o : Bytes ⊕ Move R → Bool} {n} (ho : ∀ a b ν ν', o (.inr (.hand a b ν)) = o (.inr (.hand a b ν'))) (e : ∀ w, Law.Calls o (A w) n) :=
    calls_moving (roundings 17) ho (calls_feigning e)
  have c : (moving (roundings 17) (feigning A)).Calls h g m u := ⟨k (fun _ _ _ _ => rfl) fun w => (calls w).1, k (fun _ _ _ _ => rfl) fun w => (calls w).2.1,
    k (fun _ _ _ _ => rfl) fun w => (calls w).2.2.1, k (fun _ _ _ _ => rfl) fun w => (calls w).2.2.2⟩
  have wide : 3 ≤ p.dev.1 ∧ 3 ≤ p.dev.2 := devs_ge fine.ok.base
  have under : Under 17 p.dev (drawn 17 d) (roundings 17) _ := dev ▸ MoulinTables.chainNoise .three d fit (dev ▸ wide.1) (dev ▸ wide.2)
  exact ⟨c, join_le hQ (ratio C C' Cs cap A under) ENNReal.toReal_nonneg (wire p R C C' Cs cap _ h g m u ε ε' a fine hQ c).2⟩

end OutsideTables.Sampled
