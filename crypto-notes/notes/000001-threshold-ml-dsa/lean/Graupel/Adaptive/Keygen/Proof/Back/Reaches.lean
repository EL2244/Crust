import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Adaptive.Keys.Proof.All
open Common.Hop
/-! # The way back: the bound after the ideal key generation, with any bound on the simulated game -/
noncomputable section
namespace Graupel.Adaptive.After.Upto
open Classical Finset Function Real Common Graupel.Falls Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Adaptive.Keygen.Back (gridded)

set_option exponentiation.threshold 6000 in
/-- The static game ends in the simulated game. -/
theorem hidden_le (rel : Bool) (X) {core : ℝ} (c0 : 0 ≤ core) (h : gridded rel X ≤ core) : (hidden rel drawn).chance X ≤ rejection core := by
  rw [← one_mul core]
  cases rel
  · have e : (hidden false drawn).chance X = Game.chance (Opened.tried .hidden) X := by
      rw [hidden, if_neg nofun, drawn_move]
      exact IdealKeygen.chance_map (Two.Sign.tried caps Graupel.engine .hidden) _ _
        (fun (d : IdealKeygen.Drift) s => IdealKeygen.cutGamma s.1.s d.1) (fun d s γ => d.set γ s.1) (fun k s => (k, s.2)) X
    exact e.trans_le ((folded (n := 0) (Nat.zero_le _) c0 (Sign.chance_nonneg ..) (Opened.hop13 X) (Opened.hop14 X) (Opened.hop15 X)).1
      (h.trans (le_add_of_nonneg_right (le_max_left ..))))
  · have e : hidden true drawn = IdealKeygen.tried .hidden := by rw [hidden, if_pos rfl, drawn_move]; rfl
    rw [e]
    exact (folded (n := 0) (Nat.zero_le _) c0 (Sign.chance_nonneg ..) (IdealKeygen.hop13 X) (IdealKeygen.hop14 X)
      (IdealKeygen.hop15 X)).1 (h.trans (le_add_of_nonneg_right (le_max_left ..)))
attribute [local irreducible] Law.Calls Leaves in
set_option exponentiation.threshold 6000 in
/-- The chain below the ideal signer. -/
theorem chain_le (rel : Bool) (B : Caller ideal) (n : ℕ) (b : ∀ i, Law.Calls (fun _ => true) (B i) n) {core : ℝ} (c0 : 0 ≤ core)
    (h : gridded rel ((toStatic drawn).run (freshBlocks drawn B)) ≤ core) :
    (sign ideal rel).chance B ≤ splitFactor * (Ideal.table rel B + advGenerator rel drawn B + advLock rel drawn B +
      1.25 * (n + 2 ^ 66) / 2 ^ 256 + 1 / 2 ^ 197 + rejection core) := by
  have b1 : ∀ i, Asks (tableless drawn B i) n := calls_tableless b
  have b2 : ∀ i, Asks (freshBlocks drawn B i) n := calls_toInner b1
  have a12 := hop12 _ drawn rel _ n fun i => calls_fewer (fun _ _ => rfl) (b1 i)
  have a8 := hop8 _ drawn rel _ n fun i => calls_fewer (fun _ _ => rfl) (b2 i)
  have a9 := hop9 _ drawn rel _ n b2
  have a10 := hop10 _ drawn rel _ n b2
  have c := generator_eq (asks_blocks rel drawn (tableless drawn B))
  rw [← freshBlocks] at a12
  rw [advLock, centre_eq, advGenerator]
  exact summed (rows_drawn rel B) a12 a8 a9 a10 (hidden_le rel _ c0 h) c
theorem gridded_nonneg (rel : Bool) (X) : 0 ≤ gridded rel X := by
  unfold gridded; split_ifs <;> exact Sign.chance_nonneg ..
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {A : After.Adversary ideal F T N} {q M : ℕ}
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Proof.Whole.Costs Leaves Rare in
theorem forging_le (rel : Bool) {ε core : ℝ} (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (e0 : 0 ≤ ε) (right : Right ideal E ε)
    (b : After.Bounded F T N A q M) (below : gridded rel ((toStatic drawn).run (freshBlocks drawn (After.central F T N A))) ≤ core) :
    forging ideal F T N rel A ≤ bound (calls q M) ε (After.advCollision F T N A + calls q M / 2 ^ 256)
      (Ideal.table rel (After.central F T N A) + advGenerator rel drawn (After.central F T N A) +
        advLock rel drawn (After.central F T N A)) core := by
  have h := hops
  obtain ⟨c1, c2⟩ := h.fronted _ E F T N A q M t l l' b
  have all (i) : Law.Calls (fun _ => true) ((After.front ideal F T N).run A i) (1 * (q + 2 ^ 14 * M + 3) + 1 * (2 ^ 21 * M)) :=
    (costs_of_two (c1 i) (c2 i)).calls fun x => by split_ifs <;> rfl
  have low (i) := (central_costs h.fronted h.imitated h.paid t l l' b 1 1 1 i).calls (c := fun _ => true)
    (by rintro ((x | _) | _); exacts [Signer.le_rate x, le_rfl, le_rfl])
  have m0 := h.mirrors _ E F T N A q M t l l' b rel
  have m1 := h.keyed _ E F T N rel _ t l l' _ _ c1 c2
  have m2 := h.gates _ E F T N rel _ t l l' _ _ c1 c2
  have m3 := h.seals _ E F T N rel _ t l l' _ _ c1 c2
  have m4 := h.waits _ E F T N rel ((After.front ideal F T N).run A) t l l'
  have m5 := h.tosses _ E F T N rel _ t l l' _ all
  have m6 := h.pads _ E F T N rel ((After.front ideal F T N).run A) t l l'
  have m7 := h.joins _ E F T N rel ((After.front ideal F T N).run A) t l l'
  have m8 := h.smudged _ E T (ε + 1 / 2 ^ 193) rel ((After.imitate ideal F T N).run ((After.front ideal F T N).run A)) t (l.trans l')
    (by positivity) (h.ranged _ E T ε t (l.trans l') e0 right)
  have c0 := (gridded_nonneg ..).trans below
  have m9 := chain_le rel (After.central F T N A) _ low c0 below
  have one : forging ideal F T N rel A ≤ 1 := by
    unfold forging; split_ifs <;> exact chance_le_one ..
  refine numbers (col := After.advCollision F T N A) one ENNReal.toReal_nonneg e0 (add_nonneg (add_nonneg (ideal_nonneg ..) (abs_nonneg _))
    (sum_nonneg fun _ _ => abs_nonneg _)) c0 (Hop.chance_nonneg (sign ideal rel) (After.central F T N A))
    (Nat.cast_nonneg q) (Nat.cast_nonneg M) rfl rfl rfl rfl rfl rfl (fun _ => m9.trans_eq ?_) ?_
  · push_cast; rw [max_self]; congr 5; ring
  · beta_reduce at m4 m6 m7
    dsimp only at m0 m3
    push_cast at m1 m2 m3 m5
    unfold After.central
    linarith
end Graupel.Adaptive.After.Upto
namespace Graupel.Adaptive.Keygen.Back
open Graupel.Adaptive.After (hops premises)
open Graupel.Adaptive.After.Upto
attribute [local irreducible] bound gridded in
theorem reaches : Reaches := fun T N E F c B ε qH M core t l l' e0 ok b below => by
  have right := premises.2 E ε ok
  cases c
  · exact forging_le false t l l' e0 right b below
  · exact (hops.later _ E F T N B _).trans (forging_le true t l l' e0 right b below)
  · exact (After.Order.answered_by F T N _ B).trans (forging_le true t l l' e0 right b below)
end Graupel.Adaptive.Keygen.Back
