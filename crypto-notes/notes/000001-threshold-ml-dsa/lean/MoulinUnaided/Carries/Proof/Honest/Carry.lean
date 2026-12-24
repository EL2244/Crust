import MirroredPick.Proof.Carry
import MoulinUnaided.Carries.Witness.EngineRun
import MoulinUnaided.Proof.EngineWitness.Own
import MoulinUnaided.Proof.EngineWitness.Sum
/-! # The carry that the coordinator decodes is the true one -/
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open MirroredPick (rep digit carry carry_coeff)
variable {G : Setup} {D : Scene G}

theorem carry_parties (hS : D.t.old.Nonempty) {x : Party G → ℤ} {sp : ℤ} (hs : ∑ j ∈ D.t.old, x j ≡ sp [ZMOD Q])
    (small : 4 * D.T * |sp| ≤ Q) : ∑ j ∈ D.t.old, rep Q (D.offset j) (x j) =
      sp + carry D.T (∑ j ∈ D.t.old, digit D.T Q (D.offset j) (rep Q (D.offset j) (x j))) * Q := by
  let e := D.t.old.orderEmbOfFin (k := D.T) rfl
  have hT : 0 < D.T := card_pos.2 hS
  have sum (f : Party G → ℤ) : ∑ j ∈ D.t.old, f j = ∑ i, f (e i) := by
    exact (congrArg (∑ j ∈ ·, f j) (map_orderEmbOfFin_univ D.t.old (k := D.T) rfl).symm).trans (sum_map ..)
  have off (i : Fin D.T) : D.offset (e i) = MirroredPick.offset D.T Q i := by
    refine if_congr ⟨fun h => ?_, fun h j hj => ?_⟩ rfl rfl
    · have := e.le_iff_le.1 (h _ (orderEmbOfFin_mem _ _ ⟨0, hT⟩))
      exact Nat.le_zero.1 this
    · obtain ⟨k, rfl⟩ : j ∈ Set.range e := (range_orderEmbOfFin D.t.old (k := D.T) rfl).ge hj
      exact e.monotone (Fin.le_def.2 (h ▸ Nat.zero_le _))
  rw [sum] at hs
  simp only [sum, off]
  exact (carry_coeff hT (by norm_num) hs small).2.2.2
theorem term_sum (hS : D.t.old.Nonempty) (y : Party G → Fin 192 → O) {p : Fin 192} (hp : p ∈ D.pairs) {sp : O}
    (hs : Cong Q (D.J0 p + ∑ j ∈ D.t.old, y j p) sp) (small : 4 * D.T * size sp ≤ Q) : ∑ j ∈ D.t.old, D.term j (y j) p =
      sp + (Q : ℤ) • onCo (carry D.T) (∑ j ∈ D.t.old, D.digits j (D.term j (y j)) p) := ext_co fun i hi => by
  rw [add_comm, ← Sum.sum_least hS (D.J0 p), ← sum_add_distrib] at hs
  have h1 := (cong_iff _ _ _).1 hs i
  have h2 : 4 * (D.T : ℤ) * |co sp i| ≤ Q := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Nat.mul_le_mul_left _ (natAbs_le_size sp i)).trans small
  rw [co_sum] at h1
  simp only [co_add, co_smul, co_sum, Scene.digits, Scene.term, if_pos hp, co_onCo, if_pos hi] at h1 ⊢
  rw [carry_parties hS h1 h2, mul_comm]
theorem term_small {j : Party G} (hl : ∀ i ∈ D.t.old, j ≤ i) (hT : D.T = 2) {y : Fin 192 → O} {p : Fin 192} {x : O}
    (h : Cong Q (y p + D.J0 p) x) (hx : size x ≤ 2 ^ 140) : D.term j y p = x := ext_co fun i hi => by
  have h1 := (cong_iff _ _ _).1 h i
  have h2 := (natAbs_le_size x i).trans hx
  rw [Scene.term, co_onCo, if_pos hi, if_pos hl, rep, show (_ + _) % _ = _ from h1.add_right _, Scene.offset, if_pos hl, hT,
    Int.emod_eq_of_lt (by norm_num; omega) (by norm_num; omega), add_sub_cancel_right]
theorem carried_cast {j : Party G} {r : Got G} {p : Fin 192} {κ : O} (h : ∀ n : Cell, r.held p n = co κ n) (c : Cell) :
    D.carried j r (p, c) = if p.val % D.T = #{i ∈ D.t.old | i < j} then cell ((Q : ℤ) • κ) c else 0 := by
  refine if_congr .rfl (cell_congr (Cong.smul _ ((cong_iff _ _ _).2 fun i => ?_)) c) rfl
  rw [co_poly]
  by_cases hi : i < 16384
  · rw [if_pos (by simpa using hi), Nat.div_one, nth, dif_pos hi, h]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp)
  · rw [if_neg (by simpa using hi), co_eq_zero _ (not_lt.1 hi)]
theorem carried_zero {j : Party G} {r : Got G} (h : r.held = 0) (x : Fin 192 × Cell) : D.carried j r x = 0 := by
  rw [carried_cast (κ := 0) (fun n => by rw [h, co_zero]; rfl), smul_zero, cell_zero, ite_self]
theorem room_of {τ : Party G → Tape G} (hT : D.T ≤ 128) (h : ∀ j ∈ D.t.old, (τ j).Sized j) (p : Fin 192) :
    let ph (k : Fin 176) := ∑ j ∈ D.t.old, D.phase (τ j).x k
    2 ^ 20 * D.T * size (D.dot p ph ph - ∑ j ∈ D.t.old, (τ j).ow D p + ∑ j ∈ D.t.old, (τ j).pm p) ≤ Q := by
  intro ph
  have a (k) : size (ph k) ≤ 128 * (9 * 2 ^ 48) :=
    (Sum.size_sum_le_card _ fun j hj => Mine.size_phase (h j hj) k).trans (Nat.mul_le_mul_right _ hT)
  have b : size (D.dot p ph ph) ≤ _ := Sum.size_mul_small (a _) (a _)
  have c : size (∑ j ∈ D.t.old, (τ j).ow D p) ≤ _ := (Sum.size_sum_le_card _ fun j hj =>
    Sum.size_mul_small (Mine.size_phase (h j hj) _) (Mine.size_phase (h j hj) _)).trans (Nat.mul_le_mul_right _ hT)
  have d : size (∑ j ∈ D.t.old, (τ j).pm p) ≤ _ :=
    (Sum.size_sum_le_card _ fun j hj => (h j hj).pm p).trans (Nat.mul_le_mul_right _ hT)
  rw [reach_pm] at d
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) ((size_add_le _ _).trans
    (Nat.add_le_add ((size_sub_le _ _).trans (Nat.add_le_add b c)) d))).trans (by norm_num)
theorem room : Room := fun _ _ _ p hG ht h => room_of (Sum.card_old hG ht).2 (fun j hj => (rangedOf _ j _ (h j hj)).toSized) p
end MoulinUnaided.Engine.Witness
