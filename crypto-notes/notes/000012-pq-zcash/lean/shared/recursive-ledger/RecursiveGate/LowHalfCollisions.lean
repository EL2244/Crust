import RecursiveGate.Ends
/-! The step's event together with: no two well-formed calls of the log have one low half. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum TowerProofs.Rows.instDecidableEqD TowerProofs.Rows.instDecidableEqIn TowerProofs.Rows.instDecidableEqOut Option.instDecidableEq
namespace RecursiveGate
open TowerProofs Rows
open TowerProofs.BlakeCipher (ρ rho1 card_O)
-- In this upper bound, 2^-152 per query is the probability that a backward query returns a well-formed input, which has 152 fixed bits (wf_density). The proof counts that as a failure.
theorem CipherLift.col_rare (Q : ℕ) : bun.ideal.Rare (fun D => sig.Col (· ∈ D)) ∅ Q (ρ * (Q / 2 ^ 152 + 2 * Q ^ 2 / 2 ^ 256)) := Ideal.rare _ (fun _ => id) fun A a => by
  have r1 := zero_le_one.trans rho1
  rcases le_total Q (2 ^ 131) with q | q; swap
  · have : (2 ^ 131 : ℝ) ≤ Q := by exact_mod_cast q
    exact (div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card fun _ m => (mf.1 m).1)) (by positivity)).trans (one_le_mul_of_one_le_of_one_le rho1 (le_add_of_nonneg_of_le (by positivity) (le_trans (by norm_num) (show (2 : ℝ) * (2 ^ 131) ^ 2 / 2 ^ 256 ≤ _ by gcongr))))
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r1
  have st := bun.step (R := fun D => sig.Col (· ∈ D)) (u := 1 / 2 ^ 152) (v := 4 / 2 ^ 256) (by positivity) (by positivity) ro.1 rp.1 rp.2 (fun D z h => by
      have a : (#(sig.L1 D z) : ℝ) ≤ 3 + 4 * #D := by exact_mod_cast Sig.L1_card wt.hw wt.h0 D z
      exact (Nat.cast_le.2 (card_le_card fun c m => mf.2 ⟨mem_univ _, by_contra fun g => h (Sig.col_insert (n := (z, c)) g (mf.1 m).2)⟩)).trans ((Sig.hit_card wt.hp z (sig.L1 D z)).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))) fun D k y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun x m => mf.2 ⟨mem_univ _, ?_⟩)) (RecursiveVerifier.Tag.Lay.wf_density.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : RecursiveVerifier.Tag.Wf (bun.own (k, x)).1.ct := by_contra fun g => n (Sig.col_insert (fun u => by
        simp only [Sig.L1, Sig.forb, if_neg g, Option.elim_some, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Option.some.inj b); cases u) b)
      unfold bun own at this; dsimp only at this; split at this <;> exact this
  exact (bun.ideal.bound (by positivity) (by positivity) st (by simp [Sig.Col]) (by simpa using q) A a).trans (le_of_eq (by simp; ring))
/-- One ideal cipher, both ways, any Q -/
theorem Gt.goodC {g : Gt} (t : g.ok = true) (Q : ℕ) : CipherLift.bun.ideal.Rare (fun D => ¬ (g.Good D ∧ ¬ CipherLift.sig.Col (· ∈ D))) ∅ Q (ρ * (Q / 2 ^ 131 + Q / 2 ^ 152 + (2055 + 33 * g.R.ids.toFinset.card) * Q ^ 2 / 2 ^ 256)) := fun β A q =>
  (CipherLift.Rare.imp (fun _ h => (not_and_or.1 h).imp_right not_not.1) (CipherLift.Rare.or (Gt.good t Q) (CipherLift.col_rare Q)) β A q).trans_eq (by ring)
#print axioms Gt.goodC
end RecursiveGate
