import Potluck.BlackBox.Draw
import Faest.Proof.SanityWin
/-! Almost every hash function has an admissible counter for every prefix. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

theorem search_none (ch2 : C.Ch2) (a : List C.K) (mu) (fuel ctr : Nat) (hf : ctr + fuel ≤ 2 ^ 32)
    (c : Cache C.P.M)
    (hc : ∀ j, ctr ≤ j → j < 2 ^ 32 → c.lookup ⟨.H23, C.z3' ch2 a mu (BitVec.ofNat 32 j)⟩ = none) :
    wp (C.grind' ch2 a mu fuel ctr) c (fun r => ind (r.1 = none)) = (1 - C.padm) ^ fuel := by
  induction fuel generalizing ctr c with
  | zero => simp [grind', ind_true]
  | succ fuel ih =>
    have hreg := Reg.setWidth (m := C.P.M) (n := C.P.lam) (by unfold Params.M; omega)
    rw [grind', Ctx.hash, bind_assoc', wp_bind, wp_ask_miss (hc ctr (Nat.le_refl _) (by omega))]
    rw [avg_congr (g := fun x : C.Ans =>
      (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible (x.setWidth _) = true)))]
    · rw [hreg fun y => (1 - C.padm) ^ fuel * (1 + (-1) * ind (C.admissible y = true)), avg_mul_left, avg_add,
        avg_mul_left, avg_const, Rat.pow_succ]
      unfold padm; clear hc ih; grind
    · intro x
      simp only [pure_bind']
      split
      · next h => rw [wp_pure, ind_false (by simp), ind_true h]; clear hc ih; grind
      · next h =>
        rw [ih (ctr + 1) (by omega), ind_false h]; · clear hc ih; grind
        intro j h1 h2
        rw [lookup_cons_ne, hc j (by omega) h2]
        intro e
        have e' : C.z3' ch2 a mu (BitVec.ofNat 32 j) = C.z3' ch2 a mu (BitVec.ofNat 32 ctr) := congrArg Query.inp e
        unfold z3' at e'
        have := ofNat32_inj h2 (by omega) (toBits_injective (List.append_cancel_left e'))
        omega

theorem exhaust (h : (2 ^ (14 * C.P.lam + 64) : Nat) * (1 - C.padm) ^ 2 ^ 32 ≤ 1) :
    ∃ (F : Hash C.P.M → Rat) (x : Rat), Mean F x ∧ x ≤ unit C ∧ ∀ H, ind (¬ Grindable H) ≤ F H := by
  refine ⟨_, _, Mean.lsum (fun i : C.Ch2 × Vector C.K 7 × C.Mu =>
    mean_ex (C.challenge i.1 i.2.1 i.2.2) fun r => ind (r = none)) Enum.elems, ?_, fun H => ?_⟩
  · have e (ch2 a mu) : ex (C.challenge ch2 a mu) (fun r => ind (r = none)) = (1 - C.padm) ^ 2 ^ 32 := by
      unfold ex challenge; exact search_none _ _ _ (2 ^ 32) 0 (Nat.le_refl _) [] fun _ _ _ => rfl
    generalize (1 - C.padm) ^ 2 ^ 32 = δ at h e
    simp only [e, lsum_const]
    have c : 2 ^ (14 * C.P.lam + 64) = card (C.Ch2 × Vector C.K 7 × C.Mu) * 2 ^ (2 * C.P.lam) := by
      simp only [card_prod, card_bitVec, card_vector, card_gf, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    have u : ((2 ^ (2 * C.P.lam) : Nat) : Rat) * unit C = 1 := by
      rw [← div_unit, Rat.natCast_pow, Rat.div_def]
      exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos (by decide)))
    have := Rat.mul_le_mul_of_nonneg_right h (unit_nonneg (C := C))
    rwa [c, Rat.natCast_mul, Rat.mul_assoc _ _ δ, Rat.mul_comm _ δ, Rat.mul_assoc, Rat.mul_assoc, u, Rat.mul_one, Rat.one_mul] at this
  · simp only [val_det H (any_challenge ..)]
    refine Rat.le_trans (ind_mono fun n => Classical.byContradiction fun no => n fun ch2 a mu => ?_) (ind_exists_le _ _)
    exact Option.ne_none_iff_exists'.1 fun e => no ⟨(ch2, a, mu), Enum.complete _, by dsimp only; exact e⟩

end Faest.BlackBox
