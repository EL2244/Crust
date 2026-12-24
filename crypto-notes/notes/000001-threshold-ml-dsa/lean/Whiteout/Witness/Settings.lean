import Whiteout.Proof.Steer
import Whiteout.Proof.Table
/-! # The premises can be met, and the game is not empty -/
noncomputable section
namespace Whiteout.Witness
open Common Classical Finset

/-- 67 of 100 parties with 66 corrupt, at the widest set and its full budget. -/
def large : Setting 100 := ⟨wide, 67, 66, 5900000, univ.filter (·.val < 66)⟩
theorem large_valid : large.Valid := ⟨by simp [large], by decide, by decide, by decide, by decide, by decide⟩
/-- 2 of 3 parties at the small budget. -/
def small : Setting 3 := ⟨frugal, 2, 1, 270000, {0}⟩
theorem small_valid : small.Valid := ⟨by simp [small], by decide, by decide, by decide, by decide, by decide⟩

/-- A challenge that passes the filter. -/
def spread : Fin 256 → ℤ := fun k =>
  if (28951556124781656642320862448235810424856252253034986857176976505862436683776 : ℕ).testBit k.val then 1
  else if (904680917983444882157684064032742488464552505414263864179829278379308220416 : ℕ).testBit k.val then -1 else 0
set_option linter.constructorNameAsVariable false in
theorem spread_mem : spread ∈ Ball := by
  rw [Ball, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun k => ?_, by convert (by decide +kernel : #{k : Fin 256 | spread k ≠ 0} = 49)⟩
  unfold spread; split_ifs <;> simp
set_option maxRecDepth 100000 in
theorem spread_passes : ∀ j, spectrum spread j ≤ 2 ^ 8 * 392 := by
  unfold spectrum
  simp only [fun m => cosines (m % 512) (Nat.mod_lt _ (by norm_num))]
  decide +kernel
/-- A rule with this one challenge. -/
def rule (N : ℕ) (A : Mat) : Rule N := steered A (fun _ => spread) (fun _ _ => 0) (fun _ _ => 0)
  fun _ _ _ => ⟨0, 0, Fin.castLEEmb (by norm_num), fun _ => true, fun _ _ => 0⟩
attribute [local irreducible] Ball in
theorem rule_valid (N : ℕ) (A : Mat) : (rule N A).Valid := steering N A _ _ _ _ fun _ => spread_mem
/-- Under it steering always picks, so honest parties do respond. -/
theorem picks {N : ℕ} (S : Setting N) (A E s o) : challenge S (rule N A) E s o = some spread := by
  unfold challenge rule steered Tuning.best
  simp only [spread_passes, implies_true, decide_true, List.filter_true]
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
    (show (List.finRange 256).argmin (fun _ => (0 : ℤ)) ≠ none by rw [Ne, List.argmin_eq_none]; decide)
  rw [hj]; rfl

/-- A fresh ledger has room for a session of 67 signers, so honest parties do open their commitments. -/
theorem room (s : Session 100) (hk : s.cls.val = 67) (hm : #s.signers = 67) : large.Room (fun _ => .none) s := fun j => by
  simp only [Setting.charge, sum_const_zero, hk, hm]
  decide +kernel
/-- With no budget the same party refuses. -/
theorem no_room (s : Session 100) (hk : s.cls.val = 67) (hm : #s.signers = 67) :
    ¬ Setting.Room { large with budget := 0 } (fun _ => .none) s := fun h => by
  have := h 0
  simp only [Setting.charge, sum_const_zero, hk, hm] at this
  revert this
  decide +kernel

/-- A control: it asks the verifier's query once, and outputs the answer as `c~` with `z = 0`. -/
def forger {N : ℕ} (A : Mat) (R : Rule N) : Adversary N where
  next t _ _ := .hashH (0, recomputed A R t (0, 0, fun _ => false))
  out _ _ log := match log with
    | (_, .digest x) :: _ => (0, x, 0, fun _ => false)
    | _ => (0, 0, 0, fun _ => false)
/-- Where the challenge does not depend on the hash, it always wins. So the game can be won, and safety needs a `ball` with
many values. -/
theorem forger_wins {N : ℕ} (S : Setting N) :
    forgery S (PMF.pure ()) (fun _ => rule N) (fun _ A => forger A (rule N A)) 1 = 1 := by
  have key (A E) : (play S A (rule N A) E (forger A (rule N A)) 1 >>= fun x =>
      (pure (Wins A (rule N A) E x.log ((forger A (rule N A)).out E.t (seen S E) x.log)) : PMF Prop)) = pure True := by
    simp only [play, answer, forger, pure_bind]
    congr 1
    refine eq_true ⟨?_, rfl, fun i s o hm => by simp at hm⟩
    show size (centred (0 : Vec 5 Fq)) < _
    rw [show centred (0 : Vec 5 Fq) = 0 from funext fun _ => ZMod.valMinAbs_zero _]
    exact lt_of_le_of_lt (Ladder.size_le_iff.2 fun _ => le_rfl) (by norm_num)
  have b {α : Type} (p : PMF α) : (p >>= fun _ => (pure True : PMF Prop)) = pure True := PMF.bind_const p _
  unfold forgery
  simp only [key, b]
  show ((PMF.pure True : PMF Prop) True).toReal = 1
  simp
set_option exponentiation.threshold 400 in
/-- The terms that rest on no assumption stay under `2^-119` for 157 parties and `2^128` queries. -/
theorem bound_small : bound 157 (2 ^ 128) 0 ≤ 1 / 2 ^ 119 := by norm_num [bound]
end Whiteout.Witness
