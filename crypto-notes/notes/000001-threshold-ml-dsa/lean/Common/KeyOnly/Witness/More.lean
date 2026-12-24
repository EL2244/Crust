import Common.KeyOnly.Witness.Echo
import Common.KeyOnly.Proof.Preimage
import Common.KeyOnly.Proof.Shared
/-! # Witnesses for the second win, for errors that depend on the key, and for further oracles -/
noncomputable section
namespace Common.KeyOnly.Witness
open Classical Function
/-- Against the signer that shows its secret, the second way wins for sure. -/
theorem preimage_wins (C : Caps) : Pr (gameEither leak C (.ask (.inr ()) fun k => .ret (([], ⟨[], 0, fun _ => false⟩), k.2))) = 1 := by
  refine (lazy_same (p := pure true) fun g => ?_).symm.trans (congrArg ENNReal.toReal (PMF.pure_apply_self true))
  refine (PMF.pure_apply_self true).trans (le_antisymm ?_ (PMF.coe_le_one ..))
  simp only [gameEither, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_call g), PMF.pure_bind, fixed_pure, pure_true]
  refine le_mean _ fun k hk => le_mean _ fun r hr => ?_
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  obtain ⟨a, -, h⟩ := (PMF.mem_support_bind_iff ..).1 hk
  obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact (ind_pos ⟨trivial, .inr ⟨(Stock.key_short hs).1, (Stock.key_short hs).2, rfl⟩⟩).ge
/-- An error of 1 on the keys outside a set is allowed, at the mass of those keys. -/
theorem cut_keys (key : PMF Key) (P : Key → Prop) :
    Varying.Ok ⟨1, 1, fun k => if P k then 0 else 1, (key.toOuterMeasure {k | ¬ P k}).toReal⟩ key := by
  refine ⟨⟨one_pos, one_pos, le_rfl, ENNReal.toReal_nonneg⟩, fun k => by dsimp only; split_ifs <;> norm_num, le_of_eq ?_⟩
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..)), ← mean_ind]
  exact mean_congr _ fun k _ => by by_cases h : P k <;> simp [h, ind]
/-- A signer that calls no further oracle is a case of `Shared`, so the witness for `Ordinary` serves there too. -/
def plainly {Z : Type} (V : Z → Type) (F : Signer) : Shared V := { F with
  step := fun k x s => (F.step k x s).via fun y => call (R := Two Ask.Ans V) (.inl y)
  sim := fun k x s => (F.sim k x s).via fun y => call (R := Two (fun _ => Out) V) (.inl y) }
theorem plainly_at {Z : Type} (V : Z → Type) (F : Signer) (g) : (plainly V F).at g = F := by
  have e {Q α : Type} {R : Q → Type} (p : Prog Q R α) : fix g (p.via fun y => call (R := Two R V) (.inl y)) = p := by
    induction p with
    | ret a => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext ih)
  cases F; simp only [Shared.at, plainly, e]
end Common.KeyOnly.Witness
