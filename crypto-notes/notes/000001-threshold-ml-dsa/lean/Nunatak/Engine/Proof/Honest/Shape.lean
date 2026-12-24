import Nunatak.Engine.Proof.Honest.Run
import Nunatak.Engine.Proof.Honest.Replay
/-! # A signer's next body and its checks, by shape and by value -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Inputs
variable {F : Field₂} {M : EtaMac} (I : Inputs F M) (P : Part F M) (st : RunState F M)

/-- What the MAC of signer `i`'s end on the body `b` reads, after the bodies `mine` and `theirs` of the run with inputs `I`. -/
def endIn (i : Signer) (gs : Fin 6 → B64) (mine theirs : List (Body F)) (b : Body F) : MacIn F M :=
  .fin i ((I.transcript gs mine theirs).1, (I.transcript gs mine theirs).2 ++ [b])
/-- The call of the MAC of signer `i`'s end. -/
def endCall (i : Signer) (gs : Fin 6 → B64) (mine theirs : List (Body F)) (b : Body F) : Ask F M B32 :=
  ask' (.mac (I.seedC I.sid).exchangeMac (endIn I i gs mine theirs b))
/-- The state on which a signer forms the level of its next body: its halves of that body count as sent. -/
def withHalves : RunState F M := { st with mine := st.mine ++ [⟨none, I.nextHalves P st, none, none, none⟩] }
/-- The place of the next level. -/
def levelPlace : Fin 5 := ⟨levelsOut st % 5, Nat.mod_lt _ (by norm_num)⟩

theorem nextBody_eq : I.nextBody P st = (do
    let gs ← I.digests P
    let first ← (if st.mine = [] then some <$> I.firstPart P st else pure none)
    let level ← (if sendsLevel st then some <$> I.myLevel P (withHalves I P st) (levelPlace st) else pure none)
    let b : Body F := ⟨first, I.nextHalves P st, (nextShape I.total st).coin.map fun _ => I.nextCoin P st, level, none⟩
    if sendsEnd st then (fun t : B32 => { b with fin := some t }) <$> endCall I I.me gs st.mine st.theirs b
    else pure b) := by
  unfold nextBody
  refine congrArg _ (funext fun gs => ?_)
  refine congrArg _ (funext fun first => ?_)
  have hc : (if (halvesOf st false).length = I.total ∧ (halvesOf st true).length + (nextOpenings I.total st).length = I.total ∧
      coinsOut st < 5 ∧ (coinsOut st = 0 ∨ coinsOut st ≤ (levelsIn st).length) then some (I.nextCoin P st) else none) =
      (nextShape I.total st).coin.map fun _ => I.nextCoin P st := by
    by_cases h : sendsCoin I.total st
    · simp only [nextShape, if_pos h]; exact if_pos h
    · simp only [nextShape, if_neg h]; exact if_neg h
  by_cases hl : sendsLevel st
  · have hl' : levelsOut st < 5 ∧ levelsOut st + 1 ≤ (coinsIn st).length := hl
    simp only [if_pos hl, if_pos hl', bind_map_left]
    refine congrArg _ (funext fun lv => ?_)
    rw [← hc]
    have : sendsEnd st ↔ ¬ (st.mine.filterMap (·.fin)).length > 0 ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧
      levelsOut st + (if (some lv).isSome then 1 else 0) = 5 := by simp [sendsEnd, hl]
    by_cases he : sendsEnd st
    · rw [if_pos he, if_pos (this.1 he)]; rfl
    · rw [if_neg he, if_neg (mt this.2 he)]; rfl
  · have hl' : ¬ (levelsOut st < 5 ∧ levelsOut st + 1 ≤ (coinsIn st).length) := hl
    simp only [if_neg hl, if_neg hl', pure_bind]
    rw [← hc]
    have : sendsEnd st ↔ ¬ (st.mine.filterMap (·.fin)).length > 0 ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧
      levelsOut st + (if (none : Option (LevelVals F)).isSome then 1 else 0) = 5 := by simp [sendsEnd, hl]
    by_cases he : sendsEnd st
    · rw [if_pos he, if_pos (this.1 he)]; rfl
    · rw [if_neg he, if_neg (mt this.2 he)]; rfl

theorem accepts_eq (b : Body F) : I.accepts P st b = (do
    let gs ← I.digests P
    let first ← I.firstPart P st
    let pass ← (if b.level.isSome ∧ (levelsIn st).length = 4 then I.otherPasses P st (levelsIn st ++ [b.level.getD 0])
      else pure True)
    let fin ← (match b.fin with
      | none => pure True
      | some t => (fun t' : B32 => t = t') <$> endCall I I.other gs st.mine st.theirs { b with fin := none })
    pure (shapeOk I.total st b ∧ I.firstOk first b ∧ I.coinOk st b ∧ pass ∧ fin)) := by
  unfold Inputs.accepts
  refine congrArg _ (funext fun gs => ?_)
  refine congrArg _ (funext fun first => ?_)
  obtain ⟨bf, bh, bc, bl, be⟩ := b
  rcases bl with _ | lv <;> rcases be with _ | t
  all_goals simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_and, true_and, if_false, pure_bind,
    bind_assoc, bind_map_left, Option.getD_some]
  all_goals repeat (first | refine congrArg (_ >>= ·) (funext fun _ => ?_) | refine congrArg (pure : Prop → Ask F M Prop) (propext ?_))
  all_goals rcases bf with _ | ⟨pt, pair⟩ <;> rcases bc with _ | ⟨x, tag⟩
  all_goals simp only [shapeOk, firstOk, coinOk, Option.isSome_none, Option.isSome_some, Option.mem_def, reduceCtorEq,
    Option.some.injEq, forall_eq', Bool.false_eq_true, false_imp_iff, implies_true, true_imp_iff]
  all_goals by_cases hk : (coinsIn st).length = 0 <;> simp [hk] <;> tauto
end Nunatak.Engine.Honest
