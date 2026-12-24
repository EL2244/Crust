import TCB.Left
import Proof.Top.BigAgree
/-! # `Run` is `Ev` with one more result, which the run determines -/
namespace PQ
open NistP.Edge

variable {P : Program} {X X' : Outside} {Λ Λ' : Leak}

theorem Run.ev {t v m e w n l r} (h : Run P X Λ t v m e w n l r) : Ev P X Λ t v m e w n l := by
  induction h with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | consJump _ a => exact .consJump a
  | op o _ q a => exact .op o a q
  | opJump o _ a => exact .opJump o a
  | seq _ _ a b => exact .seq a b
  | ite _ t _ a b => exact .ite a t b
  | scope _ x _ a b => exact .scope a x b
  | jump c _ a => exact .jump c a
  | leave _ j e a => exact .leave a j e
  | leaveNext _ g _ e a b => exact .leaveNext a g b e
  | again _ g _ _ a b c => exact .again a g b c
  | call _ k _ u _ a b c => exact .call a k b u c
  | callJump _ _ a b => exact .callJump a b
  | outside f x => exact .outside f x
  | inside f p q _ e a => exact .inside f p q a e

theorem Ev.run {t v m e w n l} (h : Ev P X Λ t v m e w n l) : ∃ r, Run P X Λ t v m e w n l r := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .cons a b⟩
  | consJump _ a => exact let ⟨_, a⟩ := a; ⟨_, .consJump a⟩
  | op o _ q a => exact let ⟨_, a⟩ := a; ⟨_, .op o a q⟩
  | opJump o _ a => exact let ⟨_, a⟩ := a; ⟨_, .opJump o a⟩
  | seq _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .seq a b⟩
  | ite _ t _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .ite a t b⟩
  | scope _ x _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .scope a x b⟩
  | jump c _ a => exact let ⟨_, a⟩ := a; ⟨_, .jump c a⟩
  | leave _ j e a => exact let ⟨_, a⟩ := a; ⟨_, .leave a j e⟩
  | leaveNext _ g _ e a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .leaveNext a g b e⟩
  | again _ g _ _ a b c => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; let ⟨_, c⟩ := c; ⟨_, .again a g b c⟩
  | call _ k _ u _ a b c => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; let ⟨_, c⟩ := c; ⟨_, .call a k b u c⟩
  | callJump _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .callJump a b⟩
  | outside f x => exact ⟨_, .outside f x⟩
  | inside f p q _ e a => exact let ⟨_, a⟩ := a; ⟨_, .inside f p q a e⟩

/-- Only the trace depends on what external functions leak, and nothing on calls that are not made. -/
theorem Run.mono (k : ∀ f a m y, X f a m = some y → X' f a m = some y) {t v m e w n l r} (h : Run P X Λ t v m e w n l r) :
    ∃ l', Run P X' Λ' t v m e w n l' r := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .cons a b⟩
  | consJump _ a => exact let ⟨_, a⟩ := a; ⟨_, .consJump a⟩
  | op o _ q a => exact let ⟨_, a⟩ := a; ⟨_, .op o a q⟩
  | opJump o _ a => exact let ⟨_, a⟩ := a; ⟨_, .opJump o a⟩
  | seq _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .seq a b⟩
  | ite _ t _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .ite a t b⟩
  | scope _ x _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .scope a x b⟩
  | jump c _ a => exact let ⟨_, a⟩ := a; ⟨_, .jump c a⟩
  | leave _ j e a => exact let ⟨_, a⟩ := a; ⟨_, .leave a j e⟩
  | leaveNext _ g _ e a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .leaveNext a g b e⟩
  | again _ g _ _ a b c => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; let ⟨_, c⟩ := c; ⟨_, .again a g b c⟩
  | call _ k _ u _ a b c => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; let ⟨_, c⟩ := c; ⟨_, .call a k b u c⟩
  | callJump _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, .callJump a b⟩
  | outside f x => exact ⟨_, .outside f (k _ _ _ _ x)⟩
  | inside f p q _ e a => exact let ⟨_, a⟩ := a; ⟨_, .inside f p q a e⟩

theorem Run.det {t v m e v1 m1 l r} (h : Run P X Λ t v m e v1 m1 l r) :
    ∀ {e' v2 m2 l' r'}, Run P X Λ t v m e' v2 m2 l' r' → e = e' ∧ v1 = v2 ∧ m1 = m2 ∧ l = l' ∧ r = r' := by
  induction h with
  | nil => intro _ _ _ _ _ k; cases k; simp
  | cons _ _ i1 i2 => intro _ _ _ _ _ k; cases k with
    | cons a b => obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases e; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | consJump a => cases (i1 a).1
  | consJump _ i1 => intro _ _ _ _ _ k; cases k with
    | cons a b => cases (i1 a).1
    | consJump a => exact i1 a
  | op ho _ ha i1 => intro _ _ _ _ _ k; cases k with
    | op ho' a ha' =>
      cases ho.symm.trans ho'; obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases e; cases ha.symm.trans ha'; simp
    | opJump ho' a => cases ho.symm.trans ho'; cases (i1 a).1
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
    | _ => cases ho
  | opJump ho _ i1 => intro _ _ _ _ _ k; cases k with
    | op ho' a ha' => cases ho.symm.trans ho'; cases (i1 a).1
    | opJump ho' a => cases ho.symm.trans ho'; exact i1 a
    | jump c => rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
    | _ => cases ho
  | seq _ _ i1 i2 => intro _ _ _ _ _ k; cases k with
    | seq a b => obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | ite _ ht _ i1 i2 => intro _ _ _ _ _ k; cases k with
    | ite a ht' b =>
      obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases e; cases ht.symm.trans ht'; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | scope _ _ _ i1 i2 => intro _ _ _ _ _ k; cases k with
    | scope a _ b => obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases e; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i2 b; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | jump c _ i1 =>
    intro _ _ _ _ _ k
    rcases c with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases k with
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; exact i1 a
    | _ => first | cases (i1 ‹_›).1 | (rename_i a _; cases (i1 a).1) | (rename_i a _ _; cases (i1 a).1) | (rename_i a _ _ _ _; cases (i1 a).1)
  | leave _ hj he i1 => intro _ _ _ _ _ k; cases k with
    | leave a _ he' => obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases e; cases he.symm.trans he'; simp
    | leaveNext a go | again a go => obtain ⟨rfl, -⟩ := i1 a; rcases go with go | go <;> cases go; cases hj rfl
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | leaveNext _ go _ he i1 i2 => intro _ _ _ _ _ k; cases k with
    | leave a hj => obtain ⟨rfl, -⟩ := i1 a; rcases go with go | go <;> cases go; cases hj rfl
    | leaveNext a _ b he' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i2 b; cases he.symm.trans he'; simp
    | again a _ b => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, -⟩ := i2 b; cases he
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | again _ go _ _ i1 i2 i3 => intro _ _ _ _ _ k; cases k with
    | leave a hj => obtain ⟨rfl, -⟩ := i1 a; rcases go with go | go <;> cases go; cases hj rfl
    | leaveNext a _ b he' => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨rfl, -⟩ := i2 b; cases he'
    | again a _ b d =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨-, rfl, rfl, rfl, rfl⟩ := i2 b; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i3 d; simp
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | call _ ha _ _ _ i1 i2 i3 => intro _ _ _ _ _ k; cases k with
    | call a ha' b _ d =>
      obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases e
      obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i2 b; cases e; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i3 d; simp
    | callJump a b => obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases (i2 b).1
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | callJump _ _ i1 i2 => intro _ _ _ _ _ k; cases k with
    | call a ha' b _ d => obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; cases (i2 b).1
    | callJump a b =>
      obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i1 a; obtain ⟨e, rfl, rfl, rfl, rfl⟩ := i2 b; simp [e]
    | op ho | opJump ho => cases ho
    | jump c a => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c; cases (i1 a).1
  | outside hf hx => intro _ _ _ _ _ k; cases k with
    | outside _ hx' => cases hx.symm.trans hx'; simp
    | inside hf' => cases hf.symm.trans hf'
  | inside hf _ _ _ hv i1 => intro _ _ _ _ _ k; cases k with
    | outside hf' => cases hf.symm.trans hf'
    | inside hf' _ _ a hv' => cases hf.symm.trans hf'; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := i1 a; cases hv.symm.trans hv'; simp

end PQ
