import LedgerRules.ChangeFoldIdeal
import LedgerRules.PrivacyLeakShape
/-! Events of X read back from events of X*. -/
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own LedgerRules.Priv.TallyMatch
theorem unfold_ev {P y e a} (h : foldE P y e = a) : match (generalizing := false) a with
    | .agg .. | .send .. | .offer .. | .prove .. | .reveal (.pk _) | .reveal (.note (.got _)) | .credit _ (.got _) .. => e = a
    | .block b par ep vs _ hon ok => ∃ fs, e = .block b par ep vs fs hon ok
    | .deliver c _ t => ∃ n, e = .deliver c n t
    | .reveal (.note (.out r i)) => ∃ j, e = .reveal (.note (.out r j)) ∧ i = rn P y r j
    | .ask s c t _ pol l ok => ∃ n, e = .ask s c t n pol l ok
    | .plan r .. => ∃ a b c d f g i j k l m n o, e = .plan r a b c d f g i j k l m n o
    | .join r .. => ∃ a b c d, e = .join r a b c d
    | _ => True := by
  subst h
  cases e with
  | credit _ n => cases n <;> first | rfl | trivial
  | reveal z => cases z with
    | note n => cases n <;> first | rfl | trivial | exact ⟨_, rfl, rfl⟩
    | _ => first | rfl | trivial
  | plan => exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  | join => exact ⟨_, _, _, _, rfl⟩
  | _ => first | rfl | trivial | exact ⟨_, rfl⟩
theorem quiet_fold {P y C e} (h : Quiet C (foldE P y e)) : Quiet C e := by
  cases e with
  | credit _ n => cases n <;> exact h
  | reveal z => cases z with | note n => cases n <;> exact h | _ => exact h
  | _ => exact h
inductive EvM (π : Nat → Nat → Prop) (C : List Role) (x x' : List Ev) (ρ ρ' : Nat → Nat → Nat) : Ev → Ev → Prop
  | quiet {e e'} : Quiet C e → Quiet C e' → EvM π C x x' ρ ρ' e e'
  | send {v to v' to'} : to.any C.contains = true → to'.any C.contains = true → to.filter C.contains = to'.filter C.contains →
      DM π (shPack x v) (shPack x' v') → EvM π C x x' ρ ρ' (.send v to) (.send v' to')
  | mine {b par e vs fs ok b' e' vs' fs' ok'} : DM π (.list (vs.map (shPack x))) (.list (vs'.map (shPack x'))) →
      EvM π C x x' ρ ρ' (.block b par e vs fs true ok) (.block b' par e' vs' fs' true ok')
  | forge {b par e vs fs ok b' par' e' vs' fs' ok'} : EvM π C x x' ρ ρ' (.block b par e vs fs false ok) (.block b' par' e' vs' fs' false ok')
  | credit {a i t ok a' t' ok'} : EvM π C x x' ρ ρ' (.credit a (.got i) t ok) (.credit a' (.got i) t' ok')
  | offer {v l v' l'} : π (3 * v + 2) (3 * v' + 2) → EvM π C x x' ρ ρ' (.offer v l) (.offer v' l')
  | deliver {a n t a' n' t'} : EvM π C x x' ρ ρ' (.deliver a n t) (.deliver a' n' t')
  | pk {a a'} : π (keyN a) (keyN a') → EvM π C x x' ρ ρ' (.reveal (.pk a)) (.reveal (.pk a'))
  | got {i} : EvM π C x x' ρ ρ' (.reveal (.note (.got i))) (.reveal (.note (.got i)))
  | out {r i r' i'} : π (3 * r) (3 * r') → DM π (shOut x r (ρ r i)) (shOut x' r' (ρ' r' i')) →
      EvM π C x x' ρ ρ' (.reveal (.note (.out r i))) (.reveal (.note (.out r' i')))
  | ask {s a t n pol to ok s' a' t' n' pol' to' ok'} : to.any C.contains = true → to'.any C.contains = true →
      to.filter C.contains = to'.filter C.contains → pol.lo = pol'.lo → pol.hi = pol'.hi →
      EvM π C x x' ρ ρ' (.ask s a t n pol to ok) (.ask s' a' t' n' pol' to' ok')
  | agg {v a t op l ok v' a' t' l' ok'} : π (3 * v + 2) (3 * v' + 2) → (∀ d, op = .lift d → t = t') →
      DM π (.list (l.map (shPack x))) (.list (l'.map (shPack x'))) → EvM π C x x' ρ ρ' (.agg v a t op l ok) (.agg v' a' t' op l' ok')
theorem evM_of {π P C x x' y y' e e'} (h : DM π (shEnt C x (foldE P y e)) (shEnt C x' (foldE P y' e'))) : EvM π C x x' (rn P y) (rn P y') e e' := by
  have m := Criterion.evM_of h
  generalize u : foldE P y e = a, u' : foldE P y' e' = a' at m
  have v := unfold_ev u; have v' := unfold_ev u'
  cases m with
  | quiet s t => exact .quiet (quiet_fold (u ▸ s)) (quiet_fold (u' ▸ t))
  | send a b c d => cases v; cases v'; exact .send a b c d
  | mine a => obtain ⟨_, rfl⟩ := v; obtain ⟨_, rfl⟩ := v'; exact .mine a
  | forge => obtain ⟨_, rfl⟩ := v; obtain ⟨_, rfl⟩ := v'; exact .forge
  | credit => cases v; cases v'; exact .credit
  | offer a => cases v; cases v'; exact .offer a
  | deliver => obtain ⟨_, rfl⟩ := v; obtain ⟨_, rfl⟩ := v'; exact .deliver
  | pk a => cases v; cases v'; exact .pk a
  | agg a b c => cases v; cases v'; exact .agg a b c
  | got => cases v; cases v'; exact .got
  | out a b => obtain ⟨_, rfl, rfl⟩ := v; obtain ⟨_, rfl, rfl⟩ := v'; exact .out a b
  | ask a b c d f => obtain ⟨_, rfl⟩ := v; obtain ⟨_, rfl⟩ := v'; exact .ask a b c d f
end LedgerRules.Criterion.PlanWorlds.ReadBack
