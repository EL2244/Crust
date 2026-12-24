import AccountVoids.VoidMachine
/-! step_mono for moves other than serve. -/
namespace LedgerRules.VoidMachine
open LedgerRules.Criterion List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {κ : List W → W → Bool} (le : ∀ K x, E.knows K x = true → κ K x = true)
include le in
theorem step_mono2 {m v} (s : ∀ a b d, m ≠ .serve a b d) (h : step E w m = some v) (a : v.ev.head?.all aggE = true) : step (kn E κ) w m = some v := by
  have g : ∀ {p q : Prop} [Decidable p] [Decidable q], (p → q) → Le (guard p) (guard q) := Le.guard
  cases m with
  | plan => exact (Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => (Le.mapM (fun x v e => by
      obtain ⟨y, p, q⟩ := Option.map_eq_some_iff.1 e; exact Option.map_eq_some_iff.2 ⟨y, pay_le le _ _ p, q⟩) _).bind fun _ _ => (pay_le le _).bind fun _ _ => .rfl) v h
  | join => refine Le.bind (g fun k => ?_) (fun _ _ => .rfl) v h; simp only [Bool.and_eq_true] at k ⊢; exact ⟨⟨k.1.1, cans le k.1.2⟩, k.2⟩
  | pressX => refine Le.bind (g fun k => ?_) (fun _ _ => .rfl) v h; simp only [Bool.and_eq_true] at k ⊢; exact ⟨can_le le k.1, k.2⟩
  | prove => simp only [step, rs_none]; exact h
  | agg b tip op args =>
    obtain ⟨n, hn, h⟩ := bind_some h; obtain ⟨_, k, h⟩ := bind_some h; cases h
    refine Option.bind_eq_some_iff.2 ⟨n, hn, Option.bind_eq_some_iff.2 ⟨_, k, congrArg (fun res : Option (PackRec c) => some (World.emit { w with
      taint := (if args.any w.taint.contains then [w.packs.length] else []) ++ w.taint, packs := w.packs ++ [res] } (.agg w.packs.length b tip op args res.isSome)))
      (Le.eq ?_ a)⟩⟩
    refine Le.rfl.bind fun _ _ => ?_
    cases op <;> exact Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => (g (can_le le)).bind fun _ _ => ((rs_le le).bind fun _ _ => .rfl).bind fun _ _ => .rfl
  | serve => exact absurd rfl (s _ _ _)
  | answer => exact (Le.rfl.bind fun _ _ => (g (cans le)).bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ =>
      ((rs_le le).bind fun _ _ => .rfl).bind fun _ _ => .rfl) v h
  | forge => exact ((g (can_le le)).bind fun _ _ => (rs_le le).bind fun _ _ => .rfl) v h
  | offer =>
    refine Le.bind (g fun k => ?_) (fun _ _ => ((rs_le le).bind fun _ _ => .rfl).bind fun _ _ => .rfl) v h
    simp only [Bool.and_eq_true] at k ⊢; exact ⟨can_le le k.1, k.2⟩
  | deliver => refine Le.bind (g fun k => ?_) (fun _ _ => .rfl) v h; simp only [Bool.and_eq_true] at k ⊢; exact ⟨⟨can_le le k.1.1, k.1.2⟩, k.2⟩
  | _ => exact h
end LedgerRules.VoidMachine
