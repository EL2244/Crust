import AccountVoids.VoidTerms
import LedgerRules.TwoOrderRuns
/-! Voids, machine: one step under two notions of knowledge (the step law for strangers, with any larger notion), and when the two agree. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.VoidMachine
open LedgerRules.Criterion List
def Le {α} (a b : Option α) : Prop := ∀ v, a = some v → b = some v
theorem Le.rfl {α} {a : Option α} : Le a a := fun _ => id
theorem Le.bind {α β} {a b : Option α} {f g : α → Option β} (h : Le a b) (k : ∀ x, a = some x → Le (f x) (g x)) : Le (a >>= f) (b >>= g) := fun v e => by
  obtain ⟨x, p, q⟩ := bind_some e; rw [h x p]; exact k x p v q
theorem Le.guard {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : Le (guard p) (guard q) := fun _ e => guard_some.2 (h (guard_some.1 e))
theorem Le.mapM {α β} {f g : α → Option β} (h : ∀ x, Le (f x) (g x)) : ∀ l : List α, Le (l.mapM f) (l.mapM g)
  | [] => .rfl | a :: l => by simp only [mapM_cons]; exact (h a).bind fun _ _ => (Le.mapM h l).bind fun _ _ => .rfl
theorem Le.eq {α} {a b : Option α} (h : Le a b) (s : a.isSome = true) : b = a := by cases a; cases s; exact h _ (Eq.refl _)
@[reducible] def kn {W} (E : Env W) (k : List W → W → Bool) : Env W := { E with knows := k }
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {κ : List W → W → Bool} (le : ∀ K x, E.knows K x = true → κ K x = true)
include le in
theorem can_le {k d} (h : can E k d = true) : can (kn E κ) k d = true := all_eq_true.2 fun x m => le _ _ (all_eq_true.1 h x m)
include le in
theorem cans {α k} {l : List α} {f : α → Doc W} (h : l.all (fun x => can E k (f x)) = true) : l.all (fun x => can (kn E κ) k (f x)) = true := all_eq_true.2 fun x m => can_le le (all_eq_true.1 h x m)
include le in
theorem rs_le {k held} : ∀ {st tab}, Le (runSteps E w k held tab st) (runSteps (kn E κ) w k held tab st)
  | [], _ => .rfl
  | .own .. :: _, _ => (Le.guard fun h => by cases k; rfl; exact Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp (can_le le) (can_le le))).bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => rs_le
  | .via .. :: _, _ => (Le.guard fun h => by cases k; rfl; exact Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp (can_le le) (cans le))).bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ => rs_le
theorem rs_none {held} : ∀ {st tab}, runSteps (kn E κ) w none held tab st = runSteps E w none held tab st
  | [], _ => rfl
  | .own .. :: r, _ => by simp only [runSteps, rs_none (st := r)]; rfl
  | .via .. :: r, _ => by simp only [runSteps, rs_none (st := r)]; rfl
include le in
theorem pay_le (x) : Le (payee E w x) (payee (kn E κ) w x) := by
  cases x; exact .rfl; intro v e; simp only [payee] at e ⊢; split at e; rwa [if_pos (le _ _ ‹_›)]; cases e
def aggE : Ev → Bool | .agg _ _ _ _ _ ok => ok | _ => true
/-- the service proves nothing of its own, and the store is written from the chain -/
def Serv (E : Env W) (w : World c) : Prop := (∀ ch q co, (c.serve ch q co).1 = []) ∧ ∀ n ∈ w.nodes, ∀ r,
  (runSteps E w (some (n.chain.flatMap (fun b => (c.docBlk b).words) ++ r)) [] [] (c.store n.chain)).isSome = true
include le in
theorem step_mono (s : Serv E w) {m v} (h : step E w m = some v) (a : v.ev.head?.all aggE = true) : step (kn E κ) w m = some v := by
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
  | serve =>
    refine Le.bind .rfl (fun ⟨p, q⟩ _ => Le.bind .rfl fun n hn => ?_) v h
    simp only [append_assoc]; rw [(rs_le le).eq (s.2 n (mem_of_getElem? hn) _)]
    cases q; exact .rfl
    simp only [Option.map_some, Option.getD_some, s.1]; exact .rfl
  | answer => exact (Le.rfl.bind fun _ _ => (g (cans le)).bind fun _ _ => Le.rfl.bind fun _ _ => Le.rfl.bind fun _ _ =>
      ((rs_le le).bind fun _ _ => .rfl).bind fun _ _ => .rfl) v h
  | forge => exact ((g (can_le le)).bind fun _ _ => (rs_le le).bind fun _ _ => .rfl) v h
  | offer =>
    refine Le.bind (g fun k => ?_) (fun _ _ => ((rs_le le).bind fun _ _ => .rfl).bind fun _ _ => .rfl) v h
    simp only [Bool.and_eq_true] at k ⊢; exact ⟨can_le le k.1, k.2⟩
  | deliver => refine Le.bind (g fun k => ?_) (fun _ _ => .rfl) v h; simp only [Bool.and_eq_true] at k ⊢; exact ⟨⟨can_le le k.1.1, k.1.2⟩, k.2⟩
  | _ => exact h
theorem rs_eq {k held} (e : κ k = E.knows k) : ∀ {st tab}, runSteps (kn E κ) w (some k) held tab st = runSteps E w (some k) held tab st
  | [], _ => rfl
  | .own .. :: r, _ => by simp only [runSteps, rs_eq e (st := r), can, Option.all_some, e]; rfl
  | .via .. :: r, _ => by simp only [runSteps, rs_eq e (st := r), can, Option.all_some, e]; rfl
theorem step_agree (e : κ w.K = E.knows w.K) (m) : (step (kn E κ) w m).isSome = (step E w m).isSome ∧ m.formed (kn E κ) w = m.formed E w := by
  have p : payee (kn E κ) w = payee E w := funext fun x => by cases x; rfl; simp only [payee, e]
  have n : can (kn E κ) w.K = can E w.K := funext fun x => by simp only [can, e]
  have : (step (kn E κ) w m).isSome = (step E w m).isSome := by
    cases m with
    | agg _ tip _ l => simp only [step]; cases w.nodes[tip]?; rfl; cases mixOk w l <;> rfl
    | serve s _ tip => simp only [step]; cases w.asks[s]?; rfl; cases w.nodes[tip]? <;> rfl
    | plan | join | pressX | prove | answer | forge | offer | deliver => simp only [step, p, n, rs_eq e, rs_none] <;> rfl
    | _ => rfl
  exact ⟨this, by cases m <;> first | exact this | rfl⟩
theorem agg_fair {a t op l v} (h : step E w (.agg a t op l) = some v) : fair .any v = fair .any w := by
  obtain ⟨n, hn, h⟩ := bind_some h; obtain ⟨_, k, h⟩ := bind_some h; cases h; rfl
end LedgerRules.VoidMachine
