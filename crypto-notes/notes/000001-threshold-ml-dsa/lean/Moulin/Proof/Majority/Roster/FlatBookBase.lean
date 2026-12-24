import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Majority.Roster.FlatPlanWorld
open Moulin.Engine Moulin.Engine.Maj
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Shared.Games _root_.Common
open Moulin.Engine (Task)

section
variable {Q σ α β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}
@[simp] theorem law_pure (a : α) (s : σ) : lawWith h (pure a : Prog Q R α) s = .pure (a, s) := rfl
theorem law_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  show lawWith h (p.bind f) s = _
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r : α × σ => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem law_map (f : α → β) (p : Prog Q R α) (s : σ) : lawWith h (f <$> p) s = (lawWith h p s).map fun r => (f r.1, r.2) :=
  law_bind p _ s
theorem law_call (x : Q) (s : σ) : lawWith h (call x : Prog Q R (R x)) s = h x s := by
  show (h x s).bind (fun r => PMF.pure (r.1, r.2)) = h x s
  exact PMF.bind_pure _
theorem law_sample (p : PMF α) (s : σ) : lawWith h (sample p : Prog Q R α) s = p.map (·, s) := rfl
theorem law_ite {c : Prop} [Decidable c] (p p' : Prog Q R α) (s : σ) :
    lawWith h (if c then p else p') s = if c then lawWith h p s else lawWith h p' s := by split_ifs <;> rfl
end

theorem lookup_filterMap {K K' V : Type} [BEq K] [LawfulBEq K] [BEq K'] [LawfulBEq K'] (f : K → Option K')
    (hf : ∀ a b c, f a = some c → f b = some c → a = b) (l : List (K × V)) {k : K} {k' : K'} (hk : f k = some k') :
    (l.filterMap fun y => (f y.1).map (·, y.2)).lookup k' = l.lookup k := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨a, v⟩ := y
    by_cases ha : k = a
    · subst ha; simp [hk]
    · have h1 : (k == a) = false := by simpa using ha
      cases e : f a with
      | none => simp [e, List.lookup_cons, ih, h1]
      | some c =>
        have : (k' == c) = false := by simpa using fun q : k' = c => ha (hf k a c (q ▸ hk) e)
        simp [e, List.lookup_cons, ih, h1, this]

theorem upd {β γ : Type} (f : β → γ) (t : Bool → β) (s : Bool) (v : β) : (fun s' => f (update t s v s')) = update (fun s' => f (t s')) s (f v) :=
  funext fun s' => apply_update (fun _ => f) t s v s'
theorem on_iff {E} {aim : Sides.Aim E} {s y y'} : aim.on s y = some y' ↔ aim y = some (s, y') := by
  unfold Maj.Sides.Aim.on
  rcases aim y with _ | ⟨a, b⟩
  · simp
  · by_cases e : a = s <;> simp [e]
theorem on_other {E} {aim : Sides.Aim E} {s y y'} (h : aim y = some (s, y')) : aim.on (!s) y = none := by
  simp [Maj.Sides.Aim.on, h]
theorem on_inj {E} {aim : Sides.Aim E} (h : Sides.Renames aim) (s) (a b c) (ha : aim.on s a = some c) (hb : aim.on s b = some c) : a = b :=
  h.2 a b _ (on_iff.1 ha) (on_iff.1 hb)
end MoulinUnaided.Whole.Marking
