import Refine.MoulinMajorityFull.Proof.ClaimStopsFresh
import Refine.MoulinMajorityFull.Proof.ClaimStopsSource
open Common.ReprogramMany MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {α β γ : Type}

def toP : Prog FAll FAns β → Prog Point Point.Ans β
  | .ret b => .ret b
  | .draw p k => .draw p fun c => toP (k c)
  | .ask (.inl (.ask y)) k => .ask (.inr (.g (label "source") y)) fun v => toP (k v)
  | .ask (.inl (.set p)) k => .draw p fun z => toP (k z)
  | .ask (.inr z) k => .ask z fun v => toP (k v)
def NoSide : Prog FAll FAns β → Prop
  | .ret _ => True
  | .draw _ k => ∀ c, NoSide (k c)
  | .ask (.inl _) k => ∀ r, NoSide (k r)
  | .ask (.inr z) k => isSource z = false ∧ ∀ r, NoSide (k r)
def merge (Ts : Bytes → Option MoulinMajority.Stream) (T' : Side Point.Ans) : (z : Point) → Option (Point.Ans z)
  | .inr (.g l y) => if l = label "source" then Ts y else T' (.inr (.g l y))
  | z => T' z

theorem merge_src (Ts : Bytes → Option MoulinMajority.Stream) (T' : Side Point.Ans) (y : Bytes) :
    merge Ts T' (.inr (.g (label "source") y)) = Ts y := by simp [merge]
theorem merge_side (Ts : Bytes → Option MoulinMajority.Stream) (T' : Side Point.Ans) (z : Point) (hz : isSource z = false) :
    merge Ts T' z = T' z := by
  rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
  all_goals simp only [merge]
  simp only [isSource, decide_eq_false_iff_not] at hz
  simp [hz]
theorem merge_upd_src (Ts : Bytes → Option MoulinMajority.Stream) (T' : Side Point.Ans) (y : Bytes) (v : MoulinMajority.Stream) :
    merge (update Ts y (some v)) T' = update (merge Ts T') (.inr (.g (label "source") y)) (some v) := by
  funext w
  by_cases h : w = .inr (.g (label "source") y)
  · subst h; rw [Function.update_self]; simp [merge]
  · rw [Function.update_of_ne h]
    rcases w with w | ((x) | ⟨l, x⟩ | ⟨key, l, x⟩)
    all_goals simp only [merge]
    by_cases hl : l = label "source"
    · subst hl
      have hx : x ≠ y := fun e => h (by rw [e])
      simp [hx]
    · simp [hl]
theorem merge_upd_side (Ts : Bytes → Option MoulinMajority.Stream) (T' : Side Point.Ans) (z : Point) (hz : isSource z = false)
    (v : Point.Ans z) : merge Ts (update T' z (some v)) = update (merge Ts T') z (some v) := by
  funext w
  by_cases h : w = z
  · subst h; rw [Function.update_self, merge_side _ _ _ hz, Function.update_self]
  · rw [Function.update_of_ne h]
    rcases w with w | ((x) | ⟨l, x⟩ | ⟨key, l, x⟩)
    all_goals simp only [merge]
    all_goals rw [Function.update_of_ne h]

theorem old_eq : ∀ (D : Prog FAll FAns β) (T' : Side Point.Ans) (Ts : Bytes → Option MoulinMajority.Stream), NoSide D →
    ReprogramMany.law false (Prod.fst <$> D.serve (keeps Point.dist) T') Ts = lazy Point.dist (toP D) (merge Ts T') := by
  intro D
  induction D with
  | ret b => intro T' Ts _; rfl
  | draw p k ih => intro T' Ts h; exact congrArg p.bind (funext fun c => ih c T' Ts (h c))
  | ask c k ih =>
    intro T' Ts h
    rcases c with (y | p) | z
    · show ReprogramMany.law false (.ask (.ask y) fun v => Prod.fst <$> (k v).serve (keeps Point.dist) T') Ts = _
      simp only [ReprogramMany.law, toP, lazy, merge_src]
      cases hy : Ts y with
      | some v => exact ih v T' Ts (h v)
      | none =>
        refine congrArg (unif MoulinMajority.Stream).bind (funext fun v => ?_)
        rw [ih v T' _ (h v)]
        congr 1
        convert merge_upd_src Ts T' y v
    · show ReprogramMany.law false (.ask (.set p) fun z => Prod.fst <$> (k z).serve (keeps Point.dist) T') Ts = _
      simp only [ReprogramMany.law, toP, lazy, Bool.false_eq_true, false_and, if_false]
      exact congrArg p.bind (funext fun w => ih w T' Ts (h w))
    · obtain ⟨hz, h'⟩ := h
      show ReprogramMany.law false (Prod.fst <$> ((keeps Point.dist (.inr z) T').bind fun r => (k r.1).serve (keeps Point.dist) r.2)) Ts = _
      simp only [keeps, toP, lazy, merge_side Ts T' z hz]
      cases hT : T' z with
      | some v => exact ih v T' Ts (h' v)
      | none =>
        show ReprogramMany.law false (.draw (Point.dist z) fun v => _) Ts = _
        refine congrArg (Point.dist z).bind (funext fun v => ?_)
        erw [ih v _ Ts (h' v)]
        congr 1
        convert merge_upd_side Ts T' z hz v
end Refine.MoulinMajorityFull
