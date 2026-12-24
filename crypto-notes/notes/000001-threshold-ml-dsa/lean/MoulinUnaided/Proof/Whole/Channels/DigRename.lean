import Common.Hops.Proof.Eval
import Common.Hops.Proof.ToolsHold
import Common.Tools.Prog
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Layer.Prim.Law
open Common.Hop
noncomputable section
namespace Moulin.Proof.Link
open Classical Function Common Shared.Gauss
variable {T X Y α : Type} {V : T → Type} (ν : (t : T) → PMF (V t)) (code : T → X → Y)

def onTable (p : Prog (T × X) (fun c => V c.1) α) : PMF α := lazy (V := fun c : T × X => V c.1) (fun c => ν c.1) p fun _ => none
def coded (p : Prog (T × X) (fun c => V c.1) α) : Prog (T × Y) (fun c => V c.1) α :=
  p.via fun c : T × X => call (R := fun c : T × Y => V c.1) (c.1, code c.1 c.2)
def noted (p : Prog (T × X) (fun c => V c.1) α) : Prog (T × Y) (fun c => V c.1) (α × List (T × X)) :=
  p.serve (fun c l => .ask (c.1, code c.1 c.2) fun y => .ret (y, c :: l)) []
def Clash (l : List (T × X)) : Prop := ∃ a ∈ l, ∃ b ∈ l, a.1 = b.1 ∧ a.2 ≠ b.2 ∧ code a.1 a.2 = code b.1 b.2

def named (c : T × X) : T × Y × X := (c.1, code c.1 c.2, c.2)
theorem matched_iff (l : List (T × X)) : Rename.Matched (l.map (named code)) ↔ ¬ Clash code l := by
  simp only [Rename.Matched, Clash, List.forall_mem_map, named, not_exists, not_and]
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => imp_congr_right fun e => ?_
  exact ⟨fun h n c => n (h.1 c), fun h => ⟨fun c => by_contra fun n => h n c, fun c => by rw [e, c]⟩⟩
def both (byName : Bool) (p : Prog (T × X) (fun c => V c.1) α) (l : List (T × X)) :
    Prog (T × (Y ⊕ X)) (fun z => V z.1) (α × List (T × X)) :=
  p.serve (fun c l => .ask (c.1, if byName then .inl (code c.1 c.2) else .inr c.2) fun y => .ret (y, c :: l)) l
def lawBoth (byName : Bool) (p : Prog (T × X) (fun c => V c.1) α) : PMF (α × List (T × X)) :=
  lazy (V := fun z : T × (Y ⊕ X) => V z.1) (fun z => ν z.1) (both code byName p []) fun _ => none
theorem law_noted (p : Prog (T × X) (fun c => V c.1) α) : onTable ν (noted code p) = lawBoth ν code true p := by
  refine ((tools.tables.1 (T × Y) (T × (Y ⊕ X)) _ (fun c => V c.1) (fun z => V z.1) (fun c => ν c.1) (fun z => ν z.1)
    (fun c => (c.1, .inl c.2)) (fun _ v => v) _ (fun a b e => Prod.ext (Prod.mk.inj e).1 (Sum.inl.inj (Prod.mk.inj e).2))
    fun _ => PMF.map_id _).symm.trans ?_)
  rw [noted, Hop.via_serve]; rfl
theorem fst_serve {Q Z : Type} {R : Q → Type} {W : Z → Type} (at' : (c : Q) → Prog Z W (R c)) (p : Prog Q R α) (l : List Q) :
    Prod.fst <$> p.serve (fun c l => (·, c :: l) <$> at' c) l = p.via at' := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask c k ih =>
    refine (_root_.map_bind _ _ _).trans ((_root_.bind_map_left _ _ _).trans ?_)
    exact congrArg (at' c >>= ·) (funext fun y => ih y _)
theorem law_coded (p : Prog (T × X) (fun c => V c.1) α) : onTable ν (coded code p) = (lawBoth ν code true p).map Prod.fst := by
  rw [← law_noted, onTable, onTable, ← lazy_map]
  exact congrArg (lazy _ · _) (fst_serve (fun c : T × X => call (R := fun c : T × Y => V c.1) (c.1, code c.1 c.2)) p []).symm
theorem law_plain (p : Prog (T × X) (fun c => V c.1) α) : onTable ν p = (lawBoth ν code false p).map Prod.fst := by
  rw [lawBoth, ← lazy_map]
  refine ((tools.tables.1 (T × X) (T × (Y ⊕ X)) _ (fun c => V c.1) (fun z => V z.1) (fun c => ν c.1) (fun z => ν z.1)
    (fun c => (c.1, .inr c.2)) (fun _ v => v) _ (fun a b e => Prod.ext (Prod.mk.inj e).1 (Sum.inr.inj (Prod.mk.inj e).2))
    fun _ => PMF.map_id _).symm.trans ?_)
  exact congrArg (lazy _ · _) (fst_serve (fun c : T × X => call (R := fun z : T × (Y ⊕ X) => V z.1) (c.1, .inr c.2)) p []).symm
theorem serve_named (b : Bool) (p : Prog (T × X) (fun c => V c.1) Bool) (l : List (T × X)) :
    ((p.via fun c => call (R := fun c : T × Y × X => V c.1) (named code c)).serve (fun c l => Prog.ask (R := fun z : T × (Y ⊕ X) => V z.1)
      (c.1, if b then .inl c.2.1 else .inr c.2.2) fun y => .ret (y, c :: l)) (l.map (named code)) >>=
      fun r => pure (r.1 && decide (Rename.Matched r.2))) =
    (fun r => r.1 && decide (¬ Clash code r.2)) <$> both code b p l := by
  induction p generalizing l with
  | ret a => exact congrArg (fun x => Prog.ret (a && x)) (decide_eq_decide.2 (matched_iff code l))
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun y => ih y l)
  | ask c k ih => exact congrArg (Prog.ask _) (funext fun y => ih y (c :: l))
theorem law_apart (p : Prog (T × X) (fun c => V c.1) Bool) :
    (lawBoth ν code true p).map (fun r => r.1 && decide (¬ Clash code r.2)) true =
      (lawBoth ν code false p).map (fun r => r.1 && decide (¬ Clash code r.2)) true := by
  have e (b : Bool) : (Rename.game ν b).chance (fun _ => p.via fun c => call (named code c)) =
      ((lawBoth ν code b p).map (fun r => r.1 && decide (¬ Clash code r.2)) true).toReal := by
    rw [Rename.game, Hop.box, chance_on, lawBoth, ← lazy_map, ← serve_named]; rfl
  have := tools.renames.1 T Y X V ν fun _ => p.via fun c => call (named code c)
  rw [e, e] at this
  exact ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 this).symm
theorem both_map {β : Type} (b : Bool) (f : α → β) (p : Prog (T × X) (fun c => V c.1) α) :
    lawBoth ν code b (f <$> p) = (lawBoth ν code b p).map fun r => (f r.1, r.2) := by
  rw [lawBoth, lawBoth, ← lazy_map, both, both, serve_map]
open scoped ENNReal in
theorem split (q : PMF (Bool × List (T × X))) : (q.map Prod.fst true).toReal + (q.map (fun r => !r.1 && decide (¬ Clash code r.2)) true).toReal =
    (q.map (fun r => r.1 && decide (¬ Clash code r.2)) true).toReal + (q.map (fun r => !r.1 && decide (¬ Clash code r.2)) true).toReal +
      (q.map (fun r => r.1 && decide (Clash code r.2)) true).toReal ∧
    (q.map (fun r => r.1 && decide (¬ Clash code r.2)) true).toReal + (q.map (fun r => !r.1 && decide (¬ Clash code r.2)) true).toReal +
      (q.map (fun r => decide (Clash code r.2)) true).toReal = 1 ∧
    (q.map (fun r => r.1 && decide (Clash code r.2)) true).toReal ≤ (q.map (fun r => decide (Clash code r.2)) true).toReal := by
  simp only [map_true]
  have fin (E : Bool × List (T × X) → Bool) : avg q (fun r => indB (E r)) ≠ ⊤ := map_true q E ▸ PMF.apply_ne_top _ _
  have add (E E' : Bool × List (T × X) → ℝ≥0∞) := (Tool.Hyb.avg_add q E E').symm
  refine ⟨?_, ?_, ENNReal.toReal_mono (fin _) (Tool.Hyb.avg_mono q fun r => ?_)⟩
  · rw [← ENNReal.toReal_add (fin _) (fin _), ← ENNReal.toReal_add (fin _) (fin _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩) (fin _), add, add, add]
    refine congrArg _ (congrArg _ (funext fun r => ?_))
    by_cases h : Clash code r.2 <;> cases r.1 <;> simp [indB, h]
  · rw [← ENNReal.toReal_add (fin _) (fin _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _, fin _⟩) (fin _), add, add,
      show (fun r : Bool × List (T × X) => indB (r.1 && decide (¬ Clash code r.2)) + indB (!r.1 && decide (¬ Clash code r.2)) +
        indB (decide (Clash code r.2))) = fun _ => 1 from funext fun r => by by_cases h : Clash code r.2 <;> cases r.1 <;> simp [indB, h],
      Tool.Hyb.avg_const, ENNReal.toReal_one]
  · by_cases h : Clash code r.2 <;> cases r.1 <;> simp [indB, h]
theorem renamed (p : Prog (T × X) (fun c => V c.1) Bool) :
    |(onTable ν (coded code p) true).toReal - (onTable ν p true).toReal| ≤
      ((onTable ν (noted code p)).map (fun r => decide (Clash code r.2)) true).toReal := by
  have a := law_apart ν code p
  have b := law_apart ν code ((!·) <$> p)
  simp only [both_map, PMF.map_comp, comp_def] at b
  obtain ⟨s1, s2, s3⟩ := split code (lawBoth ν code true p)
  obtain ⟨t1, t2, t3⟩ := split code (lawBoth ν code false p)
  rw [law_coded, law_plain ν code, law_noted, abs_le]
  rw [a, b] at s1 s2
  have z (q : PMF Bool) : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
  have := z ((lawBoth ν code true p).map fun r => r.1 && decide (Clash code r.2))
  have := z ((lawBoth ν code false p).map fun r => r.1 && decide (Clash code r.2))
  constructor <;> linarith
end Moulin.Proof.Link
