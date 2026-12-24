import Sylvanite.Proof.Math.Final.SlimCost
import Sylvanite.Proof.Math.Final.IdealFn
/-! The ideal world under a fixed random function, as a program that calls the simulator. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure

/-- What `limited` reads of the book. -/
abbrev Tk := List ℕ × (ℕ → Bytes → ℕ)
def Book.tk (b : Book) : Tk := (b.corrupt, b.cnt)

namespace Scheme
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak)
  {M : Model Q R} {M' : Model Q' R'} {α β : Type}

variable (M) in
abbrev SI := (M.E ⊕ Q) ⊕ SimQ
variable (M Leak) in
abbrev SA : SI M → Type := SumR (SumR M.RE R) (SimQ.Ans Leak)
variable (M Leak) in
/-- Programs that call a simulator, each time under given tickets. -/
abbrev Tkd := Comp (Tk × SI M) fun x => SA Leak M x.2

def under (κ : Tk) (q : SI M) : Tkd Leak M (SA Leak M q) :=
  ask (Q := Tk × SI M) (R := fun x => SA Leak M x.2) (κ, q)

def absCall (F : Triple → Bytes) (b : Book) : ∀ q : Srv, Tkd Leak M (q.Ans Leak)
  | .key src => under b.tk (.inr (.key src))
  | .corrupt i => under (S.note b (.corrupt i) none).tk (.inr (.corrupt i))
  | .upkeep i => under b.tk (.inr (.upkeep i))
  | .start i t xs => under b.tk (.inr (.start i t (xs.map List.length)))
  | .finish j resp => under b.tk (.inr (.finish j resp))
  | .eval i t req => under b.tk (.inr (.accept i t req)) >>= fun o =>
    if !o.2 then .pure (o.1, none) else
    (fun r => (o.1, some r)) <$> under (b.answer (i, t, S.reqId req)).tk (.inr (.respond i t req))
  | .value i t x => (fun o => (o.1, if o.2 then some (F (i, t, x)) else none)) <$>
      under b.tk (.inr (.permit i t x.length))
  | .check i t x y => under b.tk (.inr (.permit i t x.length)) >>= fun o =>
    (·, o.2 && decide (F (i, t, x) = y)) <$>
      under b.tk (.inr (.verdict i t x.length y.length (o.2 && decide (F (i, t, x) = y))))
  | .session i t xs shown => (fun o => (o.1, o.2.1, o.2.2.1,
      if o.2.2.2 && shown then some (xs.map fun x => F (i, t, x)) else none)) <$>
    under b.tk (.inr (.session i t (xs.map List.length)))

def absStep (F : Triple → Bytes) : ∀ q : (M.E ⊕ Q) ⊕ Srv, Book →
    Tkd Leak M (SumR (SumR M.RE R) (Srv.Ans Leak) q × Book)
  | .inl q, b => (·, b) <$> under b.tk (.inl q)
  | .inr q, b => (fun r => (r, S.note b q r)) <$> S.absCall F b q

/-- Reads the random function from `F`. -/
def fix (F : Triple → Bytes) (c : FnProg M' α) : M'.Prog α :=
  c.subst fun | .inl q => ask q | .inr p => .pure (F p)

theorem run_fix (F) (c : FnProg M' α) (m) : (fix F c).run M'.step m = c.run (fixedFn M' F) m := by
  rw [fix, run_subst]; congr 1; funext q s; cases q <;> simp [fixedFn]

theorem fix_readsFn (F i t xs) :
    fix F (readsFn i t xs : FnProg M' _) = .pure (xs.map fun x => F (i, t, x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [fix] at ih; simp [fix, readsFn, readFn, call, ih, map_def]

variable (X : Simulator M M' Leak)

/-- The simulator's step under the tickets. -/
def back (F : Triple → Bytes) (x : Tk × SI M) (s : X.σ × Fn) :
    M'.Prog (SA Leak M x.2 × (X.σ × Fn)) :=
  fix F (S.simStepO X { corrupt := x.1.1, cnt := x.1.2 } x.2 s)

theorem fix_simStepO (F b q s) : fix F (S.simStepO X b q s) = S.back X F (b.tk, q) s := rfl

theorem fix_idealStepO (F q) (s : Book × X.σ × Fn) : fix F (S.idealStepO X q s) =
    (fun o => (o.1.1, o.1.2, o.2)) <$> (S.absStep F q s.1).sim (S.back X F) s.2 := by
  have e := S.fix_simStepO X F
  have r := fix_readsFn (M' := M') F
  simp only [fix] at e r
  rcases q with q | q
  · simp [idealStepO, absStep, fix, under, e, map_def]
  cases q <;> simp only [idealStepO, idealCallO, absStep, absCall, fix, under, subst_map, subst_bind,
    e, sim_map, sim_bind, sim_ask] <;> simp only [map_def, bind_assoc', pure_bind']
  case eval => congr 1; funext o; split <;> simp [e, map_def]
  case value => congr 1; funext o; cases h : o.1.2 <;> simp [readFn, call, h, map_def]
  case check => simp [readFn, call]
  case session =>
    rename_i shown
    congr 1; funext o
    cases h : (o.1.2.2.2 && shown) <;> simp [r]

theorem fix_idealO (F) (A : M.Adv Srv (Srv.Ans Leak) α) : Prod.fst <$> fix F (S.idealO X A) =
    Prod.fst <$> (Prod.fst <$> A.sim (S.absStep F) {}).sim (S.back X F) (X.init, {}) := by
  rw [sim_map, sim_sim, idealO, fix, subst_sim]
  simp only [map_def, bind_assoc', pure_bind']
  congr 2; funext q s; exact S.fix_idealStepO X F q s

/-- Ideal worlds that agree under each fixed function are equal. -/
theorem ideal_congr (X' : Simulator M M' Leak) {A A' : M.Adv Srv (Srv.Ans Leak) α}
    (h : ∀ F m, ((Prod.fst <$> fix F (S.idealO X A)).run M'.step m).map Prod.fst =
      ((Prod.fst <$> fix F (S.idealO X' A')).run M'.step m).map Prod.fst) :
    S.ideal X A = S.ideal X' A' := by
  rw [ideal_eq, ideal_eq]; congr 1; funext m
  have e : ∀ F (E : α → Prop), Pr ((S.idealO X A).run (fixedFn M' F) m) (E ·.1.1) =
      Pr ((S.idealO X' A').run (fixedFn M' F) m) (E ·.1.1) := fun F E => by
    have := congrArg (Pr · E) (h F m)
    simpa only [run_map, Privacy.Pr_map, run_fix] using this
  refine close_zero fun E => ?_
  simp only [Privacy.Pr_map, add_zero]
  exact ⟨S.lazyFn_le (E := fun o : α × _ => E o.1) (E' := fun o : α × _ => E o.1) m fun F _ => (e F E).le,
    S.lazyFn_le (E := fun o : α × _ => E o.1) (E' := fun o : α × _ => E o.1) m fun F _ => (e F E).ge⟩

end Scheme
end Sylvanite.Final
