import Pingo.Coin.Proof.Reordered
import Common.Tools.Law

/-! # Lemma 9 (a) along a run: the coin is drawn late

The simulator reads the coin of an attempt once, at the last score. Up to then the coin may be drawn afresh, so the
simulator can draw it at that moment. -/
noncomputable section
namespace Pingo.Coin.Proof
open Common Finset Function Classical

variable {K ι α : Type} [DecidableEq K] [DecidableEq ι] {Y : Layout K ι} {coin : K → PMF ℤ}

/-- A fresh draw at `k'` still keeps the distribution after the value at another index is set. -/
lemma redraw_update {ν : PMF (K → ℤ)} {k k' : K} (ne : k' ≠ k) (h : ((coin k').bind fun e => ν.map (update · k' e)) = ν)
    (e : ℤ) : ((coin k').bind fun e' => (ν.map (update · k e)).map (update · k' e')) = ν.map (update · k e) := by
  conv_rhs => rw [← h, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun e' => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · ν) (funext fun E => update_comm ne.symm ..)

lemma late_eq (A : Prog (Request K ι) (fun _ => Option Score) α) :
    ∀ (d : K → Option Score) (s : K → ℤ) (b : Book K ι) (ν : PMF (K → ℤ)),
      (∀ k i, d k ≠ none → Y.Allowed b k i → ((coin k).bind fun e => ν.map (update · k e)) = ν) →
      (ν.bind fun E => (lawWith (middle Y coin) A (E, (d, s), b)).map Prod.fst) =
        (lawWith (Y.simulated coin).answer A ((d, s), b)).map Prod.fst := by
  induction A with
  | ret a =>
    intro d s b ν _
    simp only [lawWith, PMF.pure_map, PMF.bind_const]
  | draw p c ih =>
    intro d s b ν h
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg p.bind (funext fun x => ih x d s b ν h)
  | ask x c ih =>
    intro d s b ν h
    rcases x with k | ⟨k, i, n⟩
    · cases hd : d k with
      | some a =>
        simp only [lawWith, middle, Layout.simulated, hd, PMF.pure_bind]
        exact ih (some a) d s b ν h
      | none =>
        have left : ∀ E, (lawWith (middle Y coin) (.ask (.coin k) c) (E, (d, s), b)).map Prod.fst =
            (unif Score).bind fun a => (coin k).bind fun e =>
              (lawWith (middle Y coin) (c (some a)) (update E k e, (update d k (some a), s), b)).map Prod.fst := fun E => by
          simp only [lawWith, middle, hd, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
          exact PMF.bind_comm ..
        have right : (lawWith (Y.simulated coin).answer (.ask (.coin k) c) ((d, s), b)).map Prod.fst =
            (unif Score).bind fun a =>
              (lawWith (Y.simulated coin).answer (c (some a)) ((update d k (some a), s), b)).map Prod.fst := by
          simp only [lawWith, Layout.simulated, hd, PMF.bind_map, PMF.map_bind]
          rfl
        simp only [left]
        rw [right, PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun a => ?_)
        rw [← ih _ _ _ _ ((coin k).bind fun e => ν.map (update · k e)) fun k' j hk hj => ?_, PMF.bind_bind, PMF.bind_comm]
        · exact congrArg (PMF.bind _) (funext fun e => by rw [PMF.bind_map]; rfl)
        · simp only [PMF.map_bind]
          by_cases z : k' = k
          · subst z
            refine congrArg (PMF.bind _) (funext fun e' => ?_)
            simp only [PMF.map_comp, comp_def, update_idem, PMF.bind_const]
          · rw [PMF.bind_comm]
            exact congrArg (PMF.bind _) (funext (redraw_update z (h k' j (by rwa [update_of_ne z] at hk) hj)))
    · cases hd : d k with
      | none =>
        simp only [lawWith, middle, Layout.simulated, hd, PMF.pure_bind, PMF.pure_map]
        exact ih none d s b ν h
      | some a =>
        by_cases hx : Y.Allowed b k i
        · have left : ∀ E, (lawWith (middle Y coin) (.ask (.score k i n) c) (E, (d, s), b)).map Prod.fst =
              (if Y.Last b k i then .pure (Y.closing a b k i (E k + (s k + n))) else unif Score).bind fun o =>
                (lawWith (middle Y coin) (c (some o)) (E, (d, update s k (s k + n)), b.noted k i o)).map Prod.fst := fun E => by
            simp only [lawWith, middle, Layout.simulated, hd, if_pos hx, PMF.bind_map, PMF.map_bind, PMF.pure_map]
            rfl
          have right : (lawWith (Y.simulated coin).answer (.ask (.score k i n) c) ((d, s), b)).map Prod.fst =
              (if Y.Last b k i then (coin k).map fun e => Y.closing a b k i (e + (s k + n)) else unif Score).bind fun o =>
                (lawWith (Y.simulated coin).answer (c (some o)) ((d, update s k (s k + n)), b.noted k i o)).map Prod.fst := by
            simp only [lawWith, Layout.simulated, hd, if_pos hx, PMF.bind_map, PMF.map_bind]
            rfl
          simp only [left]
          rw [right]
          by_cases hl : Y.Last b k i
          · simp only [if_pos hl, PMF.pure_map, PMF.pure_bind, PMF.bind_map]
            conv_lhs => rw [← h k i (by simp [hd]) hx, PMF.bind_bind]
            refine congrArg (PMF.bind _) (funext fun e => ?_)
            refine Eq.trans ?_ (ih _ _ _ _ (ν.map (update · k e)) fun k' j hk hj => ?_)
            · refine bind_congr_support _ fun E hE => ?_
              obtain ⟨E', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hE
              simp only [update_self]
            · obtain ⟨hj', z⟩ := allowed_of_noted hj
              refine redraw_update ?_ (h k' j hk hj') e
              rintro rfl
              exact hl j hj'.1 (fun e => z ⟨rfl, e⟩) hj'.2
          · simp only [if_neg hl]
            rw [PMF.bind_comm]
            exact congrArg (PMF.bind _) (funext fun o => ih _ _ _ _ ν fun k' j hk hj => h k' j hk (allowed_of_noted hj).1)
        · simp only [lawWith, middle, Layout.simulated, hd, if_neg hx, PMF.pure_bind, PMF.pure_map]
          exact ih none d s b ν h

omit [DecidableEq K] [DecidableEq ι] in
theorem reordered : Reordered := by
  intro K ι α _ _ Y coin hY A
  have a := run_eq (coin := coin) hY A 0 (fun _ => none) 0 (fun _ _ => none) (.pure 0)
    ⟨fun _ _ _ => rfl, fun _ _ _ _ h => (by cases h), fun _ _ k => by simp [scored], fun e _ he => by
      obtain rfl : e = 0 := funext fun k => funext fun j => he k j fun c => c.1 rfl
      simp only [PMF.pure_map, add_zero]⟩
  have b := late_eq (Y := Y) (coin := coin) A (fun _ => none) 0 (fun _ _ => none) (.pure 0) fun _ _ h => absurd rfl h
  rw [PMF.pure_bind] at a b
  exact (PMF.pure_bind _ _).trans ((a.trans b).trans (PMF.pure_bind _ fun s =>
    (lawWith (Y.simulated coin).answer A s).map Prod.fst).symm)

omit [DecidableEq K] [DecidableEq ι] in
theorem fromBits : FromBits := by
  intro T f K α _ Y coin b kept hY hk A
  have e : (fun k => keptMasks (X := Y.honest k) (·.1) (b k ·) (kept k ·)) = fun _ => unif _ :=
    funext fun k => (keptBits T f).2 _ _ _ _ fun x => hk k x.1 x.2
  rw [e]
  exact reordered K (Fin T) α Y coin hY A

lemma blank_eq (A : Prog (Request K ι) (fun _ => Option Score) α) : ∀ (d : K → Option Score) (s : K → ℤ) (b : Book K ι),
    (lawWith (Y.simulated coin).answer (A.serve Y.guard b) ((d, s), b)).map (·.1.1) =
      (lawWith Y.blank.answer A (d, b)).map Prod.fst := by
  induction A with
  | ret a =>
    intro d s b
    simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw p c ih =>
    intro d s b
    simp only [Prog.serve, lawWith, PMF.map_bind]
    exact congrArg p.bind (funext fun x => ih x d s b)
  | ask x c ih =>
    intro d s b
    rcases x with k | ⟨k, i, n⟩
    · have e : (Prog.ask (.coin k) c).serve Y.guard b = .ask (.coin k) fun o => (c o).serve Y.guard b := rfl
      rw [e]
      cases hd : d k with
      | some a =>
        simp only [lawWith, Layout.simulated, Layout.blank, hd, PMF.pure_bind]
        exact ih (some a) d s b
      | none =>
        simp only [lawWith, Layout.simulated, Layout.blank, hd, PMF.bind_map, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun a => ih (some a) _ s b)
    · by_cases hl : Y.Last b k i
      · have e : (Prog.ask (.score k i n) c).serve Y.guard b = (c none).serve Y.guard b := by
          simp only [Prog.serve, Layout.guard, if_pos hl]
          rfl
        rw [e]
        simp only [lawWith, Layout.blank, hl, not_true, and_false, if_false, PMF.pure_bind]
        exact ih none d s b
      · have e : (Prog.ask (.score k i n) c).serve Y.guard b =
            .ask (.score k i n) fun o => (c o).serve Y.guard (Option.elim o b (b.noted k i)) := by
          simp only [Prog.serve, Layout.guard, if_neg hl]
          rfl
        rw [e]
        cases hd : d k with
        | none =>
          simp only [lawWith, Layout.simulated, Layout.blank, hd, ne_eq, not_true, false_and, if_false, PMF.pure_bind]
          exact ih none d s b
        | some a =>
          by_cases hx : Y.Allowed b k i
          · simp only [lawWith, Layout.simulated, Layout.blank, hd, hx, hl, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
              if_true, if_false, PMF.bind_map, PMF.map_bind]
            exact congrArg (PMF.bind _) (funext fun o => ih (some o) d _ _)
          · simp only [lawWith, Layout.simulated, Layout.blank, hd, hx, false_and, and_false, if_false, PMF.pure_bind]
            exact ih none d s b

omit [DecidableEq K] [DecidableEq ι] in
theorem blind : Blind := by
  intro K ι α _ _ Y coin hY A
  rw [reordered K ι α Y coin hY, Env.law_map]
  refine Eq.trans ?_ ((blank_eq (Y := Y) (coin := coin) A (fun _ => none) 0 fun _ _ => none).trans
    (PMF.pure_bind _ fun s => (lawWith Y.blank.answer A s).map Prod.fst).symm)
  exact (congrArg (PMF.map Prod.fst) (PMF.pure_bind _ _)).trans (PMF.map_comp _ _ _)

end Pingo.Coin.Proof
