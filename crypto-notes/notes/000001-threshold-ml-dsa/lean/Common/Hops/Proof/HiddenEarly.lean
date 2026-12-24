import Common.Hops.Proof.HiddenLate
/-! # Hidden names: with unequal names, the early world is world true -/
noncomputable section
namespace Common.Hop.Key
open Classical Function Keyed
open scoped ENNReal
variable {N H X α β : Type} {Y : X → Type} (may : H → X → Prop) [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))

def earlyCall : (c : Keyed.Call N may) → Unit → Code N H Y (c.Reply Y may × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
/-- The table that holds the names of the handles in S. -/
def plant (S : Finset H) (f : H → N) : Tab (Cell.Ans (N := N) (H := H) Y)
  | .name h => if h ∈ S then some (f h) else none
  | .base .. | .own .. => none
theorem planted (P : Code N H Y β) (φ : β → ℝ≥0∞) (S : Finset H) :
    avg (lazy (Cell.law ν) P fun _ => none) φ = avg (unif (H → N)) fun f => avg (lazy (Cell.law ν) P (plant S f)) φ := by
  induction S using Finset.induction_on with
  | empty =>
    have (f : H → N) : plant (Y := Y) ∅ f = fun _ => none := by funext c; cases c <;> simp [plant]
    simp only [this, avg_const]
  | insert a S new ih =>
    rw [ih, avg_redraw a fun f => avg (lazy (Cell.law ν) P (plant (insert a S) f)) φ, avg_comm]
    refine congrArg _ (funext fun f => ?_)
    rw [← fill P (T := plant S f) (z := .name a) (by simp [plant, new]), avg_bind']
    refine congrArg _ (funext fun n => congrArg (fun T => avg (lazy _ P T) φ) (funext fun c => ?_))
    by_cases e : c = .name a
    · subst e; simp [plant]
    · rw [update_of_ne e]
      rcases c with _ | _ | h
      · rfl
      · rfl
      · have : h ≠ a := fun u => e (by rw [u])
        simp [plant, this]
/-- The handle that has the name n and may read x. -/
def who (f : H → N) (n : N) (x : X) : Option H := if u : ∃ h, f h = n ∧ may h x then some u.choose else none
def held (T : Tab (Cell.Ans (N := N) (H := H) Y)) (n : N) (x : X) : Option H → Option (Y x)
  | some h => T (.own h x)
  | none => T (.base n x)
structure Rel (f : H → N) (T T' : Tab (Cell.Ans (N := N) (H := H) Y)) : Prop where
  names : ∀ h, T (.name h) = some (f h)
  cells : ∀ n x, T (.base n x) = held T' n x (who may f n x)
variable {may} {f : H → N}
omit [Fintype N] [Nonempty N]
theorem who_spec {n : N} {x : X} {h : H} (e : who may f n x = some h) : f h = n ∧ may h x := by
  unfold who at e; split at e
  · next u => cases e; exact u.choose_spec
  · cases e
theorem who_eq (inj : Injective f) {h : H} {x : X} (ok : may h x) : who may f (f h) x = some h := by
  have u : ∃ h', f h' = f h ∧ may h' x := ⟨h, rfl, ok⟩
  rw [who, dif_pos u, inj u.choose_spec.1]
theorem reader_true (inj : Injective f) {l : List (H × N)} (fit : ∀ p ∈ l, p.2 = f p.1) (n : N) (x : X) :
    reader may true (f, l) n x = who may f n x := by
  unfold reader shownAt
  cases o : l.find? fun p => p.2 = n ∧ may p.1 x with
  | some p =>
    have m := List.find?_some o
    simp only [decide_eq_true_eq] at m
    rw [← m.1, fit p (List.mem_of_find?_eq_some o), who_eq inj m.2]; rfl
  | none =>
    simp only [List.find?_eq_none, decide_eq_true_eq] at o
    simp only [Option.map_none, Option.none_or]
    split
    · next u => obtain ⟨-, e, ok⟩ := u.2.choose_spec; exact ((congrArg (who may f · x) e.symm).trans (who_eq inj ok)).symm
    · next u =>
      cases w : who may f n x with
      | none => rfl
      | some h =>
        refine absurd ⟨trivial, h, fun m => ?_, who_spec w⟩ u
        obtain ⟨p, m', rfl⟩ := List.mem_map.1 m
        exact o p m' ⟨(fit p m').trans (who_spec w).1, (who_spec w).2⟩
theorem Rel.put {T T' : Tab (Cell.Ans (N := N) (H := H) Y)} (r : Rel may f T T') (n : N) (x : X) (y : Y x) :
    (∀ h, who may f n x = some h → Rel may f (update T (.base n x) (some y)) (update T' (.own h x) (some y))) ∧
    (who may f n x = none → Rel may f (update T (.base n x) (some y)) (update T' (.base n x) (some y))) := by
  refine ⟨fun h w => ⟨fun h' => by rw [update_of_ne (by simp), r.names], fun n' x' => ?_⟩,
    fun w => ⟨fun h' => by rw [update_of_ne (by simp), r.names], fun n' x' => ?_⟩⟩
  all_goals by_cases e : Cell.base (H := H) n' x' = .base n x
  · cases e; rw [update_self, w, held, update_self]
  · rw [update_of_ne e, r.cells]
    cases w' : who may f n' x' with
    | none => rw [held, held, update_of_ne (by simp)]
    | some h' =>
      rw [held, held, update_of_ne fun u => e ?_]
      cases u; rw [← (who_spec w).1, ← (who_spec w').1]
  · cases e; rw [update_self, w, held, update_self]
  · rw [update_of_ne e, r.cells]
    cases who may f n' x' with
    | none => rw [held, held, update_of_ne e]
    | some h' => rw [held, held, update_of_ne (by simp)]
/-- World true, on the calls of the box. -/
def trueCall (may : H → X → Prop) : (c : Keyed.Call N may) → (H → N) × List (H × N) →
    Code N H Y (c.Reply Y may × (H → N) × List (H × N))
  | .ask n x, s => rd n x s (reader may true s n x)
  | c, s => send may c s
variable [Fintype N] [Nonempty N]
theorem early_eq (inj : Injective f) (fin : α → ℝ≥0∞) (p : Prog _ (Keyed.Call.Reply (N := N) Y may) α) :
    ∀ (l : List (H × N)) T T', (∀ p ∈ l, p.2 = f p.1) → Rel may f T T' →
    lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) p () T =
      lv (Cell.law ν) (trueCall may) (fun a _ => fin a) p (f, l) T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => by rw [lv_ret, lv_ret]
  | draw q k ih => exact fun l T T' fit r => by rw [lv_draw, lv_draw]; exact congrArg _ (funext fun b => ih b l T T' fit r)
  | ask c k ih =>
    intro l T T' fit r
    have one (n : N) (x : X) (g : Y x → c.Reply Y may)
        (e : trueCall (Y := Y) may c (f, l) = (fun y => (g y.1, y.2)) <$> rd n x (f, l) (who may f n x)) :
        cell (Cell.law ν) (.base n x) T (fun y T => lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) (k (g y)) () T) =
          lv (Cell.law ν) (trueCall may) (fun a _ => fin a) (.ask c k) (f, l) T' := by
      have u := r.cells n x
      cases w : who may f n x with
      | none =>
        rw [w] at e u
        rw [lv_cell (c := Cell.base n x) (g := fun y => (g y, f, l)) k e]
        unfold cell; rw [u, held]
        cases T' (.base n x) with
        | some y => exact ih _ l T T' fit r
        | none => exact congrArg (avg (ν x)) (funext fun y => ih (g y) l _ _ fit ((r.put n x y).2 w))
      | some h =>
        rw [w] at e u
        rw [lv_cell (c := Cell.own h x) (g := fun y => (g y, f, l)) k e]
        unfold cell; rw [u, held]
        cases T' (.own h x) with
        | some y => exact ih _ l T T' fit r
        | none => exact congrArg (avg (ν x)) (funext fun y => ih (g y) l _ _ fit ((r.put n x y).1 h w))
    rcases c with ⟨n, x⟩ | ⟨h, x, ok⟩ | h
    · exact (lv_cell k rfl).trans (one n x id (by rw [trueCall, reader_true inj fit]; cases who may f n x <;> rfl))
    · refine Eq.trans ?_ (one (f h) x id (by rw [who_eq inj ok]; rfl))
      refine Eq.trans ?_ (lv_cell (μ := Cell.law ν) (h := earlyCall may) (x := .ask (f h) x) (s := ()) k rfl)
      exact congrArg (avg · _) (lazy_ask_some (z := Cell.name h) _ (r.names h))
    · have e : lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) (.ask (.show h) k) () T =
          lv (Cell.law ν) (earlyCall may) (fun a _ => fin a) (k (f h)) () T :=
        congrArg (avg · _) (lazy_ask_some (z := Cell.name h) _ (r.names h))
      rw [e]
      cases o : l.find? (·.1 = h) with
      | some p =>
        have m := List.find?_some o
        simp only [decide_eq_true_eq] at m
        rw [lv_now (r := (f h, f, l)) k (by simp only [trueCall, send, o, fit p (List.mem_of_find?_eq_some o), m])]
        exact ih _ l T T' fit r
      | none =>
        rw [lv_now (r := (f h, f, l ++ [(h, f h)])) k (by simp only [trueCall, send, o])]
        refine ih _ _ T T' (fun p m => ?_) r
        rcases List.mem_append.1 m with m | m
        exacts [fit p m, by rw [List.mem_singleton.1 m]]
end Common.Hop.Key
