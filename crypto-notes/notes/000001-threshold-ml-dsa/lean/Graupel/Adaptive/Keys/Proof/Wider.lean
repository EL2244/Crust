import Graupel.Adaptive.Keys.Proof.Clear
/-! # After influenced keys: the count by answered attempts lies below each count at a release -/
noncomputable section
namespace Graupel.Adaptive.After.Order
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test Opens Clear Answered)
attribute [local irreducible] Tamper.Short
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
/-- The first program returns True no more often than the second, from each table. -/
def Le (p p' : Prog Query Query.Ans Prop) : Prop := ∀ t, ((lawWith (Env.random Query.law).answer p t).map Prod.fst) True ≤
  ((lawWith (Env.random Query.law).answer p' t).map Prod.fst) True
theorem Le.bind {p : Prog Query Query.Ans α} {f g : α → Prog Query Query.Ans Prop} (e : ∀ a, Le (f a) (g a)) : Le (p >>= f) (p >>= g) := by
  induction p with
  | ret a => exact e a
  | draw q k ih =>
    intro t
    show ((PMF.bind q _).map _) True ≤ ((PMF.bind q _).map _) True
    rw [PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b t) _
  | ask x k ih =>
    intro t
    show ((PMF.bind _ _).map _) True ≤ ((PMF.bind _ _).map _) True
    rw [PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun r => mul_le_mul_right (ih r.1 r.2) _
theorem Le.ret {a b : Prop} (h : a → b) : Le (pure a) (pure b) := fun t => by
  show ((PMF.pure (a, t)).map Prod.fst) True ≤ ((PMF.pure (b, t)).map Prod.fst) True
  rw [PMF.pure_map, PMF.pure_map]
  by_cases u : a
  · rw [eq_true u, eq_true (h u)]
  · have z : (PMF.pure a : PMF Prop) True = 0 := PMF.pure_apply_of_ne _ _ fun e : True = a => u (cast e trivial)
    exact z.trans_le bot_le
theorem entries_sub {test test' : Test E} (h : ∀ κ p a k l, test' κ p a k l → test κ p a k l) (κ g) (x) (r) :
    entries F T N test' κ g x r ⊆ entries F T N test κ g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals exact List.Subset.refl _
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals exact List.Subset.refl _
  unfold entries
  dsimp only
  cases State.run (g.state i).1 run with
  | told t rid view live =>
    intro e m
    simp only [List.mem_filterMap, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at m ⊢
    obtain ⟨a, ma, k, hk, l, hl, u, v⟩ := m
    exact ⟨a, ma, k, hk, l, hl, h _ _ _ _ _ u, v⟩
  | _ => exact List.Subset.refl _
theorem remains_le {test test' : Test E} (h : ∀ κ p a k l, test' κ p a k l → test κ p a k l) (p : Prog _ (Reply S F T N) (Forgery types)) :
    ∀ (s : Play F T N) l, l ⊆ s.record → Le (remains F T N test p s) (remains F T N test' p { s with record := l }) := by
  induction p with
  | ret a =>
    intro s l sub
    have e (test) (s : Play F T N) : remains (S := S) F T N test (.ret a) s = (model F T N).valid s.g.log 4 a >>= fun v => pure (s.changed ∧ Short s.κ ∧ v ∧
      ∀ y z, (model F T N).New s.g.log (Released F T N s.record s.g.log y z) true 4 a) := mm ..
    rw [e, e]
    exact Le.bind fun v => Le.ret (.imp_right (.imp_right (.imp_right fun n y z =>
      Falls.Mirror.new_mono _ _ (fun _ _ u => ⟨u.1, u.2.imp fun _ w => ⟨w.1, sub w.2⟩⟩) a (n y z))))
  | draw q k ih => exact fun s l sub => Le.bind (p := sample q) fun b => ih b s l sub
  | ask x k ih =>
    rintro ⟨a, b, κ, g, l₀⟩ l sub
    have step {γ : Type} {q : Prog Query Query.Ans γ} {f f'} (e : answer S F T N test x ⟨a, b, κ, g, l₀⟩ = f <$> q)
        (e' : answer S F T N test' x ⟨a, b, κ, g, l⟩ = f' <$> q) (v : ∀ r, ∃ l', f' r =
          ((f r).1, { (f r).2 with record := l' }) ∧ l' ⊆ (f r).2.record) :
        Le (remains F T N test (.ask x k) ⟨a, b, κ, g, l₀⟩) (remains F T N test' (.ask x k) ⟨a, b, κ, g, l⟩) := by
      have u : remains F T N test (.ask x k) ⟨a, b, κ, g, l₀⟩ = _ := (Law.bind_assoc ..).trans ((congrArg (· >>= _) e).trans (bm ..))
      have u' : remains F T N test' (.ask x k) ⟨a, b, κ, g, l⟩ = _ := (Law.bind_assoc ..).trans ((congrArg (· >>= _) e').trans (bm ..))
      rw [u, u']
      refine Le.bind fun r => ?_
      obtain ⟨l', c, d⟩ := v r
      rw [c]; exact ih _ _ l' d
    rcases x with (x | d) | c
    · cases b
      · exact step (answer_early ..) (answer_early ..) fun r => ⟨_, rfl, sub⟩
      · exact step (answer_late ..) (answer_late ..) fun r => ⟨_, rfl, List.append_subset.2
          ⟨List.Subset.trans (entries_sub F T N h _ _ _ _) (List.subset_append_left ..), List.Subset.trans sub (List.subset_append_right ..)⟩⟩
    · by_cases c : a ∧ ¬ b
      · exact step (q := pure ()) (f := fun _ => ((), ⟨a, true, d.moved κ, changed F T N d κ g, l₀⟩))
          (f' := fun _ => ((), ⟨a, true, d.moved κ, changed F T N d κ g, l⟩))
          (congrArg (fun s => pure ((), s)) (if_pos c)) (congrArg (fun s => pure ((), s)) (if_pos c)) fun _ => ⟨l, rfl, sub⟩
      · exact step (q := pure ()) (f := fun _ => ((), ⟨a, b, κ, g, l₀⟩)) (f' := fun _ => ((), ⟨a, b, κ, g, l⟩))
          (congrArg (fun s => pure ((), s)) (if_neg c)) (congrArg (fun s => pure ((), s)) (if_neg c)) fun _ => ⟨l, rfl, sub⟩
    · cases a
      · exact Le.bind (p := sample (S.draw c κ)) fun y => ih _ ⟨true, b, withParts κ y, g, l₀⟩ l sub
      · exact step (q := pure ()) (f := fun _ => (none, ⟨true, b, κ, g, l₀⟩)) (f' := fun _ => (none, ⟨true, b, κ, g, l⟩))
          rfl rfl fun _ => ⟨l, rfl, sub⟩
theorem answered_by (test : Test E) (A : Adversary S F T N) : forgeBy S F T N Answered A ≤ forgeBy S F T N test A := by
  have e (test : Test E) : forgeBy S F T N test A = (((lawWith (Env.random Query.law).answer (opening F T N >>= fun y =>
      remains F T N test (A y.1) ⟨false, false, y.2.1, y.2.2, []⟩) (fun _ => none)).map Prod.fst) True).toReal :=
    congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind _ _)
  rw [e, e]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Le.bind (fun y => remains_le F T N (fun _ _ _ _ _ _ => trivial) _ _ [] (List.Subset.refl _)) _)
end Graupel.Adaptive.After.Order
