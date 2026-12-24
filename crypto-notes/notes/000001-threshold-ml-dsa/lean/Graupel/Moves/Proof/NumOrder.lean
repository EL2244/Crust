import Graupel.Adaptive.Keys.Proof.Wider
import Graupel.Moves.Proof.Plan
/-! # Across resharing under adaptive corruption: the count by answered attempts lies below each count at a release -/
noncomputable section
namespace Graupel.Reshare.Moves.Order
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Release (Test Answered)
attribute [local irreducible] Tamper.Short
variable {S : Source} {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {CT α : Type}
/-- The first program returns True no more often than the second, from each table. -/
def Le (p p' : Prog (Query CT) Query.Ans Prop) : Prop := ∀ t, ((lawWith (Env.random Query.law).answer p t).map Prod.fst) True ≤
  ((lawWith (Env.random Query.law).answer p' t).map Prod.fst) True
theorem Le.bind {p : Prog (Query CT) Query.Ans α} {f g : α → Prog (Query CT) Query.Ans Prop} (e : ∀ a, Le (f a) (g a)) :
    Le (p >>= f) (p >>= g) := by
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
theorem Le.ret {a b : Prop} (h : a → b) : Le (CT := CT) (pure a) (pure b) := fun t => by
  show ((PMF.pure (a, t)).map Prod.fst) True ≤ ((PMF.pure (b, t)).map Prod.fst) True
  rw [PMF.pure_map, PMF.pure_map]
  by_cases u : a
  · rw [eq_true u, eq_true (h u)]
  · have z : (PMF.pure a : PMF Prop) True = 0 := PMF.pure_apply_of_ne _ _ fun e : True = a => u (cast e trivial)
    exact z.trans_le bot_le
theorem Le.pr {p p' : Prog (Query CT) Query.Ans Prop} (h : Le p p') : (Env.random Query.law).Pr p ≤ (Env.random Query.law).Pr p' := by
  have e (p : Prog (Query CT) Query.Ans Prop) : (Env.random Query.law).Pr p =
      (((lawWith (Env.random Query.law).answer p (fun _ => none)).map Prod.fst) True).toReal :=
    congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind _ _)
  rw [e, e]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h _)
theorem Le.map (p : Prog (Query CT) Query.Ans α) {f g : α → Prop} (h : ∀ a, f a → g a) : Le (f <$> p) (g <$> p) :=
  Le.bind fun a => Le.ret (h a)
theorem entries_sub {test test' : Test E} (h : ∀ κ p a k l, test' κ p a k l → test κ p a k l) (κ g) (x) (r) :
    entries F test' κ g x r ⊆ entries F test κ g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v') | _⟩ | i | ⟨_, x⟩
  any_goals exact List.Subset.refl _
  rcases r with _ | ⟨(_ | _ | _ | _ | _ | _ | _ | _ | _) | _, _⟩
  any_goals exact List.Subset.refl _
  unfold entries
  dsimp only
  rcases (g i).held with _ | s
  · exact List.Subset.refl _
  dsimp only [Option.elim]
  cases s.run run with
  | told t rid view live =>
    intro e m
    simp only [List.mem_filterMap, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at m ⊢
    obtain ⟨a, ma, k, hk, l, hl, u, v⟩ := m
    exact ⟨a, ma, k, hk, l, hl, h _ _ _ _ _ u, v⟩
  | _ => exact List.Subset.refl _
theorem new_mono {w : Log (scheme F)} {did did'} (h : ∀ c r, did' c r → did c r) {m} (n : New w did m) : New w did' m := by
  rintro k u ⟨r, a, b, c, d⟩
  refine n k u ⟨r, a, b.trans (card_le_card fun j m => ?_), fun j m u => (c j m u).imp_left (h _ _), d⟩
  simp only [mem_filter] at m ⊢
  exact ⟨m.1, m.2.imp_left (.imp_left (h _ _))⟩
/-- The verdict on the last state. -/
def wins (pk : PK) (f : Bytes × Sig) (s : Play F) : Prog (Query kem.CT) Query.Ans Prop :=
  (fun valid => s.changed ∧ Short s.κ ∧ (∀ h ∈ s.handle, h ∉ s.formed) ∧ Fit s.g.log ∧ valid ∧
    ∀ y z, New s.g.log (Released s.g.log s.record y z) f.1) <$> (scheme F).verify s.g.log.pub pk f.1 f.2
/-- The rest of the game, from the state s. -/
def remains (test : Test E) (x : Party → RQ) (pk : PK) (p : Prog _ (Replies F S) (Bytes × Sig)) (s : Play F) :=
  p.serve (answer F S test x) s >>= fun r => wins F pk r.1 r.2
theorem remains_le {test test' : Test E} (h : ∀ κ p a k l, test' κ p a k l → test κ p a k l) (v pk) (p : Prog _ (Replies F S) (Bytes × Sig)) :
    ∀ (s : Play F) l, l ⊆ s.record → Le (remains F test v pk p s) (remains F test' v pk p { s with record := l }) := by
  induction p with
  | ret a =>
    exact fun s l sub => Le.map _ fun _ => .imp_right (.imp_right (.imp_right (.imp_right (.imp_right fun n y z =>
      new_mono F (fun _ _ u => ⟨u.1, u.2.imp fun _ w => ⟨w.1, sub w.2⟩⟩) (n y z)))))
  | draw q k ih => exact fun s l sub => Le.bind (p := sample q) fun b => ih b s l sub
  | ask x k ih =>
    intro s l sub
    have step {γ : Type} {q : Prog (Query kem.CT) Query.Ans γ} {f f'} (e : answer F S test v x s = f <$> q)
        (e' : answer F S test' v x { s with record := l } = f' <$> q) (c : ∀ r, ∃ l', f' r =
          ((f r).1, { (f r).2 with record := l' }) ∧ l' ⊆ (f r).2.record) :
        Le (remains F test v pk (.ask x k) s) (remains F test' v pk (.ask x k) { s with record := l }) := by
      have u : remains F test v pk (.ask x k) s = _ := (Law.bind_assoc ..).trans ((congrArg (· >>= _) e).trans (bm ..))
      have u' : remains F test' v pk (.ask x k) { s with record := l } = _ := (Law.bind_assoc ..).trans ((congrArg (· >>= _) e').trans (bm ..))
      rw [u, u']
      refine Le.bind fun r => ?_
      obtain ⟨l', c, d⟩ := c r
      rw [c]; exact ih _ _ l' d
    rcases x with (x | d) | c
    · by_cases b : s.changed
      · exact step (if_pos b) (if_pos b) fun r => ⟨_, rfl, List.append_subset.2
          ⟨List.Subset.trans (entries_sub F h _ _ _ _) (List.subset_append_left ..), List.Subset.trans sub (List.subset_append_right ..)⟩⟩
      · exact step (if_neg b) (if_neg b) fun r => ⟨_, rfl, sub⟩
    · by_cases c : s.chosen ∧ ¬ s.changed
      · exact step (q := pure ()) (f := fun _ => ((), _)) (f' := fun _ => ((), _))
          (congrArg (fun s => pure ((), s)) (if_pos c)) (congrArg (fun s => pure ((), s)) (if_pos c)) fun _ => ⟨l, rfl, sub⟩
      · exact step (q := pure ()) (f := fun _ => ((), _)) (f' := fun _ => ((), _))
          (congrArg (fun s => pure ((), s)) (if_neg c)) (congrArg (fun s => pure ((), s)) (if_neg c)) fun _ => ⟨l, rfl, sub⟩
    · by_cases a : s.chosen
      · exact step (q := pure ()) (f := fun _ => (none, _)) (f' := fun _ => (none, _)) (if_pos a) (if_pos a) fun _ => ⟨l, rfl, sub⟩
      · exact step (if_neg a) (if_neg a) fun _ => ⟨l, rfl, sub⟩
theorem answered_by (test : Test E) (A : Adversary F S) : forgeBy F S Answered A ≤ forgeBy F S test A := by
  unfold forgeBy chance
  refine Le.pr (Le.bind fun k => Le.bind fun y => ?_)
  obtain ⟨κ, x⟩ := y
  exact remains_le F (test := Answered) (test' := test) (fun _ _ _ _ _ _ => trivial) x κ.table.pk _
    ⟨false, false, κ, none, _, [], []⟩ [] (List.Subset.refl _)
end Graupel.Reshare.Moves.Order
