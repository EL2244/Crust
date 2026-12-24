import Ml87.Glaze.Groups.Proof.Early.Product
-- A copy of `Ml87.Glaze.Joined.Proof.Early.Local` for keys on small groups.
/-! # The sessions, pool by pool -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Function Classical
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

def poolOf : Run Γ → Sid | .take id .. | .seal id _ | .open id .. | .vouch id _ | .passed id => id
abbrev Left (Γ : Setting) := Option (Coins Γ) × (Party Γ.ρ → Memo Γ)
abbrev Right (Γ : Setting) := Option (Drawn Γ) × Option (Late Γ)
def join (x : Sid → Left Γ) : (deferred (early Γ)).State := (fun id => (x id).1, fun y => (x y.1).2 y.2)
def split (y : (delaying C).State × (late Γ).State) (id : Sid) : Right Γ := (y.1 id, y.2 id)
def unsplit (y : Sid → Right Γ) : (delaying C).State × (late Γ).State := (fun id => (y id).1, fun id => (y id).2)
variable {C}
theorem join_keep (x : Sid → Left Γ) (id c) : join (update x id (c, (x id).2)) = (update (join x).1 id c, (join x).2) := by
  refine Prod.ext (funext fun j => ?_) (funext fun y => ?_)
  · by_cases e : j = id
    · subst e; simp [join]
    · simp [join, update_of_ne e]
  · by_cases e : y.1 = id
    · subst e; simp [join]
    · simp [join, update_of_ne e]
theorem join_put (x : Sid → Left Γ) (id c i m) : join (update x id (c, update (x id).2 i m)) = (update (join x).1 id c, update (join x).2 (id, i) m) := by
  refine Prod.ext (funext fun j => ?_) (funext fun y => ?_)
  · by_cases e : j = id
    · subst e; simp [join]
    · simp [join, update_of_ne e]
  · obtain ⟨j, l⟩ := y
    by_cases e : j = id
    · subst e
      by_cases e' : l = i
      · subst e'; simp [join]
      · simp [join, update_of_ne e', e']
    · simp [join, update_of_ne e, e]
theorem unsplit_put (y : (Sid → Option (Drawn Γ)) × (Sid → Option (Late Γ))) (id b) : unsplit C (update (split C y) id b) = (update y.1 id b.1, update y.2 id b.2) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> by_cases e : j = id <;> simp [unsplit, split, update_of_ne, e]

variable (C) (i : Party Γ.ρ)
/-- A call of member `i` on one pool of the early session. -/
def earlyAt : (x : Run Γ) → Option (Coins Γ) → PMF (x.Ans × Option (Coins Γ))
  | .take _ S B, o => o.elim (pure (none, o)) fun p => if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken then
      (p.values.elim p.deal pure).map fun x => (some (p.share x i), some { p with taken := insert i p.taken, values := some x }) else pure (none, o)
  | .vouch _ v, o => pure ((), o.map fun p => { p with vouched := update p.vouched i ((p.vouched i).or (some v)) })
  | .passed _, o => pure (do
      let p ← o; let v ← p.vouched i; let x ← p.values
      if (∀ l ∈ p.set, ¬ l ∈ C → p.vouched l = some v) ∧ v.links = (List.range p.order.quartets).map fun g => linkOf v.lam (x g).1 (x g).2 then some (p.share x i) else none, o)
  | x, o => pure (x.refuse, o)
theorem early_at (x : Run Γ) (z) : (early Γ).own (· ∈ C) i x z = (earlyAt C i x (z (poolOf x))).map fun r => (r.1, update z (poolOf x) r.2) := by
  cases x
  case take id S B =>
    simp only [earlyAt, poolOf]
    have u := update_eq_self id z
    cases e : z id with
    | none => rw [e] at u; simp only [Option.elim_none, pure, PMF.pure_map, u]
    | some p =>
      rw [e] at u
      simp only [Option.elim_some]
      split
      · simp only [PMF.map_comp]; rfl
      · simp only [pure, PMF.pure_map, u]
  all_goals simp only [earlyAt, poolOf, pure, PMF.pure_map, update_eq_self]
  congr!
/-- A call of the honest member `i` on one pool of the session with shares kept back. -/
def leftAt (x : Run Γ) (a : Left Γ) : PMF (x.Ans × Left Γ) :=
  let put (ok : Memo Γ → Prop) (f : Memo Γ → Memo Γ) : Left Γ := (a.1, if ok (a.2 i) then update a.2 i { f (a.2 i) with waiting := (a.2 i).waiting ++ [x] } else a.2)
  match x with
  | .take id T B => (earlyAt C i (.take id T B) a.1).map fun r => (r.1.map 0, r.2, update a.2 i { a.2 i with took := (a.2 i).took.or (r.1.map (B.quartets, ·)) })
  | .seal .. => pure ((), put (fun m => m.took ≠ none ∧ ¬ m.sealed) fun m => { m with sealed := True })
  | .open _ _ lam => pure ((), put (fun m => m.sealed ∧ m.lam = none) fun m => { m with lam := some lam })
  | .vouch _ v => pure ((), put (fun m => m.lam = some v.lam ∧ m.took.map (·.1) = some v.links.length ∧ ¬ m.vouched) fun m => { m with vouched := True })
  | .passed id => (earlyAt C i (.passed id) a.1).map fun r => (r.1.bind fun _ => (a.2 i).took.map (·.2), r.2, a.2)
variable {C i}
theorem left_at (hi : i ∉ C) (x : Run Γ) (a : Sid → Left Γ) :
    (deferred (early Γ)).own (· ∈ C) i x (join a) = (leftAt C i x (a (poolOf x))).map fun r => (r.1, join (update a (poolOf x) r.2)) := by
  have put (id) (c : Prop) (d d' : Decidable c) (m) : ((join a).1, @ite _ c d (update (join a).2 (id, i) m) (join a).2) =
      join (update a id ((a id).1, @ite _ c d' (update (a id).2 i m) (a id).2)) := by
    by_cases h : c
    · rw [if_pos h, if_pos h, join_put]; exact Prod.ext (update_eq_self id (join a).1).symm rfl
    · rw [if_neg h, if_neg h, update_eq_self]
  refine (if_neg hi).trans ?_
  cases x
  case take id T B =>
    refine (congrArg (PMF.map _) (early_at C i (.take id T B) _)).trans ?_
    simp only [leftAt, poolOf, PMF.map_comp, comp_def, join_put]; rfl
  case passed id =>
    refine (congrArg (PMF.map _) (early_at C i (.passed id) _)).trans ?_
    simp only [leftAt, poolOf, PMF.map_comp, comp_def, join_keep]; rfl
  all_goals
    simp only [leftAt, poolOf, pure, PMF.pure_map]
    exact congrArg (fun s => PMF.pure ((), s)) (put ..)
theorem bad_at (hi : i ∈ C) (x : Run Γ) (a : Sid → Left Γ) : (deferred (early Γ)).own (· ∈ C) i x (join a) =
    ((earlyAt C i x (a (poolOf x)).1).map fun r => (r.1, r.2, (a (poolOf x)).2)).map fun r => (r.1, join (update a (poolOf x) r.2)) := by
  refine (if_pos hi).trans ((congrArg (PMF.map _) (early_at C i x _)).trans ?_)
  simp only [PMF.map_comp, comp_def, join_keep]; rfl
variable (i) in
/-- A call of member `i` on one pool of the late session. -/
def lateAt : (x : Run Γ) → Option (Late Γ) → x.Ans × Option (Late Γ)
  | .take _ S B, o => o.elim (none, o) fun p => if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∈ p.admitted ∧ i ∉ p.taken then (some 0, some { p with taken := insert i p.taken }) else (none, o)
  | .seal _ lines, o => ((), o.map fun p => if i ∈ p.taken then { p with sealed := insert i p.sealed, lines := update p.lines i ((p.lines i).or (some lines)) } else p)
  | .open _ secrets lam, o => ((), o.map fun p => if i ∈ p.sealed then { p with opened := update p.opened i ((p.opened i).or (some (secrets, lam))) } else p)
  | .vouch _ v, o => ((), o.map fun p => if (p.opened i).map (·.2) = some v.lam ∧ v.links.length = p.order.quartets then
      { p with vouched := update p.vouched i ((p.vouched i).or (some v)) } else p)
  | .passed _, o => (o.bind fun p => (p.vouched i).bind fun _ => p.shares.map (· i), o)
theorem late_at (bad) (x : Run Γ) (z) : (late Γ).own bad i x z = .pure ((lateAt i x (z (poolOf x))).1, update z (poolOf x) (lateAt i x (z (poolOf x))).2) := by
  cases x
  case take id S B =>
    simp only [lateAt, poolOf, pure]
    have u := update_eq_self id z
    cases e : z id with
    | none => rw [e] at u; simp only [Option.elim_none, u]
    | some p => rw [e] at u; simp only [Option.elim_some]; split <;> simp only [u]
  all_goals simp only [lateAt, poolOf, pure, update_eq_self]
variable (C i) in
/-- A call of the corrupt member `i` on one pool of the relay. -/
def relayAt : (x : Run Γ) → Option (Drawn Γ) → x.Ans × Option (Drawn Γ)
  | .take _ T B, o => o.elim (none, o) fun p => if p.set = T ∧ p.order = B ∧ i ∈ T ∧ i ∉ p.taken then (some (p.named · i), some { p with taken := insert i p.taken }) else (none, o)
  | .vouch _ v, o => ((), o.map fun p => { p with vouched := update p.vouched i ((p.vouched i).or (some v)) })
  | .passed _, o => (do let p ← o; let v ← p.vouched i; if p.Passes C v then some (p.named · i) else none, o)
  | x, o => (x.refuse, o)
theorem relay_at (x : Run Γ) (z) : (delaying C).own i x z = ((relayAt C i x (z (poolOf x))).1, update z (poolOf x) (relayAt C i x (z (poolOf x))).2) := by
  cases x
  case take id S B =>
    simp only [delaying, relayAt, poolOf]
    have u := update_eq_self id z
    cases e : z id with
    | none => rw [e] at u; simp only [Option.elim_none]; exact Prod.ext rfl u.symm
    | some p => rw [e] at u; simp only [Option.elim_some]; split; exacts [rfl, Prod.ext rfl u.symm]
  all_goals first | rfl | exact Prod.ext rfl (update_eq_self ..).symm

/-! ## Calls that wait -/
def Plain (id : Sid) : Run Γ → Prop | .seal id' _ | .open id' .. | .vouch id' _ => id' = id | _ => False
/-- The view of a member after the calls that wait. -/
def after (w : List (Run Γ)) (o : Option (Transcript Γ)) : Option (Transcript Γ) := w.foldl (fun o x => match x with | .vouch _ v => o.or (some v) | _ => o) o
theorem after_some (w : List (Run Γ)) (v) : after w (some v) = some v := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> exact ih
theorem flush {id} {w : List (Run Γ)} (h : ∀ x ∈ w, Plain id x) (z : (early Γ).State) : w.foldlM (fun s x => ((early Γ).own (· ∈ C) i x s).map (·.2)) z =
    .pure (update z id ((z id).map fun p => { p with vouched := update p.vouched i (after w (p.vouched i)) })) := by
  induction w generalizing z with
  | nil => simp only [List.foldlM_nil, after, List.foldl_nil, update_eq_self, Option.map_id', pure]
  | cons x w ih =>
    have := h x (.head _)
    rw [List.foldlM_cons]
    cases x <;> try exact this.elim
    all_goals
      obtain rfl := this
      simp only [pure, PMF.pure_map]
      refine (PMF.pure_bind ..).trans ((ih (fun x hx => h x (.tail _ hx)) _).trans ?_)
    case vouch => simp only [update_self, update_idem, Option.map_map, comp_def]; rfl
    all_goals rfl

end Glaze.Game.Joined.Delay
