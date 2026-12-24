import Glaze.Game.Proof.Engine.Defs
import MoulinUnaided.Proof.Joined.Commute
/-! # Coins that are dealt before the first take

The ideal coins deal a pool at its first take. Here a draw deals the pools of a list at once, forgets the named shares and keeps the shares
of honest members alone. It commutes with each move that makes no pool. -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open MoulinUnaided.Joined (Comm comm_serve)
attribute [local irreducible] Prog.Same

/-! ## Any scheme -/
section
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S}
theorem map_sample (p : PMF α) (f : α → β) : (f <$> sample p : Prog O RO β).Same (sample (p.map f)) := by
  simpa only [bind_pure, bind_pure_comp] using (Prog.Same.sample_map (Q := O) (R := RO) p f pure).symm
theorem sample_seq (p : PMF α) (f : α → PMF β) : (sample p >>= fun a => sample (f a) : Prog O RO β).Same (sample (p.bind f)) := by
  simpa only [bind_pure] using (Prog.Same.sample_bind (Q := O) (R := RO) p f pure).symm
theorem comm_still {σ : Type} (κ : σ → PMF σ) (p : Prog O RO α) (z : σ) : Comm κ (fun z => (·, z) <$> p) z := by
  simp only [Comm, bind_map_left]
  simpa only [bind_pure_comp] using (Prog.Same.sample_comm (κ z) p fun z' a => pure (a, z')).symm
theorem comm_sample {σ : Type} {κ : σ → PMF σ} {f : σ → PMF (α × σ)} {z : σ}
    (h : ((f z).bind fun r => (κ r.2).map (r.1, ·)) = (κ z).bind f) : Comm (RO := RO) κ (fun z => sample (f z)) z :=
  .trans (Prog.Same.right _ fun _ => map_sample ..) (.trans (sample_seq ..) (.trans (.of_eq (congrArg _ h)) (sample_seq ..).symm))
/-- A draw on the state of the ideal resources, as a draw on the state of the game. -/
def onShared (κ : S.Shared → PMF S.Shared) (g : Config S) : PMF (Config S) := (κ g.shared).map fun z => { g with shared := z }
def isIdeal : Move S → Prop | .ideal .. | .corrupt _ => True | _ => False
theorem step_eq (i n x) (g : Config S) : M.answer (.step i n x) g =
    if ¬ g.log.Corrupt i ∧ M.allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t) then sample S.coins >>= fun c =>
      (fun r => (some r.1.1, ⟨g.log.add (.step i n x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩)) <$>
        (S.step i n x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared
    else pure (none, g) := by
  simp only [Model.answer, ← bind_pure_comp]
/-- The corrupt set stays. -/
theorem answer_corrupt {x : Move S} (h : ¬ isIdeal x) (g : Config S) :
    Leaves (fun r => r.2.log.Corrupt = g.log.Corrupt) (M.answer x g) := by
  rcases x with z | ⟨i, n, x⟩ | i | _
  · exact fun _ => rfl
  · rw [step_eq]
    split_ifs
    · exact fun _ => Leaves.map _ (Leaves.of_forall (fun _ => funext fun j => by simp [Log.Corrupt, Log.add]) _)
    · exact rfl
  all_goals exact absurd trivial h
/-- A draw that commutes with the calls of honest parties commutes with each move but the adversary's own calls of the resources. -/
theorem comm_answer {κ : S.Shared → PMF S.Shared} {x : Move S} (h : ¬ isIdeal x) (g : Config S)
    (hκ : ∀ i y z, ¬ g.log.Corrupt i → Comm κ (S.link g.log.Corrupt i y) z) : Comm (onShared κ) (M.answer x) g := by
  refine .trans ?_ (Prog.Same.sample_map ..).symm
  refine .trans (Prog.Same.right _ fun r => ((map_sample ..).symm.map _)) ?_
  simp only [Functor.map_map]
  rcases x with z | ⟨i, n, x⟩ | i | _
  · simp only [Model.answer, bind_map_left]
    simpa only [bind_pure_comp] using (Prog.Same.sample_comm (κ g.shared) (call z) fun z' a =>
      pure (a, ({ g with shared := z' } : Config S))).symm
  · simp only [step_eq]
    split_ifs with c
    · simp only [LawfulMonad.bind_assoc, bind_map_left]
      refine .trans (Prog.Same.right _ fun b => ?_) (Prog.Same.sample_comm ..).symm
      simpa only [bind_pure_comp] using (comm_serve (mark := fun _ => false) (fun y z _ => hκ i y z c.1)
        (S.step i n x b (g.state i)) (Prog.Calls.none _ 0) g.shared).then fun r =>
          pure (some r.1.1, (⟨g.log.add (.step i n x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩ : Config S))
    · simp only [pure_bind, bind_pure_comp]; exact .refl _
  all_goals exact absurd trivial h
end

/-! ## The coins -/
variable {Γ : Setting} (C : Finset (Party Γ.ρ))
def put (z : Ideal Γ) (id : B32) (p : Coins Γ) : Ideal Γ := { z with coins := update z.coins id (some p) }
/-- The coins as a session stores them, for the shares `u`. -/
def clear (p : Coins Γ) (u : ℕ → Party Γ.ρ → Coin) : Coins Γ := { p with named := 0, shares := some (kept (C := C) p.set u) }
def dealOne (id : B32) (z : Ideal Γ) : PMF (Ideal Γ) :=
  (z.coins id).elim (.pure z) fun p => (p.shares.elim p.deal .pure).map fun u => put z id (clear C p u)
def dealAll : List B32 → Ideal Γ → PMF (Ideal Γ) | [], z => .pure z | id :: L, z => (dealOne C id z).bind (dealAll L)
variable {C} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
theorem put_self (z : Ideal Γ) (id p) : (put z id p).coins id = some p := update_self ..
theorem put_ne {id id'} (h : id' ≠ id) (z : Ideal Γ) (p) : (put z id p).coins id' = z.coins id' := update_of_ne h ..
theorem put_put (z : Ideal Γ) (id p q) : put (put z id p) id q = put z id q := by simp only [put, update_idem]
theorem put_comm {id id'} (h : id ≠ id') (z : Ideal Γ) (p q) : put (put z id p) id' q = put (put z id' q) id p := by
  simp only [put, update_comm h]
theorem take_eq (id S B) (z : Ideal Γ) : ideal₂ bad (some i) (.take id S B) z = (z.coins id).elim (.pure (none, z)) fun p =>
    if p.set = S ∧ p.blocks = B ∧ i ∈ S ∧ i ∉ p.taken then (p.shares.elim p.deal .pure).map fun u =>
      (some (u · i), put z id { p with taken := insert i p.taken, shares := some u }) else .pure (none, z) := by
  simp only [ideal₂]
  cases z.coins id <;> rfl
theorem make_eq (id S B l N) (z : Ideal Γ) : ideal₂ bad (some i) (.make id S B l N) z = .pure ((), z) := by
  simp only [ideal₂, reduceCtorEq, false_and, if_false]; rfl
theorem take_dealOne (hi : i ∉ C) (id S B id') (z : Ideal Γ) :
    ((ideal₂ bad (some i) (.take id S B) z).bind fun r => (dealOne C id' r.2).map (r.1, ·)) =
      (dealOne C id' z).bind (ideal₂ bad (some i) (.take id S B)) := by
  rw [funext (take_eq id S B)]
  by_cases h : id' = id
  · subst h
    cases e : z.coins id' with
    | none => simp only [dealOne, e, Option.elim_none, PMF.pure_bind, PMF.pure_map]
    | some p =>
      simp only [dealOne, e, Option.elim_some, PMF.bind_map, comp_def, put_self, clear]
      split_ifs with c
      · simp only [PMF.bind_map, comp_def, put_self, Option.elim_some, PMF.pure_map, put_put]
        refine congrArg _ (funext fun u => ?_)
        simp only [kept, Finset.mem_sdiff, c.1, c.2.2.1, hi, not_false_eq_true, and_self, if_true]
      · simp only [PMF.pure_bind, e, Option.elim_some, PMF.map_comp, comp_def]; rfl
  · cases e' : z.coins id' with
    | none =>
      simp only [dealOne, e', Option.elim_none, PMF.pure_bind]
      cases e : z.coins id with
      | none => simp only [Option.elim_none, PMF.pure_bind, e', PMF.pure_map]
      | some p =>
        simp only [Option.elim_some]
        split_ifs
        · simp only [PMF.bind_map, comp_def, put_ne h, e', Option.elim_none, PMF.pure_map]; rfl
        · simp only [PMF.pure_bind, e', Option.elim_none, PMF.pure_map]
    | some q =>
      simp only [dealOne, e', Option.elim_some, PMF.bind_map, comp_def, put_ne (Ne.symm h)]
      cases e : z.coins id with
      | none => simp only [Option.elim_none, PMF.pure_bind, e', Option.elim_some, PMF.map_comp, comp_def]; rfl
      | some p =>
        simp only [Option.elim_some]
        split_ifs
        · simp only [PMF.bind_map, comp_def, put_ne h, e', Option.elim_some, PMF.map_comp, put_comm h]
          exact PMF.bind_comm ..
        · simp only [PMF.pure_bind, e', Option.elim_some, PMF.map_comp, comp_def]; rfl
theorem comm_dealAll {α : Type} {f : Ideal Γ → PMF (α × Ideal Γ)}
    (h : ∀ id z, ((f z).bind fun r => (dealOne C id r.2).map (r.1, ·)) = (dealOne C id z).bind f) :
    ∀ L z, ((f z).bind fun r => (dealAll C L r.2).map (r.1, ·)) = (dealAll C L z).bind f
  | [], z => by simp only [dealAll, PMF.pure_map, PMF.pure_bind]; exact PMF.bind_pure _
  | id :: L, z => by
    rw [dealAll, PMF.bind_bind, ← funext (comm_dealAll h L)]
    simp only [← PMF.bind_bind, ← h]
    simp only [dealAll, PMF.map_bind, PMF.bind_map, PMF.bind_bind, comp_def]
theorem comm_link {P : Above Γ} (hi : i ∉ C) (L y z) : Comm (dealAll C L) (P.scheme.link bad i y) z := by
  rcases y with y | ⟨x, hx⟩
  · exact comm_still _ (call y) z
  refine comm_sample (f := ideal₂ bad (some i) x) (comm_dealAll (fun id z => ?_) L z)
  cases x <;> first | exact take_dealOne hi .. | cases hx
  rw [funext (make_eq _ _ _ _ _), PMF.pure_bind]; rfl
/-- The draw makes no pool and drops none. -/
theorem dealOne_none {id id'} {z z' : Ideal Γ} (h : z' ∈ (dealOne C id z).support) : z'.coins id' = none ↔ z.coins id' = none := by
  unfold dealOne at h
  cases e : z.coins id with
  | none => rw [e] at h; cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  | some p =>
    rw [e] at h
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    by_cases c : id' = id
    · subst c; simp [put_self, e]
    · rw [put_ne c]
theorem dealAll_none {id} : ∀ {L} {z z' : Ideal Γ}, z' ∈ (dealAll C L z).support → (z'.coins id = none ↔ z.coins id = none)
  | [], _, _, h => by cases (PMF.mem_support_pure_iff _ _).1 h; rfl
  | _ :: _, _, _, h => let ⟨_, h₁, h₂⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; (dealAll_none h₂).trans (dealOne_none h₁)
theorem clear_clear (p : Coins Γ) (u) : clear C (clear C p u) (kept (C := C) p.set u) = clear C p u := by
  simp only [clear, Coins.mk.injEq, true_and, Option.some.injEq]
  funext k j; simp only [kept]; split_ifs <;> rfl
/-- Coins that a session stores under a new name stay as they are. -/
theorem dealAll_put {id} (p : Coins Γ) (u) : ∀ L (z : Ideal Γ), z.coins id = none →
    dealAll C L (put z id (clear C p u)) = (dealAll C L z).map (put · id (clear C p u))
  | [], _, _ => by rw [dealAll, dealAll, PMF.pure_map]
  | id' :: L, z, h => by
    rw [dealAll, dealAll, PMF.map_bind, bind_congr_support _ fun z' h' => (dealAll_put p u L z' ((dealOne_none h').2 h)).symm]
    by_cases c : id' = id
    · subst c
      rw [dealOne, dealOne, h, put_self]
      simp only [Option.elim_some, Option.elim_none, PMF.pure_bind]
      rw [show (clear C p u).shares = some (kept (C := C) p.set u) from rfl, Option.elim_some, PMF.pure_map, clear_clear, put_put, PMF.pure_bind]
    · rw [dealOne, dealOne, put_ne c]
      cases z.coins id' <;> simp only [Option.elim_some, Option.elim_none, PMF.pure_bind, PMF.bind_map, comp_def, put_comm c]
/-- A new pool is dealt at once. -/
theorem dealAll_new {id} {p : Coins Γ} (hp : p.shares = none) (L) {z : Ideal Γ} (h : z.coins id = none) :
    dealAll C (id :: L) (put z id p) = (dealAll C L z).bind fun z' => p.deal.map fun u => put z' id (clear C p u) := by
  simp only [dealAll, dealOne, put_self, hp, Option.elim_some, Option.elim_none, PMF.bind_map, comp_def, put_put, dealAll_put p _ L z h]
  exact PMF.bind_comm ..
end Glaze.Game.OnEngine
