import Ml87.Glaze.MoulinUnaided.Proof.Joined.Commute
import Ml87.Glaze.Centred.Proof.Names.Defs
-- A copy of `Glaze.Centred.Proof.Names.Late` at the constants of ML-DSA-87.
/-! # Coins are drawn at the first honest take -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host
open Finset hiding image
open scoped ENNReal
open MoulinUnaided.Joined (Comm comm_serve)
attribute [local irreducible] Prog.Same
namespace Early

/-! ## Any scheme -/
section
variable {τ : Types} {O α β σ : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S}
theorem map_sample (p : PMF α) (f : α → β) : (f <$> sample p : Prog O RO β).Same (sample (p.map f)) := by
  simpa only [bind_pure, bind_pure_comp] using (Prog.Same.sample_map (Q := O) (R := RO) p f pure).symm
theorem sample_seq (p : PMF α) (f : α → PMF β) : (sample p >>= fun a => sample (f a) : Prog O RO β).Same (sample (p.bind f)) := by
  simpa only [bind_pure] using (Prog.Same.sample_bind (Q := O) (R := RO) p f pure).symm
theorem comm_still (κ : σ → PMF σ) (p : Prog O RO α) (z : σ) : Comm κ (fun z => (·, z) <$> p) z := by
  simp only [Comm, bind_map_left]
  simpa only [bind_pure_comp] using (Prog.Same.sample_comm (κ z) p fun z' a => pure (a, z')).symm
theorem comm_sample {κ : σ → PMF σ} {f : σ → PMF (α × σ)} {z : σ}
    (h : ((f z).bind fun r => (κ r.2).map (r.1, ·)) = (κ z).bind f) : Comm (RO := RO) κ (fun z => sample (f z)) z :=
  .trans (Prog.Same.right _ fun _ => map_sample ..) (.trans (sample_seq ..) (.trans (.of_eq (congrArg _ h)) (sample_seq ..).symm))
/-- A draw on the state of the ideal resources, as a draw on the state of the game. -/
def onShared (κ : S.Shared → PMF S.Shared) (g : Config S) : PMF (Config S) := (κ g.shared).map fun z => { g with shared := z }
theorem step_eq (i n x) (g : Config S) : M.answer (.step i n x) g =
    if ¬ g.log.Corrupt i ∧ M.allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t) then sample S.coins >>= fun c =>
      (fun r => (some r.1.1, ⟨g.log.add (.step i n x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩)) <$>
        (S.step i n x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared
    else pure (none, g) := by
  simp only [Model.answer, ← bind_pure_comp]
/-- A draw that commutes with the calls of the resources commutes with each move. -/
theorem comm_answer {κ : S.Shared → PMF S.Shared} (x : Move S) (g : Config S) (hκ : ∀ i y z, Comm κ (S.link g.log.Corrupt i y) z)
    (hι : ∀ c y, Comm κ (S.ideal g.log.Corrupt c y) g.shared) : Comm (onShared κ) (M.answer x) g := by
  refine .trans ?_ (Prog.Same.sample_map ..).symm
  refine .trans (Prog.Same.right _ fun r => ((map_sample ..).symm.map _)) ?_
  simp only [Functor.map_map]
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, y⟩
  · simp only [Model.answer, bind_map_left]
    simpa only [bind_pure_comp] using (Prog.Same.sample_comm (κ g.shared) (call z) fun z' a =>
      pure (a, ({ g with shared := z' } : Config S))).symm
  · simp only [step_eq]
    split_ifs with c
    · simp only [LawfulMonad.bind_assoc, bind_map_left]
      refine .trans (Prog.Same.right _ fun b => ?_) (Prog.Same.sample_comm ..).symm
      simpa only [bind_pure_comp] using (comm_serve (mark := fun _ => false) (fun y z _ => hκ i y z)
        (S.step i n x b (g.state i)) (Prog.Calls.none _ 0) g.shared).then fun r =>
          pure (some r.1.1, (⟨g.log.add (.step i n x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩ : Config S))
    · simp only [pure_bind, bind_pure_comp]; exact .refl _
  · simp only [Model.answer]
    split_ifs <;> simp only [pure_bind, bind_pure_comp] <;> exact .refl _
  · simp only [Model.answer]
    split_ifs
    · simpa only [bind_pure_comp, bind_map_left] using (hι c y).then fun r => pure (some r.1, ({ g with shared := r.2 } : Config S))
    · simp only [pure_bind, bind_pure_comp]; exact .refl _
end

/-! ## The coins -/
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {α β : Type} {bad : Party Γ.ρ → Prop}
/-- Draws the values of one pool, if it is made and has none. -/
def fill (id : B32) (z : Ideal Γ) : PMF (Ideal Γ) :=
  (z.coins id).elim (.pure z) fun p => (p.shares.elim p.deal .pure).map fun u => put z id { p with shares := some u }
theorem put_self (z : Ideal Γ) (id p) : (put z id p).coins id = some p := update_self ..
theorem put_ne {id id'} (h : id' ≠ id) (z : Ideal Γ) (p) : (put z id p).coins id' = z.coins id' := update_of_ne h ..
theorem put_put (z : Ideal Γ) (id p q) : put (put z id p) id q = put z id q := by simp only [put, update_idem]
theorem put_comm {id id'} (h : id ≠ id') (z : Ideal Γ) (p q) : put (put z id p) id' q = put (put z id' q) id p := by
  simp only [put, update_comm h]
theorem take_eq (i id S B) (z : Ideal Γ) : ideal₂ bad (some i) (.take id S B) z = (z.coins id).elim (.pure (none, z)) fun p =>
    if p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken then (p.shares.elim p.deal .pure).map fun u =>
      (some (u · i), put z id { p with taken := insert i p.taken, shares := some u }) else .pure (none, z) := by
  simp only [ideal₂]
  cases z.coins id <;> rfl
theorem make_eq (c id S B l N) (z : Ideal Γ) : ideal₂ bad c (.make id S B l N) z = .pure ((),
    if c = none ∧ z.coins id = none ∧ #S = (Γ.row B.row).T' ∧ B.size < 2 ^ 16 ∧ l ∈ S ∧ ¬ bad l then
      put z id { set := S, order := B, last := l, named := N } else z) := rfl
theorem take_fill (i id S B id') (z : Ideal Γ) :
    ((ideal₂ bad (some i) (.take id S B) z).bind fun r => (fill id' r.2).map (r.1, ·)) =
      (fill id' z).bind (ideal₂ bad (some i) (.take id S B)) := by
  rw [funext (take_eq i id S B)]
  by_cases h : id' = id
  · subst h
    cases e : z.coins id' with
    | none => simp only [fill, e, Option.elim_none, PMF.pure_bind, PMF.pure_map]
    | some p =>
      simp only [fill, e, Option.elim_some, PMF.bind_map, comp_def, put_self]
      split_ifs with c
      · simp only [PMF.bind_map, comp_def, put_self, Option.elim_some, PMF.pure_map, put_put]
      · simp only [PMF.pure_bind, e, Option.elim_some, PMF.map_comp, comp_def]; rfl
  · cases e' : z.coins id' with
    | none =>
      simp only [fill, e', Option.elim_none, PMF.pure_bind]
      cases e : z.coins id with
      | none => simp only [Option.elim_none, PMF.pure_bind, e', PMF.pure_map]
      | some p =>
        simp only [Option.elim_some]
        split_ifs
        · simp only [PMF.bind_map, comp_def, put_ne h, e', Option.elim_none, PMF.pure_map]; rfl
        · simp only [PMF.pure_bind, e', Option.elim_none, PMF.pure_map]
    | some q =>
      simp only [fill, e', Option.elim_some, PMF.bind_map, comp_def, put_ne (Ne.symm h)]
      cases e : z.coins id with
      | none => simp only [Option.elim_none, PMF.pure_bind, e', Option.elim_some, PMF.map_comp, comp_def]; rfl
      | some p =>
        simp only [Option.elim_some]
        split_ifs
        · simp only [PMF.bind_map, comp_def, put_ne h, e', Option.elim_some, PMF.map_comp, put_comm h]
          exact PMF.bind_comm ..
        · simp only [PMF.pure_bind, e', Option.elim_some, PMF.map_comp, comp_def]; rfl
theorem ideal_fill (c) (x : Ask₃ Γ) (id') (z : Ideal Γ) (h : c = none → z.coins id' ≠ none) :
    ((ideal₂ bad c x.1 z).bind fun r => (fill id' r.2).map (r.1, ·)) = (fill id' z).bind (ideal₂ bad c x.1) := by
  obtain ⟨x, hx⟩ := x
  have still {γ : Type} (a : γ) : ((PMF.pure (a, z)).bind fun r => (fill id' r.2).map (r.1, ·)) = (fill id' z).bind fun z => .pure (a, z) :=
    PMF.pure_bind ..
  cases x <;> try cases hx
  · rename_i id S B l N
    rw [funext (make_eq c id S B l N)]
    cases c
    swap; · simp only [reduceCtorEq, false_and, if_false]; exact still _
    obtain ⟨q, e⟩ := Option.ne_none_iff_exists'.1 (h rfl)
    by_cases m : id = id'
    · subst m
      simp only [fill, e, Option.elim_some, PMF.bind_map, comp_def, put_self, reduceCtorEq, false_and, and_false, if_false, PMF.pure_bind,
        PMF.map_comp]
      rfl
    · simp only [fill, e, Option.elim_some, PMF.bind_map, comp_def, put_ne m, PMF.pure_bind]
      split_ifs
      · simp only [put_ne (Ne.symm m), e, Option.elim_some, PMF.map_comp, comp_def, put_comm m]; rfl
      · simp only [e, Option.elim_some, PMF.map_comp, comp_def]; rfl
  · cases c
    · exact still _
    · exact take_fill ..
theorem deal_named (p : Coins Γ) : ∀ u ∈ p.deal.support, ∀ i ≠ p.last, (u · i) = namedPart p i := fun u hu i hi => by
  obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 hu
  cases (PMF.mem_support_pure_iff ..).1 hx
  funext n
  by_cases h : n < p.order.size
  · simp only [namedPart, dif_pos h, if_pos h, update_of_ne hi]
  · simp only [namedPart, dif_neg h, if_neg h]; rfl
variable (M : Model (scheme₇ D)) (k : α → Log (scheme₇ D) → Prog (Hash₇ Γ) (Hashes₇ Γ) β)
/-- The values of a pool may be drawn at any time after it is made. -/
theorem early (id : B32) (p : Prog (Move (scheme₇ D)) Move.Reply α) (g) : (p.serve M.answer g >>= fun r => k r.1 r.2.log).Same
    (sample (onShared (S := scheme₇ D) (fill id) g) >>= fun g' => p.serve M.answer g' >>= fun r => k r.1 r.2.log) := by
  induction p generalizing g with
  | ret a =>
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    exact (Prog.Same.sample_const _ (k a g.log)).symm
  | draw d f ih => exact (Prog.Same.right (sample d) fun b => ih b g).trans (Prog.Same.sample_comm d _ fun b g' =>
      (f b).serve M.answer g' >>= fun r => k r.1 r.2.log)
  | ask x f ih =>
    by_cases h : g.shared.coins id = none
    · rw [show onShared (S := scheme₇ D) (fill id) g = .pure g by rw [onShared, fill, h]; exact PMF.pure_map ..]
      exact (Prog.Same.sample_pure g fun g' => (Prog.ask x f).serve M.answer g' >>= fun r => k r.1 r.2.log).symm
    have e (s) : ((Prog.ask x f).serve M.answer s >>= fun r => k r.1 r.2.log) =
        M.answer x s >>= fun r : x.Reply × Config (scheme₇ D) => (f r.1).serve M.answer r.2 >>= fun r => k r.1 r.2.log := LawfulMonad.bind_assoc (M.answer x s) _ _
    simp only [e]
    refine (Prog.Same.right _ fun r : x.Reply × Config (scheme₇ D) => ih r.1 r.2).trans ((comm_answer x g (fun i y z => ?_) fun c y => ?_).then fun r =>
      (f r.1).serve M.answer r.2 >>= fun r => k r.1 r.2.log)
    · rcases y with y | y
      · exact comm_still _ (call y) z
      · exact comm_sample (f := ideal₂ _ (some i) y.1) (ideal_fill _ y id z nofun)
    · exact comm_sample (f := ideal₂ _ c y.1) (ideal_fill c y id _ fun _ => h)
end Early
open Early
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}

theorem late_same (M : Model (scheme₇ D)) (k : α → Log (scheme₇ D) → Prog (Hash₇ Γ) (Hashes₇ Γ) β) (p : Prog (Move (scheme₇ D)) Move.Reply α) (g) :
    (p.serve M.answer g >>= fun r => k r.1 r.2.log).Same (p.serve (late M) g >>= fun r => k r.1 r.2.log) := by
  induction p generalizing g with
  | ret a => exact .refl _
  | draw d f ih => exact Prog.Same.right (sample d) fun b => ih b g
  | ask x f ih =>
    have e (h) : ((Prog.ask x f).serve h g >>= fun r => k r.1 r.2.log) =
        h x g >>= fun r => (f r.1).serve h r.2 >>= fun r : α × Config (scheme₇ D) => k r.1 r.2.log := LawfulMonad.bind_assoc (h x g) _ _
    rw [e, e, late]
    cases u : undrawn x g with
    | none => exact Prog.Same.right _ fun r => ih r.1 r.2
    | some r =>
      rw [Option.elim_some, pure_bind]
      unfold undrawn at u
      split at u
      swap; · cases u
      rename_i i id S B hx
      obtain ⟨q, hq, u⟩ := Option.bind_eq_some_iff.1 u
      split_ifs at u with c
      cases u
      refine .trans ?_ ((early M k id _ _).symm.trans (ih ..))
      simp only [Model.answer, take_eq, hq, Option.elim_some, if_pos c.2.1, c.2.2.1, Option.elim_none, onShared, Early.fill, put_self, put_put, PMF.map_comp]
      rw [if_pos (by simpa using c.1), bind_map_left]
      refine (Prog.Same.sample_map ..).trans (.trans (Prog.Same.sample_right _ fun u hu => .of_eq ?_) (Prog.Same.sample_map ..).symm)
      simp only [deal_named q u hu i c.2.2.2]
      rfl

end Glaze.Game.Named
