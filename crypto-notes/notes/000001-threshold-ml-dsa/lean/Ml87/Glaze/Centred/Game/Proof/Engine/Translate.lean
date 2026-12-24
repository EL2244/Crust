import Ml87.Glaze.Centred.Game.Proof.Engine.Lazy
import Common.Hops.Proof.LawVal
-- A copy of `Glaze.Centred.Game.Proof.Engine.Translate` at the constants of ML-DSA-87.
/-! # The functionality shows no more than the ideal coins -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open MoulinUnaided.Joined (Comm same_leaves)
open Moulin.Engine (Account honest)
open MoulinUnaided.Engine (Consistent honestPart)
attribute [local irreducible] Prog.Same
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme}

/-- A session that gives outputs has a set of the size of its row and an accepted request. -/
theorem accepted {w} {a : Account (setup Γ C R)} {u out} (h : Consistent layout w a u out) :
    #a.t.old = (Γ.row (order a.t).row).T' ∧ (Row.request (Γ.row (order a.t).row) (order a.t).size).Accepted := by
  by_contra c
  have := h.2.1.2.2.2.2.2
  rw [h.1] at this
  simp only [layout, Request.layout, if_neg c] at this
  cases this.2.1
/-- The ideal coins take the pool that a consistent account names, if its name is new. -/
theorem make_named (hR : Room) (hρ : Γ.Δ.OnRows) {w} {a : Account (setup Γ C R)} {u out} (h : Consistent layout w a u out) (id)
    (z : Ideal Γ) : let p := named a u out
    ideal₂ (· ∈ C) none (.make id p.set p.order p.last p.named) z = .pure ((), if z.coins id = none then put z id p else z) := by
  have := accepted h
  have m := mem_sdiff.1 h.2.1.2.2.2.1
  simp only [ideal₂, named, eq_true this.1, (hR _ (hρ _) _).2 this.2, m.1, m.2, true_and, and_true, not_false_eq_true]
  rfl
theorem store_new {id} {t : Moulin.Engine.Task (setup Γ C R)} {i₀} (u) {g : Config P.scheme} (h : g.shared.coins id = none)
    (h' : (honest t.old).head? = some i₀) : store id t u g =
      { g with shared := put g.shared id { set := t.old, order := order t, last := i₀, named := 0, shares := some u } } := by
  simp only [store, h, h']; rfl
theorem store_old {id} {t : Moulin.Engine.Task (setup Γ C R)} (u) {g : Config P.scheme} (h : g.shared.coins id ≠ none) :
    store id t u g = g := by
  unfold store; split
  · contradiction
  · rfl
variable (C R M) in
/-- The translator over the game with ideal coins. -/
def both (x : (rest C R M).Call) (s : Tossed (setup Γ C R) × Config P.scheme) :
    Prog _ P.RO ((rest C R M).Reply x × Tossed (setup Γ C R) × Config P.scheme) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (translator x s.1).serve M.answer s.2

/-- The translated game from a state `g` is the ideal game from the state in which the pools of `L` are dealt. -/
theorem simulate (hG : Gives) (hR : Room) (hρ : Γ.Δ.OnRows) {α β : Type}
    (k : α → Log P.scheme → Prog _ P.RO β) (p : Prog (rest C R M).Call (rest C R M).Reply α)
    (w) (g : Config P.scheme) (L) (hc : g.log.Corrupt = (· ∈ C)) :
    (p.serve (both C R M) (w, g) >>= fun r => k r.1 r.2.2.log).Same (sample (onShared (dealAll C L) g) >>= fun g' =>
      p.serve ((rest C R M).functionality layout) (g', w) >>= fun r => k r.1 r.2.1.log) := by
  induction p generalizing w g L with
  | ret a =>
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    exact (Prog.Same.sample_const _ (k a g.log)).symm
  | draw d f ih => exact (Prog.Same.right (sample d) fun b => ih b w g L hc).trans (Prog.Same.sample_comm d _ fun b g' =>
      (f b).serve ((rest C R M).functionality layout) (g', w) >>= fun r => k r.1 r.2.1.log)
  | ask x f ih =>
    have e {σ : Type} (h) (s : σ) (k : α × σ → Prog _ P.RO β) : ((Prog.ask x f).serve h s >>= k) =
        h x s >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x s) _ _
    simp only [e]
    rcases x with x | ⟨_ | id, ⟨ρ, pts⟩ | ⟨a, u, out⟩⟩
    · by_cases hx : isIdeal x
      · rcases x with _ | _ | _ | _ <;> first | exact hx.elim | exact ih none w g L hc
      have e₁ : both C R M (.inl x) (w, g) = (fun r => (r.1, w, r.2)) <$> M.answer x g := by
        rcases x with _ | _ | _ | _ <;> first | exact absurd trivial hx | simp only [both, translator, serve_map, serve_call, Functor.map_map]
      have e₂ (g') : (rest C R M).functionality layout (.inl x) (g', w) =
          (fun r => (r.1, r.2, w)) <$> M.answer x g' := by
        rcases x with _ | _ | _ | _ <;> first | exact absurd trivial hx | rfl
      simp only [e₁, e₂, bind_map_left]
      exact (same_leaves (answer_corrupt hx g) fun r hr => ih r.1 w r.2 L (hr.trans hc)).trans
        ((comm_answer hx g fun i y z hi => comm_link (by rwa [hc] at hi) L y z).then fun r =>
          (f r.1).serve ((rest C R M).functionality layout) (r.2, w) >>= fun r => k r.1 r.2.1.log)
    · simp only [MoulinUnaided.Engine.Rest.functionality, both, translator]
      by_cases h : w.length < R
      · simp only [if_pos h, serve_map, serve_sample, bind_map_left]
        exact (Prog.Same.right _ fun c => ih (some c) _ g L hc).trans (Prog.Same.sample_comm ..)
      · simp only [if_neg h]
        exact ih none w g L hc
    · exact ih none w g L hc
    · exact ih none w g L hc
    by_cases ha : Consistent layout w a u out
    swap
    · simp only [MoulinUnaided.Engine.Rest.functionality, both, translator, if_neg ha, if_neg (fun h : True ∧ _ => ha h.2)]
      exact ih none w g L hc
    let F (g' : Config P.scheme) := (f (some ())).serve ((rest C R M).functionality layout) (g', w) >>= fun r => k r.1 r.2.1.log
    have e₁ : (both C R M (.inr (some id, .final a u out)) (w, g)).Same (pure (some (), w,
        { g with shared := if g.shared.coins id = none then put g.shared id (named a u out) else g.shared })) := by
      simp only [both, translator, if_pos ha, serve_map, serve_call, Model.answer]
      rw [if_pos nofun, hc, make_named hR hρ ha]
      simp only [← bind_pure_comp]
      exact Prog.Same.sample_pure ..
    have e₂ (g') : ((rest C R M).functionality layout (.inr (some id, .final a u out)) (g', w) >>= fun r =>
        (f r.1).serve ((rest C R M).functionality layout) r.2 >>= fun r => k r.1 r.2.1.log).Same
        (sample (named a u out).deal >>= fun x => F (store id a.t (kept (C := C) a.t.old x) g')) := by
      refine .trans ?_ (Prog.Same.sample_map _ (kept (C := C) a.t.old) fun x => F (store id a.t x g'))
      rw [← hG Γ C R w a u out ha]
      refine .trans (.of_eq ?_) (Prog.Same.sample_map ..).symm
      simp only [MoulinUnaided.Engine.Rest.functionality, MoulinUnaided.Engine.Rest.handOver, ha, and_self, if_true, LawfulMonad.bind_assoc]
      rfl
    refine .trans (Prog.Same.left e₁ _) (.trans ?_ (Prog.Same.right _ e₂).symm)
    rw [pure_bind]
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    by_cases h : g.shared.coins id = none
    · rw [if_pos h]
      refine (ih (some ()) w { g with shared := put g.shared id (named a u out) } (id :: L) hc).trans (.trans (Prog.Same.sample_map ..) ?_)
      show (sample (dealAll C (id :: L) (put g.shared id (named a u out))) >>= _).Same _
      rw [dealAll_new rfl L h]
      refine .trans (Prog.Same.sample_bind ..) (Prog.Same.sample_right _ fun z hz => .trans (Prog.Same.sample_map ..) (.of_eq ?_))
      simp only [store_new (g := { g with shared := z }) _ ((dealAll_none hz).2 h) ha.2.2.1]
      rfl
    · rw [if_neg h]
      refine (ih (some ()) w g L hc).trans (.trans (Prog.Same.sample_map ..) (Prog.Same.sample_right _ fun z hz => ?_))
      simp only [store_old (g := { g with shared := z }) _ (mt (dealAll_none hz).1 h)]
      exact (Prog.Same.sample_const ..).symm
theorem translates (hG : Gives) (hR : Room) : Translates := fun Γ P M C R B _ hρ => by
  let K := (rest C R M).after layout
  let k (f : Forgery (types Γ)) (w : Log P.scheme) : Prog _ P.RO Bool :=
    (decide ·) <$> (fun v => v ∧ M.New w w.Approved false 0 f) <$> M.valid w 0 f
  have h : ((decide ·) <$> M.game C (M.unapproved 0) (translate B)).Same (Hop.play K.init K.answer K.last B) := by
    refine .trans (.of_eq ?_) (.trans (Prog.Same.right P.setup fun x => (simulate hG hR hρ k
      (B (x.1, fun i => if i ∈ C then some (x.2.1 i) else none)) [] ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩ []
        (funext fun i => by simp [Log.Corrupt])).trans ((Prog.Same.sample_map ..).trans (Prog.Same.sample_pure ..))) (.of_eq ?_))
    · rw [Model.game, Model.play, LawfulMonad.bind_assoc, _root_.map_bind]
      refine congrArg _ (funext fun x => ?_)
      simp only [translate, serve_map, serve_serve_pair, bind_map_left, _root_.map_bind]
      congr!
    · let F (y : _ × K.σ) := (B y.1).serve K.answer y.2 >>= fun r => K.last r.1 r.2
      exact ((bind_map_left (fun r => (r.1, r.2, [])) (rest C R M).init F).trans (bind_map_left _ P.setup _)).symm
  rw [Moulin.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1,
    show advantage M C (translate B) = ((Env.random P.ν).law (M.game C (M.unapproved 0) (translate B)) True).toReal from rfl]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe (h.lazy_eq (rest C R M).ν fun _ => none)) true).symm.trans ?_))
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  exact if_pos (by simp)
end Glaze.Game.OnEngine
