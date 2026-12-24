import Freshet.Dealing.Proof.LazyViews.Lots
import Freshet.Dealing.Proof.LazyViews.Steps
import ShortLived.Proof.Commit
/-! # Tools for the step of keys

Changes of the joint state that keep the relation when a key goes to the views game, the draw of a target lot beside the
views game's draw of its vector, and the views game's step for a key. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ : Joint G} {κ : Fin G.U} {k : Fin G.K} {π : Plan G}

/-- The relation does not read the flag of keyed sessions. -/
theorem Link.setKeyed (h : Link κ m σ) (x : Bool) :
    Link κ m { σ with R := { σ.R with keyed := update σ.R.keyed κ x } } :=
  ⟨⟨h.tabs.h, h.tabs.g, h.tabs.own, h.tabs.rest⟩, h.fresh,
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩,
    h.same, fun τ e => (h.others τ e).away (by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)), h.inv, ⟨h.votes.v1, h.votes.v3, h.votes.tabs, h.votes.keys, h.votes.tabled⟩, h.kd, h.kf, h.nd, h.pd,
    h.tf, h.lf,
    fun e => by
      obtain ⟨d, φ, ρ, w⟩ := h.sd e
      exact ⟨d, φ, ρ, w.held, w.locks, w.honest, w.corrupt, w.inbox, w.rows⟩,
    fun e => ⟨(h.sf e).locks, (h.sf e).rows, (h.sf e).inbox, (h.sf e).decoded⟩⟩

/-- The joint state after the views game fixed key `k` of session `κ`. -/
def Joint.setKey (σ : Joint G) (κ : Fin G.U) (k : Fin G.K) (key : Views.Key G.views) (co : G.C → Share G) : Joint G :=
  { σ with R := { σ.R with coinsK := update σ.R.coinsK κ (update (σ.R.coinsK κ) k co) },
           VS := { σ.VS with keys := update σ.VS.keys (G.offset κ + k) (some key) } }
/-- A new key of the views game keeps the relation. -/
theorem Link.setKey (h : Link κ m σ) (hn : σ.VS.keys (G.offset κ + k) = none) (hk : ¬ m.kf k)
    (key : Views.Key G.views) (co : G.C → Share G) : Link κ m (σ.setKey κ k key co) := by
  have ne : ∀ {k' : Fin G.K} {x}, σ.VS.keys (G.offset κ + k') = some x → G.offset κ + k' ≠ G.offset κ + k :=
    fun e e' => by rw [e', hn] at e; cases e
  refine ⟨⟨h.tabs.h, h.tabs.g, h.tabs.own, h.tabs.rest⟩, h.fresh,
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩,
    h.same, fun τ e => (h.others τ e).away (by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)), h.inv, ⟨h.votes.v1, h.votes.v3, h.votes.tabs, fun l k' t hl e => ?_, h.votes.tabled⟩,
    fun k' e => ?_, fun k' e => ?_, h.nd, h.pd, h.tf, h.lf, fun e => ?_,
    fun e => ⟨(h.sf e).locks, (h.sf e).rows, (h.sf e).inbox, (h.sf e).decoded⟩⟩
  · obtain ⟨key', e1, e2⟩ := h.votes.keys l k' t hl e
    exact ⟨key', (update_of_ne (ne e1) _ _).trans e1, e2⟩
  · obtain ⟨π, i0, y, key', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.kd k' e
    refine ⟨π, i0, y, key', h1, h2, h3, (update_of_ne (ne h4) _ _).trans h4, h5, h6, h7.trans ?_, h8⟩
    show _ = update σ.R.coinsK κ (update (σ.R.coinsK κ) k co) κ k'
    have : k' ≠ k := fun e2 => ne h4 (by rw [e2])
    rw [update_self, update_of_ne this]
  · obtain ⟨h1, h2⟩ := h.kf k' e
    refine ⟨(update_of_ne (fun e' => ?_) _ _).trans h1, h2⟩
    exact hk (key_index_inj e' ▸ e)
  · obtain ⟨d, φ, ρ, w⟩ := h.sd e
    exact ⟨d, φ, ρ, w.held, w.locks, w.honest, w.corrupt, w.inbox, w.rows⟩

/-- A lot drawn on the left, beside an opening and a vector drawn on the right. -/
theorem cpl_target {B O P α β : Type} [Fintype B] [Nonempty B] [Fintype O] [Nonempty O] {S : α → β → Prop} {μ : PMF P}
    (f : B → P) (hμ : (unif B).map f = μ) (fL : B × O → PMF α) (fR : B × O → P → PMF β)
    (h : ∀ y y', y'.2 = y.2 → Cpl S (fL y) (fR y' (f y.1))) :
    Cpl S ((unif (B × O)).bind fL) ((unif (B × O)).bind fun y' => μ.bind (fR y')) := by
  subst hμ
  have eL : (unif (B × O)).bind fL = (unif O).bind fun o => (unif B).bind fun b => fL (b, o) := by
    rw [unif_prod, PMF.bind_bind, PMF.bind_comm]
    simp only [PMF.bind_map, Function.comp_def]
  have eR : ((unif (B × O)).bind fun y' => ((unif B).map f).bind (fR y')) =
      (unif B).bind fun b' => (unif O).bind fun o => (unif B).bind fun b => fR (b', o) (f b) := by
    rw [unif_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  rw [eL, eR]
  exact Cpl.bind_right _ fun b' _ => Cpl.bind_same _ fun o => Cpl.bind_same _ fun b => h (b, o) (b', o) rfl

/-- The views game's step for a key that is not fixed yet. -/
theorem hV_key (VS : Views.State G.views) (TV : TabV G) (j : ℕ) (hj : j < G.views.U) (hn : VS.keys j = none)
    (o : Vec 6 Fq) : hV a (.key j 0 o) (VS, TV) = G.share.bind fun sh => (unif (G.C → Share G)).map fun co =>
      (some (image a.2 (rotP 0 sh) + o, co),
        { VS with keys := update VS.keys j (some ⟨sh, 0, image a.2 (rotP 0 sh) + o, co⟩) }, TV) := by
  rw [hV_eq]
  simp only [bareStep, Views.step, hj, hn, and_self, if_true, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]
  rfl

theorem ensureWhole_some {w : Fin G.K ⊕ Fin G.V} {i0 : Fin G.D} (h : firstHonest π w = some i0) :
    ensureWhole κ a π w = ensureLot κ a.2 (π.place w i0).1 (π.place w i0).2 >>= fun _ => ensurePlaces κ a π w := by
  unfold ensureWhole; rw [h]
/-- What the reduction does for a key once the lots at its places are drawn. -/
def keyTail (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (i0 : Fin G.D) (op0 : Op) : SM G Unit := do
  let e0 := π.place (.inl k) i0
  let st ← getL
  match st.sent κ e0.1 with
  | some snt => do
    let o := π.sum k - ∑ i ∈ univ.erase i0, (padAt st κ π (π.place (.inl k) i)).1 - (snt.bodies e0.2).1
    let rep ← liftV (.key (G.offset κ + k) 0 o)
    match rep with
    | some (t, coins) => do
      ownWrite (.commit (κ, e0) op0) (snt.cm e0.2, snt.bodies e0.2 - (t - o, 0))
      modify fun sm => { sm with coinsK := update sm.coinsK κ (update (sm.coinsK κ) k coins) }
    | none => pure ()
  | none => pure ()
theorem keyOne_some {i0 : Fin G.D} (h : firstHonest π (.inl k) = some i0) :
    keyOne a κ π k = markTarget κ (π.place (.inl k) i0) >>= fun op0 =>
      ensurePlacesV κ a π (.inl k) >>= fun _ => keyTail κ π k i0 op0 := by
  unfold keyOne; rw [h]; rfl
/-- The offset that the reduction gives the views game. -/
def keyOffset (st : LState G) (κ : Fin G.U) (π : Plan G) (k : Fin G.K) (i0 : Fin G.D) (snt : Sent G) : Vec 6 Fq :=
  π.sum k - ∑ i ∈ univ.erase i0, (padAt st κ π (π.place (.inl k) i)).1 - (snt.bodies (π.place (.inl k) i0).2).1
/-- The views game's key for the vector `sh` and the corrupt shares `co`. -/
def keyOfDraw (a : Rho × Mat) (o : Vec 6 Fq) (sh : Pair) (co : G.C → Share G) : Views.Key G.views :=
  ⟨sh, 0, image a.2 (rotP 0 sh) + o, co⟩
theorem runR_keyTail (hG : G.Fit) (R : Sim G) (VS : Views.State G.views) (TV : TabV G) {i0 : Fin G.D} (op0 : Op) {snt : Sent G}
    (hs : R.l.sent κ (π.place (.inl k) i0).1 = some snt) (hn : VS.keys (G.offset κ + k) = none) :
    runR a (keyTail κ π k i0 op0) R (VS, TV) = G.share.bind fun sh => (unif (G.C → Share G)).map fun co =>
      (((), { R with
          l := writeOwn (.commit (κ, π.place (.inl k) i0) op0) (snt.cm (π.place (.inl k) i0).2,
            snt.bodies (π.place (.inl k) i0).2 - (image a.2 sh, 0)) R.l,
          coinsK := update R.coinsK κ (update (R.coinsK κ) k co) }),
        { VS with keys := update VS.keys (G.offset κ + k) (some (keyOfDraw a (keyOffset R.l κ π k i0 snt) sh co)) }, TV) := by
  unfold keyTail
  rw [runR_getL_bind]
  simp only [hs]
  rw [runR_bind, runR_liftV, hV_key VS TV _ (key_index_lt κ k) hn]
  refine ext_mean fun φ => ?_
  refine (mean_bind _ _ _).trans ((mean_map _ _ _).trans ((mean_bind _ _ _).trans (Eq.trans ?_ (mean_bind _ _ _).symm)))
  refine congrArg _ (funext fun sh => ?_)
  refine (mean_map _ _ _).trans (Eq.trans ?_ (mean_map _ _ _).symm)
  refine congrArg _ (funext fun co => ?_)
  have e : image a.2 (rotP 0 sh) + keyOffset R.l κ π k i0 snt - keyOffset R.l κ π k i0 snt = image a.2 sh := by
    rw [add_sub_cancel_right, image_rotP, rot_zero]
  rw [← e]
  exact mean_pure _ _
end Freshet.Dealing.LazyViews
