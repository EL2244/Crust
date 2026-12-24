import ExactSeeds.Proof.RoundsViewsSim
import ExactSeeds.Proof.RoundsViewsOne
import ExactSeeds.Proof.RoundsViewsOutput
import ExactSeeds.Proof.RoundsViewsFirst
import Common.Tools.StatDistBind
/-! # Honest runs with batches in rounds -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Protocol ExactSeeds.Batch
open Common hiding law
open Completes (toAll Session Outcome Fits expected)
open LowerBounds.Exact (plainWorld law fixedHash)
open Runs (Scene MayBatch joinedTo)

section Ideal
variable {E : Scene} {st : E.St} {q : BatchReq E.Γ.N} {named : ℕ → Vec 6 ℤ} {α β : Type}
/-- A batch that is named and joined goes on, and nothing is signed or given on the way. -/
theorem serve_go (h : MayBatch st q named) : ∃ s₁ : E.St, ∃ s₂ : Held E.ρ → E.St,
    (∀ (α : Type) (K : Completes.Driver E.Γ E.ρ α), (Completes.ask E.Γ E.ρ (.name q) >>= fun _ =>
      toAll E.Γ E.ρ E.C q.prep (.join · st.batches.length) >>= fun _ => K).serve E.host st = K.serve E.host s₁) ∧
    (∀ z, E.host (.inr (.go st.batches.length z named)) s₁ =
      E.vals.go st.batches.length q z named st.values >>= fun x => pure (.done, s₂ x)) ∧
    ∀ x, (s₂ x).given = st.given ∧ (s₂ x).signed = st.signed := by
  set b := st.batches.length
  set s0 : E.St := { st with batches := st.batches ++ [⟨q, false, false, false⟩] }
  have e0 : s0.batches[b]? = some ⟨q, false, false, false⟩ := by simp [s0, b]
  obtain ⟨_, _, e1, rfl⟩ := Runs.ends_put (st := s0) q.prep (.join · b) (fun _ => joinedTo b q) fun j hj s c c' => by
    have may : MayJoin E.Γ s j b q := by
      have := h.join j hj
      unfold MayJoin State.From at this ⊢
      rw [c, c']; exact this
    simp only [Scene.host, Protocol.host, c', e0]
    rw [if_pos ⟨(mem_sdiff.1 hj).2, may⟩, c]; rfl
  set s1 := E.putAll s0 (q.prep \ E.C) fun _ => joinedTo b q
  refine ⟨s1, went s1 b ⟨q, false, false, false⟩, fun α K => ?_, fun z => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [serve_seq, Completes.ask, serve_call]
    erw [pure_bind, e1, pure_bind]
  · have : s1.batches[b]? = some ⟨q, false, false, false⟩ := e0
    simp only [Scene.host, Protocol.host, this]
    exact if_pos ⟨trivial, h.card, fun j hj hc => by rw [Runs.putAll_in (mem_sdiff.2 ⟨hj, hc⟩)]; simp [joinedTo], h.count, h.named⟩
theorem same_const (p : Prog Empty (fun _ => Unit) α) (x : Prog Empty (fun _ => Unit) β) : (p >>= fun _ => x).Same x := by
  induction p using Prog.induction_do with
  | hp => exact .refl _
  | hs _ l k ih => rw [bind_assoc]; exact .trans (.right _ ih) (.sample_const _ _)
  | hc y => exact y.elim
end Ideal

variable {H : Bytes → Out} {Γ : Profile} {G : Program Γ.N} {Δ : Dealing G} {C : Finset (Fin Γ.N)} {cap : ℕ} {a : Rho × Mat} {s : Pair}
  {α β : Type}
variable (H Δ C cap a s) in
/-- The parties over the ideal preparation, with the rule of the dealing. -/
abbrev scene : Scene := ⟨H, Γ, Δ.rule, C, cap, a, s⟩
/-- What the claims on honest runs read of a result and the last state. -/
def seenOf (o : Option Sig) (st : State Γ.N (Held Δ.rule)) : Outcome := (o, {y | y ∈ st.given}, {m | m ∈ st.signed})
theorem view_eq (h : Suits Γ G) (P : Driver Δ α) : view H C cap a s P = law ((fun r => (r.1.1, r.1.2.1, r.2)) <$>
    (P.serve (simSteps H a.2) (firstSim Γ Δ)).serve (scene H Δ C cap a s).host (State.start (Held.empty _))) :=
  (views (plainWorld H fun _ => a.2) Γ G Δ C cap (a, image a.2 s) s α P h).env_law Env.closed
theorem outcome_eq (h : Suits Γ G) (P : Online.Key → Driver Δ (Option Sig)) : outcome H C cap a s P =
    law ((fun r => seenOf r.1.1 r.2) <$> ((P (a, image a.2 s)).serve (simSteps H a.2) (firstSim Γ Δ)).serve
      (scene H Δ C cap a s).host (State.start (Held.empty _))) := by
  rw [outcome, view_eq h, ← LowerBounds.Exact.law_map, Functor.map_map]; rfl

section Batch
variable {st : (scene H Δ C cap a s).St} {q : BatchReq Γ.N} {e : Entering Δ} {d : Desk Δ}
  (may : MayBatch st q (Δ.known e.pieces).named) (h : Open d st.batches.length q) (ties : e.True q)
include may h ties
/-- A batch in rounds with true entries draws its openings, and goes on. -/
theorem serve_prepare (os) : ∃ s₂ : Held Δ.rule → (scene H Δ C cap a s).St,
    ((prepare C st.batches.length q e).serve (simSteps H a.2) (d, os)).serve (scene H Δ C cap a s).host st =
      (sample (openings G q) >>= fun o => (scene H Δ C cap a s).vals.go st.batches.length q (ended a.2 st.batches.length q e o, o)
        (Δ.known e.pieces).named st.values >>= fun x => pure (((.inl .done, o), later a.2 d os st.batches.length q e o .done), s₂ x)) ∧
    (∀ x, (s₂ x).given = st.given ∧ (s₂ x).signed = st.signed) ∧
    ∀ z (β : Type) (K : Completes.Driver Γ Δ.rule β),
      (Completes.batch Γ Δ.rule C st.batches.length q z (Δ.known e.pieces).named >>= fun _ => K).serve (scene H Δ C cap a s).host st =
        (scene H Δ C cap a s).vals.go st.batches.length q z (Δ.known e.pieces).named st.values >>= fun x =>
          (toAll Γ Δ.rule C q.prep (.verdict · st.batches.length true) >>= fun _ => K).serve (scene H Δ C cap a s).host (s₂ x) := by
  obtain ⟨s₁, s₂, e₁, e₂, e₃⟩ := serve_go may
  refine ⟨s₂, ?_, e₃, fun z β K => ?_⟩
  · rw [sim_prepare H a.2 h ties]
    refine (e₁ _ _).trans ?_
    simp only [serve_seq, serve_sample, bind_map_left, Completes.ask, serve_call]
    refine congrArg _ (funext fun o => (congrArg (· >>= _) (e₂ _)).trans ?_)
    simp only [bind_assoc, pure_bind]; rfl
  · simp only [Completes.batch, bind_assoc, pure_bind]
    refine (e₁ _ _).trans ((serve_seq ..).trans ((congrArg (· >>= _) ((serve_call ..).trans (e₂ _))).trans ?_))
    simp only [bind_assoc, pure_bind]
/-- The batch is the batch of the ideal preparation if its openings let the first parts give output, and else the coordinator stops. -/
theorem same_batch (m : ℕ) (os) (next : Driver Δ (Option Sig)) :
    ((fun r => seenOf r.1.1 r.2) <$> ((batch C st.batches.length q m e next).serve (simSteps H a.2) (d, os)).serve
      (scene H Δ C cap a s).host st).Same (sample (openings G q) >>= fun o => if o.UpTo G st.batches.length q m then
        (fun r => seenOf r.1.1 r.2) <$> (Completes.batch Γ Δ.rule C st.batches.length q (ended a.2 st.batches.length q e o, o)
          (Δ.known e.pieces).named >>= fun _ => next.serve (simSteps H a.2) (later a.2 d os st.batches.length q e o .done)).serve
            (scene H Δ C cap a s).host st
      else pure (seenOf none st)) := by
  obtain ⟨s₂, e₁, e₂, e₃⟩ := serve_prepare may h ties os
  rw [batch, serve_seq, serve_seq, e₁]
  simp only [bind_assoc, pure_bind, map_bind, true_and]
  refine .right _ fun o => ?_
  split_ifs with c
  · simp only [sim_outer_seq H a.2 (quiet_toAll (x := (.verdict · st.batches.length true)) q.prep fun _ => rfl)]
    exact .of_eq (by erw [e₃, map_bind])
  · simp only [serve_pure, map_pure, seenOf, e₂]
    exact same_const _ _
end Batch

variable {x : Session Γ Δ.rule} {k m g : ℕ} {e : Entering Δ}
theorem open_first : Open (firstSim Γ Δ).1 0 (x.first k g) :=
  ⟨rfl, rfl, rfl, fun i y hy c => (c (by cases i <;> simp [partsOf, Session.first] at hy <;> obtain ⟨_, -, rfl⟩ := hy <;> rfl)).elim⟩
theorem names_first : Names 0 (x.first k g) m := fun i y hy _ => by
  cases i <;> simp [partsOf, Session.first, newOf, ← List.map_take, List.take_range] at hy ⊢ <;> obtain ⟨_, h, rfl⟩ := hy <;> exact h
theorem names_second : Names 1 (second x) 1 := fun i y hy e => by
  cases i <;> simp [partsOf, second] at hy <;> subst hy
  exacts [absurd e Nat.zero_ne_one, Nat.one_pos]
/-- The approval and the first batch. -/
theorem same_opening (h : Honest C s x (x.first k g) e) (hc : k ≤ cap) (next : Driver Δ (Option Sig)) :
    ((fun r => seenOf r.1.1 r.2) <$> ((outer (toAll Γ Δ.rule C x.S (.approve · x.msg)) >>= fun _ => batch C 0 (x.first k g) m e next).serve
      (simSteps H a.2) (firstSim Γ Δ)).serve (scene H Δ C cap a s).host (State.start (Held.empty _))).Same
      (sample (openings G (x.first k g)) >>= fun o => if o.UpTo G 0 (x.first k g) m then
        (fun r => seenOf r.1.1 r.2) <$> (toAll Γ Δ.rule C x.S (.approve · x.msg) >>= fun _ =>
          Completes.batch Γ Δ.rule C 0 (x.first k g) (ended a.2 0 (x.first k g) e o, o) x.named >>= fun _ =>
            next.serve (simSteps H a.2) (later a.2 (firstSim Γ Δ).1 (fun _ => none) 0 (x.first k g) e o .done)).serve
              (scene H Δ C cap a s).host (State.start (Held.empty _))
      else pure (none, ∅, ∅)) := by
  obtain ⟨_, _, e₁, rfl⟩ := Runs.ends_approve (E := scene H Δ C cap a s) x.S x.msg (State.start (Held.empty _))
  have F := h.fits
  rw [sim_outer_seq H a.2 (quiet_toAll _ fun _ => rfl)]
  simp only [serve_seq _ (toAll ..), e₁, pure_bind, h.named]
  refine (same_batch (h.named ▸ Runs.mayBatch_first (Runs.Blank.start.approve _ _) F.sets.1 ⟨F.sets.2.1, F.sets.2.2.1⟩ F.named hc)
    open_first h.ties m _ next).trans (.right _ fun o => .of_eq (if_congr Iff.rfl rfl ?_))
  exact congrArg pure (Prod.ext rfl (Prod.ext (Set.ext fun _ => iff_of_false List.not_mem_nil id)
    (Set.ext fun _ => iff_of_false List.not_mem_nil id)))
theorem law_short (b : ℕ) (r : BatchReq Γ.N) (m : ℕ) (p : Opened → Prog Empty (fun _ => Unit) Outcome) (p') {full : PMF Outcome}
    (h : ∀ o, law (p o) = full) :
    law (sample (openings G r) >>= fun o => if o.UpTo G b r m then p o else p') = unlessShort G b r m full (law p') := by
  rw [LowerBounds.Exact.law_sample_bind]
  exact congrArg _ (funext fun o => by rw [apply_ite law, h])
/-- A run in rounds has the outcome of the run over the ideal preparation, unless the batch is short. -/
theorem outcome_sign (h : Honest C s x (x.first k g) e) (hm : 0 < m) (mk : m ≤ k) (hg : 0 < g) (hc : k ≤ cap) :
    outcome H C cap a s (sign H C · x k m g e) =
      unlessShort G 0 (x.first k g) m (Completes.outcome H C cap a s (Completes.sign H C · x m g)) (pure (none, ∅, ∅)) := by
  rw [outcome_eq h.suits, show (pure (none, ∅, ∅) : PMF Outcome) = law (pure _) from (LowerBounds.Exact.law_pure _).symm]
  refine ((same_opening h hc _).env_law _).trans (law_short _ _ _ _ _ fun o => Eq.trans ?_
    (Runs.law_prefix (E := scene H Δ C cap a s) h.fits hm mk hg hc (ended a.2 0 (x.first k g) e o, o)))
  simp only [serve_map, serve_seq, map_bind, sim_outer H a.2 (quiet_run ..), Functor.map_map]
  rfl
theorem mem_unlessShort {b : ℕ} {r : BatchReq Γ.N} {full stop : PMF Outcome} {o : Outcome}
    (h : o ∈ (unlessShort G b r m full stop).support) : o ∈ full.support ∨ o ∈ stop.support := by
  obtain ⟨y, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  split_ifs at h
  exacts [.inl h, .inr h]
theorem statDist_unlessShort (hG : G.Sound) {b : ℕ} {r : BatchReq Γ.N} (names : Names b r m) (stock : Stocked G r m)
    (full stop : PMF Outcome) : statDist (unlessShort G b r m full stop) full ≤ 7 / 2 ^ 70 := by
  have := statDist_bind_of_bad (openings G r) (f := fun o => if o.UpTo G b r m then full else stop) (f' := fun _ => full)
    {o | ¬ o.UpTo G b r m} fun o _ c => if_pos (not_not.1 c)
  rw [PMF.bind_const] at this
  refine this.trans ?_
  simpa [short] using ENNReal.toReal_mono (by finiteness) (short_le hG names stock)
end ExactSeeds.Proof.Batch
