import Stateless.Steps.Proof.Realizes.HopChain
/-! # An honest proof toward a corrupt second verifier

The prover on a new uniform stream and the simulator make the same calls with one law, under every host, and give the same
levels, coins and first pair. All these calls go to the oracles, so the two sides run in step unless a hidden salt is named. -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open Nunatak.Engine (B32 B64 Stream FinalPair simLevelVals dealer_mask dealer_point_not_node)
open Nunatak.Engine.Check (Twin)
open Nunatak.Engine.Check.Field (pair₁ pair₂)
open Nunatak.Engine.Tools (replay replayRecords extends_refl)

variable {P : Setup} (held : Held P) (salt : B32) (VP : B64) (T₁ T₂ : Side) (pv : P.F.E)
/-- The prover on the stream `st`, with the first verifier's pair. -/
def realTwo (st : Stream P.F) : OnCalls P ((Levels P × Coins P) × FinalPair P.F) := do
  let c ← chain (onCalls held) salt VP (honest T₁ T₂ st pv)
  pure ((c.1, c.2.1), pair₁ P.F T₁.1 T₁.2.1 T₁.2.2 c.2.2 st c.2.1.2)
/-- The simulator on its draws `R`. -/
def fakeTwo (R : Stream P.F) : OnCalls P ((Levels P × Coins P) × FinalPair P.F) := do
  let ms := simLevelVals P.F T₁.1 R
  let c ← chain (onCalls held) salt VP fun _ _ => ms
  let b := pair₂ P.F T₂.1 T₂.2.1 T₂.2.2 c.2.2 ms pv c.2.1.2
  let uh := Nunatak.Engine.Check.streamOf R (Nunatak.Engine.Check.offset T₁.1.sum 4)
  pure ((ms, c.2.1), (uh, uh * b.1 - b.2))
variable {T₁ T₂}
/-- **One law under every host.** -/
theorem real_same_fake (hF : Fine T₁ T₂) (hH : Holds T₁ T₂) :
    (sample (unif (Stream P.F)) >>= realTwo held salt VP T₁ T₂ pv).Same
      (sample (unif (Stream P.F)) >>= fakeTwo held salt VP T₁ T₂ pv) := by
  obtain ⟨-, hfit, hct, hdr⟩ := sizes_of_le hF.2.1
  refine Twin.same ?_
  unfold realTwo fakeTwo
  simp only [chain_eq _ _ _ (causal_honest _ _ _ _), chain_eq _ _ _ (causal_const _), bind_assoc, pure_bind, hF.1]
  refine Twin.bind_const _ fun h₀ => Twin.bind_const _ fun w => ?_
  refine Twin.bind (α := B64 × P.F.Point) fun a₀ => Twin.bind (α := B64 × P.F.Point) fun a₁ =>
    Twin.bind (α := B64 × P.F.Point) fun a₂ => Twin.bind (α := B64 × P.F.Point) fun a₃ =>
    Twin.bind (α := B64 × P.F.Point) fun a₄ => ?_
  obtain ⟨e, he⟩ := dealer_mask P.F T₁.1 hfit (by omega) (fun k hk => (hct k hk).trans (by norm_num)) _ _ _ _ hH (weightSeq w) pv
    ![a₀.2.1, a₁.2.1, a₂.2.1, a₃.2.1, a₄.2.1] (dealer_point_not_node P.F a₄.2)
  have hl (st : Stream P.F) (i : Fin 5) (q : Fin 5 → P.F.E) (hq : ∀ k < i, ![a₀.2.1, a₁.2.1, a₂.2.1, a₃.2.1, a₄.2.1] k = q k) :
      simLevelVals P.F T₁.1 (e st) i = honest T₁ T₂ st pv (weightSeq w) q i := by
    rw [(he st).1]; exact causal_honest T₁ T₂ st pv _ _ _ i hq
  refine Twin.pure e ⟨⟨⟨⟨⟨trivial, fun st => ?_⟩, fun st => ?_⟩, fun st => ?_⟩, fun st => ?_⟩, fun st => ?_⟩ fun st =>
    Prod.ext (Prod.ext (he st).1 rfl) (he st).2
  all_goals exact congrArg _ (hl st _ _ fun k hk => by fin_cases k <;> first | rfl | exact absurd hk (by decide))

variable {held VP} {J : Party} {k₁ k₂ : KeyName}
theorem proveD_two (h₁ : ¬ k₁.HeldBy J) (h₂ : k₂.HeldBy J) (V₀ : B64) : onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂) =
    call (R := Plain.Reply P) (.inr (.proofOne k₁ VP)) >>= fun st => Prod.fst <$>
      (realTwo held (held (.salt k₂ V₀)) VP T₁ T₂ (held (.proofTwo k₂ VP)) st).via (along plainRo) := by
  show (plainDraw J held (.salt k₂ V₀) >>= fun s => plainDraw J held (.proofOne k₁ VP) >>= fun st =>
    plainDraw J held (.proofTwo k₂ VP) >>= fun pv => chain (bare (along plainRo) (plainDraw J held)) s VP (honest T₁ T₂ st pv) >>=
      fun c => pure (c.1, c.2.1)) = _
  rw [plainDraw_held (x := .salt k₂ V₀) h₂, plainDraw_held (x := .proofTwo k₂ VP) h₂, plainDraw_hidden (x := .proofOne k₁ VP) h₁]
  simp only [pure_bind, realTwo, via_bind, via_pure, map_bind, map_pure]
  refine congrArg _ (funext fun st => ?_)
  rw [chain_via held _ _ _ (causal_honest _ _ _ _)]; rfl
theorem simTwo_eq (V₀ : B64) : simTwo held k₁ k₂ V₀ VP T₁ T₂ = pt (.zk VP) >>= fun R =>
    (fun x => (⟨k₁, k₂, V₀, T₁, T₂, x.1.1, x.1.2, x.2⟩ : Proof P)) <$>
      (fakeTwo held (held (.salt k₂ V₀)) VP T₁ T₂ (held (.proofTwo k₂ VP)) R).via pub := by
  simp only [simTwo, fakeTwo, via_bind, via_pure, map_bind, map_pure]
  refine congrArg _ (funext fun R => ?_)
  rw [chain_via held _ _ _ (causal_const _)]; rfl
/-- A table that fixes the prover's run and holds its stream fixes the first verifier's pair. -/
theorem first_of_real (h₁ : ¬ k₁.HeldBy J) {T : PTab P} {st : Stream P.F} (hs : T (.inr (.proofOne k₁ VP)) = some st) {z}
    (e : replay T ((realTwo held salt VP T₁ T₂ pv st).via (along plainRo)) = some z) :
    replay T (onPlain J held (.first k₁ VP z.1.2 T₁)) = some z.2 := by
  simp only [realTwo, via_bind, via_pure, replay_bind_some, replay_pure, Option.some.injEq] at e
  obtain ⟨c, hc, rfl⟩ := e
  have hc' : replay T (chain (bare (along plainRo) (plainDraw J held)) salt VP (honest T₁ T₂ st pv)) = some c := by
    rw [chain_via held _ _ _ (causal_honest _ _ _ _)]; exact hc
  refine replay_bind_some.2 ⟨st, ?_, replay_bind_some.2 ⟨_, (replay_chain (causal_honest _ _ _ _) hc').1, rfl⟩⟩
  rw [plainDraw_hidden (x := .proofOne k₁ VP) h₁, replay_call]; exact hs

theorem twoTied : TwoTied := by
  intro P J held Cl k₁ k₂ V₀ VP T₁ T₂ T g β h₁ h₂ hF hH h hp
  have u := (h.piece (.proof VP)).1 hp
  have left : Cp (fun r r' => r.1 = r'.1.1 ∧ pubOf r.2 = r'.2 ∧ replay r.2 (onPlain J held (.first k₁ VP r'.1.1.2 T₁)) = some r'.1.2 ∧
        InPlain (· = .proof VP) T r.2) (lawWith (ro (Plain.law P)) (onPlain J held (.proveD k₁ k₂ V₀ VP T₁ T₂)) T)
      (lawWith pubHost (sample (unif (Stream P.F)) >>= realTwo held (held (.salt k₂ V₀)) VP T₁ T₂ (held (.proofTwo k₂ VP)))
        (pubOf T)) := by
    rw [proveD_two h₁ h₂, lawWith_call_seq, ro_new _ (u.one k₁), PMF.bind_map, lawWith_sample_seq]
    refine Cp.binds (unif (Stream P.F)) fun st => ?_
    rw [comp_apply, lawWith_map, ← pubOf_draw T (.proofOne k₁ VP) st, ← plain_pub]
    refine Cp.map_left ((Cp.image _ _).weaken fun r hr r' _ e => ?_)
    subst e
    have i := plain_in (A := (· = .proof VP)) _ _ r hr
    refine ⟨rfl, rfl, first_of_real _ _ h₁ (i.ext _ _ (put_self ..)) (replayRecords _ _ _ ?_ r hr),
      (InPlain.draw (u.one k₁) (by rfl) st).trans i⟩
    exact noDraw_via (noDraw_bind (noDraw_chain noDraw_call _ _ (causal_honest _ _ _ _)) fun _ => trivial) noDraw_plainRo
  have right : Cp (fun r r' => Hit g.1 r'.2.T r'.2.C ∨ (r'.1 = ⟨k₁, k₂, V₀, T₁, T₂, r.1.1.1, r.1.1.2, r.1.2⟩ ∧
        Pub g.1.names r.2 r'.2.T r'.2.C ∧ InTabs (· = .proof VP) β r'.2))
      (lawWith pubHost (sample (unif (Stream P.F)) >>= fakeTwo held (held (.salt k₂ V₀)) VP T₁ T₂ (held (.proofTwo k₂ VP)))
        (pubOf T)) (lawWith (base Cl) (simTwo held k₁ k₂ V₀ VP T₁ T₂) β) := by
    rw [simTwo_eq, lawWith_seq (base Cl), pt_new Cl (x := .zk VP) rfl u.zk, PMF.bind_map, lawWith_sample_seq]
    refine Cp.binds (unif (Stream P.F)) fun R => ?_
    rw [comp_apply, lawWith_map]
    have i : InTabs (· = .proof VP) β (after Cl β (.zk VP) R (put β.T (.zk VP) R)) :=
      .pt u.zk (fun _ e => (Option.some.inj e).symm) R _
    refine Cp.map_right ((pub_run Cl g.1 _ (β := after Cl β (.zk VP) R (put β.T (.zk VP) R)) ?_).weaken fun r _ r' hr' e =>
      e.imp id fun e => ⟨by rw [e.1], e.2, i.trans (pub_in Cl _ _ r' hr')⟩)
    exact h.pub.more (fun _ _ => id) i.extT i.extC fun x _ => ⟨rfl, put_ne _ (by simp) _⟩
  rw [real_same_fake held _ VP _ hF hH] at left
  refine (left.trans right).weaken fun r hr r' _ ⟨b, ⟨e₁, e₂, e₃, e₄⟩, e⟩ => ?_
  rcases e with e | ⟨e₅, e₆, e₇⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa only [kept] using e))))
  have hv := replayRecords _ _ T (noDraw_proveD k₁ k₂ V₀ VP T₁ T₂) r hr
  rw [e₅]
  refine .inr ⟨e₁, h.one (.proof VP) e₄ e₇ ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
    fun VP' n => ⟨rfl, ?_⟩⟩ (e₂ ▸ e₆) ⟨fun e => ?_, fun ρ e => ?_⟩⟩
  · have ne : VP' ≠ VP := fun e => n (by rw [e])
    simp only [kept, update_of_ne ne]
  · simp [kept] at e
  · obtain rfl : _ = ρ := by simpa [kept] using e
    exact ⟨e₁ ▸ hv, fun _ => e₃, fun n => absurd h₂ n⟩
end Stateless.Steps.Ops.Hop
