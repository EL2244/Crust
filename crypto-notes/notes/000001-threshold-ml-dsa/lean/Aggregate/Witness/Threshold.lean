import Aggregate.Witness.Games
/-! Controls for the threshold reading: an encoding exists, the scheme reaches a signature, and the game can be won and
lost. For a general form, reaching a signature is the completeness of its prover, which the form does not hold. -/
noncomputable section
namespace Aggregate.Witness
open Classical Common Common.Threshold Form Silent
set_option linter.unusedSimpArgs false

/-- Keys that are strings of bytes have an injective encoding of requests. -/
theorem encoding : ∃ encode : (ℕ × Finset Bytes) × Finset Bytes × Bytes → Bytes, Function.Injective encode :=
  let ⟨f, hf⟩ := exists_injective_nat ((ℕ × Finset Bytes) × Finset Bytes × Bytes)
  ⟨fun x => List.replicate (f x) 0, fun _ _ h => hf (by simpa using congrArg List.length h)⟩

/-- A form that asserts one message under the one key, for a scheme whose verifier accepts all. -/
abbrev lax : Form (toy True) (noDigest Unit) :=
  ⟨Unit, Bytes, Empty, Unit, plain fun _ (_ : Unit) => True, fun _ => False, fun _ _ _ => True, fun _ _ _ => (),
    fun m => [((), m)], fun _ _ => (), fun _ _ => {()}, fun _ _ _ => (), fun _ _ s => s⟩
variable (encode : (ℕ × Finset Unit) × Finset Unit × Bytes → Bytes) (whole : Bool)
/-- One party with the threshold 1, its request on the empty message, and the aggregate. -/
abbrev holding : Holding (types lax 1) := ⟨(1, {()}), 1, {()}, ()⟩
@[inherit_doc holding] abbrev request : Request (types lax 1) := ⟨holding, {()}, [], ()⟩
@[inherit_doc holding] abbrev aggregate : Bytes × Unit := (text (Γ := toy True) encode whole (1, {()}) {()} [], ())
@[inherit_doc holding] abbrev model : Model (scheme lax 1 encode whole) := .adaptive fun c => c.T - 1

/-- The network that starts the coordinator and the signer, and hands in the aggregate. -/
def network : Threshold.Adversary (scheme lax 1 encode whole) (Session (types lax 1) × Request (types lax 1)) := fun _ =>
  .ask (.step 0 0 (.inl (.coordinate request))) fun _ => .ask (.step 0 1 (.inl (.sign request))) fun _ =>
    .ask (.step 0 0 (.inr (aggregate encode whole))) fun _ => pure (⟨holding, 0, 0⟩, request)
/-- The honest network delivers. A forger of the weak scheme wins, and it does not win after the party has signed. -/
def ThresholdControls : Prop :=
  let E := Env.random fun _ : Empty => unif Unit
  let goal := (model encode whole).unanswered (if whole then 4 else 1)
  (model encode whole).Reaches E ∅ (network encode whole) 0 ∧
  (model encode whole).adv E ∅ goal (fun _ => pure ⟨holding, [], aggregate encode whole⟩) = 1 ∧
  (model encode whole).adv E ∅ goal
    (fun _ => .ask (.step 0 0 (.inl (.sign request))) fun _ => pure ⟨holding, [], aggregate encode whole⟩) = 0

theorem line {w : Log (scheme lax 1 encode whole)} (hw : ∀ i run h c a, ¬ w.Started i run (.reshare h c a)) {b h}
    (hl : (model encode whole).Reach w b holding h) (hh : (model encode whole).Honest w holding ()) : h = holding := by
  induction hl with
  | first => rfl
  | next _ ha ih =>
    subst ih
    obtain ⟨aux, ha⟩ := ha
    cases b
    · obtain ⟨c, -, i, -, run, hs⟩ := ha
      exact (hw _ _ _ _ _ hs).elim
    · simp [Model.Enough, Log.Party, hw, hh] at ha

theorem step_eq (g : Config (scheme lax 1 encode whole)) (run x y log f) (h1 : ¬ g.log.Corrupt 0)
    (h2 : x.isLeft → ∀ t, ¬ g.log.Started 0 run t)
    (h3 : respond (Q := Empty ⊕ Empty) (R := Two (fun _ => Unit) fun _ => Unit) encode whole ()
      (fun _ => .ret (some ())) x = .ret y) :
    wp (((model encode whole).answer (.step 0 run x) g).serve lax.proof.oracle log) f =
      f ((some y, ⟨g.log.add (.step 0 run x y.1 y.2), g.state, ()⟩), log) := by
  have one : ∀ f : Unit → ENNReal, ∑' b, (pure () : PMF Unit) b * f b = f () := fun f => by
    rw [show (pure () : PMF Unit) = .pure () from rfl]; simp
  simp only [Model.answer]
  rw [if_pos ⟨h1, trivial, h2⟩]
  simp only [bind_eq, sample_bind, serve_draw, wp_draw, one]
  erw [h3]
  exact congrArg f (by congr 3; exact Subsingleton.elim _ _)

theorem start_eq {α : Type} (win : Goal (scheme lax 1 encode whole) α) (A c)
    (h : ∀ p st log, wp (((A (p, fun _ => none)).serve (model encode whole).answer ⟨⟨p, []⟩, st, ()⟩).serve
      lax.proof.oracle log) (fun r => wp ((win r.1.1 r.1.2).serve lax.proof.oracle r.2) fun r => ind r.1) = c) :
    (model encode whole).adv (.random fun _ : Empty => unif Unit) ∅ win A = c.toReal := by
  rw [Model.adv, Silent.Proof.random_eq lax.proof]
  simp only [Model.game, Model.play, bind_eq, pure_eq, serve_bind, inside_closed, wp_bind,
    wp_ret, sample_bind, serve_draw, wp_draw, serve_ret, Finset.toList_empty, List.map_nil, Finset.notMem_empty, if_false,
    h, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, wp_const]

theorem thresholdControls : ThresholdControls encode whole := by
  have sign : respond (F := lax) (U := 1) (Q := Empty ⊕ Empty) (R := Two (fun _ => Unit) fun _ => Unit) encode whole ()
      (fun _ => .ret (some ())) (.inl (.sign request)) = .ret (some (), [.release ()]) := by
    simp [respond, Given]
  have protects : ∀ (w : Log (scheme lax 1 encode whole)) b, (∀ i run h c a, ¬ w.Started i run (.reshare h c a)) →
      (model encode whole).Honest w holding () → (model encode whole).Protects w b holding := fun w b h1 h2 =>
    ⟨.inl rfl, fun h hh => by
      cases line encode whole h1 hh h2
      simp only [Model.Fit, Finset.filter_singleton, h2, not_true, if_false]
      exact ⟨Nat.one_pos, le_rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Model.Reaches, start_eq encode whole _ _ 1 fun p st log => ?_]
    · simp
    simp only [network, serve_ask, serve_bind, wp_bind]
    rw [step_eq encode whole _ _ _ _ _ _ (by simp [Log.Corrupt]) (by simp [Log.Started]) rfl,
      step_eq encode whole _ _ _ _ _ _ (by simp [Log.Corrupt, Log.add]) (by simp [Log.Started, Log.add]) sign,
      step_eq encode whole _ _ _ _ _ _ (by simp [Log.Corrupt, Log.add]) (by simp) rfl]
    simp only [pure_eq, serve_ret, wp_ret, Model.delivered, Log.add]
    generalize hw : (⟨p, _⟩ : Log (scheme lax 1 encode whole)) = w
    have hn : w.notes 0 0 = [.signature (aggregate encode whole)] := by subst hw; simp [Log.notes]
    have clean : w.Clean () := by subst hw; simp [Log.Clean, Log.Party, Log.Corrupt]
    have live : (model encode whole).Live w true ⟨holding, 0, 0⟩ request := by
      refine ⟨by subst hw; simp [Log.Corrupt], by subst hw; simp [Log.Started], ⟨by simp, by simp, fun _ _ _ =>
        ⟨.inl rfl, by subst hw; simp [Log.Party, Log.Noted]; rintro _ _ _ _ (⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩) <;> simp,
          ⟨0, rfl, 1, by subst hw; simp [Log.Started]⟩, nofun⟩,
        .inl rfl⟩, ?_, protects _ _ (by subst hw; simp [Log.Started]) ?_, .first⟩
      · simp only [Model.Fitting, Finset.filter_singleton, clean, not_true, if_false]
        exact ⟨Nat.one_pos, le_rfl⟩
      · exact ⟨clean.1, fun ⟨i, h1, h2, _⟩ => clean.2 ⟨i, h1, h2⟩⟩
    simp only [Log.signed, hn, List.mapM_cons, List.mapM_nil, bind_eq, pure_eq, ret_bind, serve_ret, wp_ret]
    exact ind_true ⟨live, _, List.mem_singleton.2 rfl, by simp [signers, Meets]⟩
  · rw [start_eq encode whole _ _ 1 fun p st log => ?_]
    · simp
    simp only [pure_eq, serve_ret, wp_ret, Model.unanswered, Model.forged, Model.valid, bind_eq, ret_bind]
    refine ind_true ⟨⟨by simp [signers, Meets], protects _ _ (by simp [Log.Started]) ?_⟩, fun h hl => ?_⟩
    · simp [Model.Honest, Log.Party, Log.Corrupt]
    · cases hl with
      | first =>
        have few : ∀ P : Unit → Prop, ¬ P () → ¬ (model encode whole).Enough ⟨p, []⟩ holding P := fun P h => by
          simp [Model.Enough, Model.Honest, Log.Party, Log.Corrupt, Finset.filter_singleton, h]
        have none : ∀ r, ¬ Log.Answered (S := scheme lax 1 encode whole) ⟨p, []⟩ () r := by
          simp [Log.Answered, Log.Released, Log.Party, Log.Started]
        cases whole
        · exact few _ fun ⟨r, _, h⟩ => none r h
        · exact fun ⟨r, _, h, _⟩ => few _ (none r) h
      | next _ _ _ hp => simp [Log.Party, Log.Started] at hp
  · rw [start_eq encode whole _ _ 0 fun p st log => ?_]
    · simp
    simp only [serve_ask, serve_bind, wp_bind]
    rw [step_eq encode whole _ _ _ _ _ _ (by simp [Log.Corrupt]) (by simp [Log.Started]) sign]
    simp only [pure_eq, serve_ret, wp_ret, Model.unanswered, Model.forged, Model.valid, bind_eq, ret_bind]
    refine ind_false fun h => h.2 _ .first ?_
    generalize hw : Log.add (S := scheme lax 1 encode whole) ⟨p, []⟩ _ = w
    have did : w.Answered () request :=
      ⟨(), 0, rfl, 0, by subst hw; simp [Log.Started, Log.add], by subst hw; simp [Log.Noted, Log.add]⟩
    have enough : ∀ P : Unit → Prop, P () → (model encode whole).Enough w holding P := fun P h =>
      Finset.card_pos.2 ⟨(), Finset.mem_filter.2 ⟨by simp, .inl h⟩⟩
    cases whole
    · exact enough _ ⟨request, ⟨rfl, rfl⟩, did⟩
    · exact ⟨request, ⟨rfl, rfl⟩, enough _ did, fun _ _ _ => did, fun _ _ _ _ => ⟨by simp, nofun⟩⟩
end Aggregate.Witness
