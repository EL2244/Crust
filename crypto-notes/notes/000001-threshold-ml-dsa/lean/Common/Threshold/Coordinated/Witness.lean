import Common.Threshold.Coordinated.Main
/-! # A control: a network that forges reaches a signature

The signers of this scheme hold no secret and say nothing. A network that inverts the key's function hands the coordinator a valid
signature. So `Model.Reaches` on a scheme with this coordinator has content only for a network whose code the claim prints. -/
noncomputable section
namespace Common.Threshold.Coordinated.Mute
open Classical Function Common Common.Threshold
variable {K V : Type} [Nonempty V] (f : V → K) (x₀ : V)

abbrev ty (K V : Type) : Types := { Id := Unit, Card := Unit, Pub := K, Key := K, Msg := Unit, Sig := V }
/-- Mute signers: no machine holds a secret, and each step says nothing. A signature is a preimage of the key under f. -/
@[reducible] def mute : Scheme (ty K V) Empty fun _ => Unit where
  In := Empty
  Out := Unit
  State := Unit
  setup := pure (f x₀, fun _ => (), ())
  card _ i := i
  given pub h := h.key = pub
  coins := .pure ()
  step _ _ _ _ s := pure (((), []), s)
  ideal _ _ x _ := x.elim
  verify _ k _ σ := pure (f σ = k)
def form : (mute f x₀).Forming V := ⟨(), fun _ _ x => pure (some x)⟩
def req (k : K) : Request (ty K V) := ⟨⟨k, ⟨1, {()}, 0⟩⟩, {()}, (), ()⟩
/-- The network gets one approval and inverts f itself. It does not read x₀. -/
def net : Adversary (mute f x₀) (Delivery (ty K V) V) := fun (pub, _) => do
  let _ ← call (Move.step (S := mute f x₀) () 0 (.inl (.sign (req pub))))
  pure ⟨⟨(req pub).share, (), 1⟩, req pub, invFun f pub⟩
def M : Model (mute f x₀) := .static fun _ => 0

theorem mute_reaches : ((M f x₀).coordinated (form f x₀)).Reaches Env.closed ∅ ((form f x₀).deliver (net f x₀)) 0 := by
  refine le_trans ?_ (coordinator_delivers _ _ _ _ _ (form f x₀) (M f x₀) Env.closed ∅ (net f x₀) fun _ _ _ _ _ => rfl)
  have inv : f (invFun f (f x₀)) = f x₀ := invFun_eq ⟨x₀, rfl⟩
  have g : (M f x₀).game ∅ ((M f x₀).servable (form f x₀)) (net f x₀) = .draw (.pure ()) fun _ => .ret True := by
    have live : (M f x₀).Live ⟨f x₀, [.step () 1 (.inl (.coordinate (req (f x₀)))) () [], .step () 0 (.inl (.sign (req (f x₀)))) () []]⟩ true
        ⟨(req (f x₀)).share, (), 1⟩ (req (f x₀)) := by
      have cl : ∀ c, Log.Clean (S := mute f x₀) ⟨f x₀, [.step () 1 (.inl (.coordinate (req (f x₀)))) () [], .step () 0 (.inl (.sign (req (f x₀)))) () []]⟩ c :=
        fun c => ⟨⟨(), rfl, trivial⟩, fun ⟨_, _, h⟩ => by simp [Log.Corrupt] at h⟩
      refine ⟨by simp [Log.Corrupt], ⟨(), [], by simp⟩, ⟨by simp [req], by simp [req], fun c _ _ => ⟨.inl rfl, ?_, ⟨(), rfl, 0, (), [], by simp⟩, ?_⟩, .inl rfl⟩,
        ?_, ⟨.inl rfl, fun h r => ?_⟩, .first⟩
      · rintro ⟨_, _, _, _, _, _, m, e⟩
        simp at m
        rcases m with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at e
      · intro x hx; cases hx
      · have e : ∀ (p : Unit → Prop) [DecidablePred p], (∀ c, ¬ p c) → Finset.filter p {()} = ∅ := fun p _ h => Finset.filter_eq_empty_iff.2 fun c _ => h c
        unfold Model.Fitting
        show _ < 1 ∧ _ ≤ 0
        erw [e _ fun c h => h (cl c)]
        simp
      · have : h = (req (f x₀)).share := by
          induction r with
          | first => rfl
          | next _ a _ => obtain ⟨_, a⟩ := a; simp [Log.Party, Log.Started] at a
        subst this
        simp [Model.Fit, Model.Honest, M, Model.static, req, Log.Party, Log.Corrupt]
    have a : (M f x₀).answer (.step () 0 (.inl (.sign (req (f x₀))))) ⟨⟨f x₀, []⟩, fun _ => (), ()⟩ =
        .draw (.pure ()) fun _ => .ret (some ((), []), ⟨⟨f x₀, [.step () 0 (.inl (.sign (req (f x₀)))) () []]⟩, fun _ => (), ()⟩) := by
      rw [Model.answer, if_pos ⟨by simp [Log.Corrupt], trivial, by simp [Log.Started]⟩]; rfl
    show (((M f x₀).answer (.step () 0 (.inl (.sign (req (f x₀))))) ⟨⟨f x₀, (∅ : Finset Unit).toList.map .corrupt⟩, fun _ => (), ()⟩).bind _).bind _ = _
    rw [Finset.toList_empty, List.map_nil, a]
    refine congrArg (Prog.draw _) (funext fun _ => ?_)
    show (M f x₀).servable (form f x₀) ⟨⟨(req (f x₀)).share, (), 1⟩, req (f x₀), invFun f (f x₀)⟩ ⟨⟨f x₀, [.step () 0 (.inl (.sign (req (f x₀)))) () []]⟩, fun _ => (), ()⟩ = _
    have fin : (form f x₀).finish (f x₀) (req (f x₀)) (invFun f (f x₀)) = pure (.signature (invFun f (f x₀))) := by
      show Prog.ret (if f (invFun f (f x₀)) = f x₀ then Note.signature (τ := ty K V) (invFun f (f x₀)) else Note.abort) = _
      rw [if_pos inv]; rfl
    simp only [Model.servable, fin, pure_bind]
    refine congrArg Prog.ret (eq_true ⟨inv, by simp, trivial, live⟩)
  unfold Model.adv Env.Pr Env.law
  rw [g]
  simp [Env.closed, Env.fixed, lawWith, PMF.map]
end Common.Threshold.Coordinated.Mute
