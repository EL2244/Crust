import MoulinUnaided.Carries.Witness.EngineParty
import MoulinUnaided.Proof.EngineWitness.CopyMember
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {exact : Bool}

section
variable (τ : Tape G) (D : Scene G) (j : Party G) (γ : O)
theorem step_oneC : (fun f : Moulin.Engine.Field G => if f.step = 1 then τ.sentC D j γ f else 0) = D.first τ.x := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
theorem step_threeC : (fun f : Moulin.Engine.Field G => if f.step = 3 then τ.sentC D j γ f else 0) = fun
    | .x p => D.digits j (τ.term D j) p
    | _ => 0 := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
theorem step_sixC : (fun f : Moulin.Engine.Field G => if f.step = 6 then τ.sentC D j γ f else 0) = fun
    | .line (.cl c) => pos (Relation.cl (G := G) c).mod (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)
    | .tau l => tau (D.map τ.mask + τ.noise) l | _ => 0 := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
theorem step_eightC : (fun f : Moulin.Engine.Field G => if f.step = 8 then τ.sentC D j γ f else 0) =
    fun | .z (.rk i e) => τ.z γ (.rk i e) | .z .ck => τ.z γ .ck | _ => 0 := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
attribute [local irreducible] pos low strand tau in
theorem binds_sentC {D₀ D₁ : Scene G} (h₀ : D₀.s = D.s ∧ D₀.t = D.t) (h₁ : D₁.s = D.s ∧ D₁.t = D.t) {m : Moulin.Engine.Field G → O}
    (z : Moulin.Engine.Part G → O) (hl : ∀ l, (∀ c, l ≠ .cl c) → m (.line l) = 0) (ht : ∀ l, m (.tau l) = tau (D₁.map τ.mask + τ.noise) l) :
    D.Binds {j} 1 γ (τ.sentC D j γ) z ↔ D.Binds {j} 1 γ (D₀.first τ.x + m) z := by
  refine binds_of_fields D γ _ _ z fun l hc hk => ?_
  rw [Pi.add_apply, Pi.add_apply, hl l hc, ht]
  obtain ⟨s, t, _⟩ := D; obtain ⟨s₀, t₀, _⟩ := D₀; obtain ⟨s₁, t₁, _⟩ := D₁
  obtain ⟨rfl, rfl⟩ := h₀; obtain ⟨rfl, rfl⟩ := h₁
  rcases l with _ | _ | _ | _ | r | c
  iterate 4
    refine ⟨?_, ?_⟩
    · rw [add_zero]; rfl
    · rw [show Scene.first _ τ.x 0 (.tau _) = 0 from rfl, zero_add]
      exact tau_congr (congrArg (· + τ.noise _) rfl)
  · exact absurd rfl (hk r)
  · exact absurd rfl (hc c)
end

attribute [local irreducible] cell uncell cen pos near E2 Scene.proj Scene.J Scene.digits Scene.shows program
  Scene.exchange Scene.keeps Scene.term Scene.weigh Scene.Ξ Scene.map Scene.Binds Scene.answer Scene.err Scene.E6 Scene.E7 size challenge
  opening Moulin.Engine.Inner family elt unif secrets drawn interval draw co tau six Scene.first Quiet
theorem member_delayC (D : Scene G) (j : Party G) (x : FirstDraws G) : Delay exact (later exact j) (tosses G exact)
    (fun a c => (joined x a).replayC D j ∅ ![c.1, c.2.1, c.2.2.1]) (D.partyC j x) := by
  unfold Tape.replayC Scene.partyC Scene.frontC later tosses
  refine .assoc (.fly (fun a c => congrArg (fun m => ({ body.ring := m } : Sent G)) (step_oneC _ _ _ _)) fun r1 V1 => ?_)
  refine .assoc (.left (quiet_sixOf (.draw _)) fun ga => ?_)
  refine .assoc (.right (.unif _) fun c0 => ?_)
  refine .assoc (.fly (fun a c => ?_) fun r2 V2 => ?_)
  · rfl
  refine .assoc (.test (fun a c => by simp) ?_)
  refine .assoc (.left (.unif _) fun u => ?_)
  refine .assoc (.left (.family fun _ => .elt _ (.draw _)) fun pm => ?_)
  unfold Scene.productsC
  refine .assoc (.assoc (.test (fun a c => (or_iff_right id).trans .rfl) ?_))
  refine .assoc (.fly (fun a c => ?_) fun r3 V3 => ?_)
  · exact congrArg (fun m => ({ body := { ring := m, pr := _, cells := _ }, echo := _ } : Sent G)) (step_threeC _ _ _ _)
  refine .assoc (.test (fun a c => (or_iff_right id).trans .rfl) (.pure ?_))
  unfold Scene.middle
  refine .assoc (.assoc (.bind (fun a c => rfl) fun ⟨out, h, seen⟩ => ?_))
  rcases out with _ | out
  · exact .done fun a c => by simp
  refine .assoc (.right (.unif _) fun c1 => ?_)
  refine .assoc (.bind (fun a c => rfl) fun c2 => .pure (.pure ?_))
  refine .left (.secrets _ _) fun ⟨mw, me⟩ => ?_
  unfold Front.back
  refine .test (fun a c => (or_iff_right id).trans .rfl) ?_
  refine .left (quiet_sixOf (.cube _)) fun cu => .left (quiet_sixOf (.draw _)) fun gb => ?_
  refine .fly (fun a c => congrArg (fun m => ({ body.ring := m } : Sent G)) (step_sixC _ _ _ _)) fun r6 V6 => ?_
  refine .right (.unif _) fun c3 => .bind (fun a c => rfl) fun g => ?_
  refine .test (fun a c => (or_iff_right id).trans .rfl) ?_
  unfold Scene.finish
  refine .assoc (.test (fun a c => (or_iff_right id).trans ?_) ?_)
  · refine binds_sentC _ _ _ _ (D₀ := D) (D₁ := ?D) ?_ ?_ _ (fun l hc => ?_) fun l => ?b
    case b => rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    rcases l with _ | _ | _ | _ | _ | c
    any_goals rfl
    exact absurd rfl (hc c)
  refine .assoc (.fly (fun a c => congrArg (fun m => ({ body.ring := m } : Sent G)) (step_eightC _ _ _ _)) fun r8 V8 => ?_)
  refine .done fun a c => guards_five ?_ _
  simp only [Scene.E5, Set.mem_empty_iff_false, false_or, and_assoc]
theorem copiedC : CopiedC := by
  intro G D j exact σ h u
  have hc : lawD (G := G) exact (unif (Fin 3 → Coins G)) = (tosses G exact).map fun c => ![c.1, c.2.1, c.2.2.1] := by
    simp only [tosses, lawD_unif]; exact uniform_three
  have hq := quiet_taped j
  have h1 : flows exact h (copyC ∅ D j).run u = (lawD exact (taped j)).bind fun τ =>
      (lawD (G := G) exact (unif (Fin 3 → Coins G))).bind fun c => flows exact h (τ.replayC D j ∅ c).run u := by
    unfold copyC
    rw [liftM_eq, run_lift_bind, flows_quiet_bind h hq]
    refine congrArg _ (funext fun τ => ?_)
    rw [liftM_eq, run_lift_bind, flows_quiet_bind h (Quiet.unif _)]
  rw [h1, lawD_taped, hc, PMF.bind_bind]
  rw [liftM_eq, run_lift_bind, flows_quiet_bind h (Quiet.drawn j)]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_map, ← member_delayC D j x σ h u]
  exact congrArg _ (funext fun a => PMF.bind_map _ _ _)
end MoulinUnaided.Engine.Witness
