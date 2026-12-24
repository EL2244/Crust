import MoulinUnaided.Carries.Proof.Honest.Calm
import MoulinUnaided.Carries.Proof.Honest.Copy
import MoulinUnaided.Carries.Proof.Honest.Decl
import MoulinUnaided.Carries.Proof.Honest.Own
import MoulinUnaided.Proof.EngineWitness.Pad
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset MoulinUnaided.Engine.Witness.Calm
open scoped ENNReal
variable {G : Setup} {α β σ : Type} {exact : Bool}

variable (v : Body G → Fin 192 → Cell → Fq)
attribute [local irreducible] unif taped drawn family in
theorem lifts_namedC (D : Scene G) (g : Coin) (v : Party G → Body G → Fin 192 → Cell → Fq) :
    honestRunC D g (fun j => .mk (naming (v j) (do D.partyC j (← drawn j) : Steps G _).run)) =
      (lawD false (family taped)).bind fun τ => (PMF.uniformOfFintype (Party G → Fin 3 → Coins G)).bind fun c =>
        honestRunC D g fun j => .mk (naming (v j) ((τ j).replayC D j ∅ (c j)).run) := by
  let q (j : Party G) : PartyProg G (Tape G × (Fin 3 → Coins G)) := taped j >>= fun τ => (τ, ·) <$> unif (Fin 3 → Coins G)
  have hq (j) : Quiet (q j) := (quiet_taped j).bind fun _ => (Quiet.unif _).map _
  let f (j : Party G) (x : Tape G × (Fin 3 → Coins G)) : PartyProg G (Option (Kept G)) :=
    (if j ∈ D.t.old then (.mk (naming (v j) (x.1.replayC D j ∅ x.2).run) : Steps G _) else newcomer j (D.t.to.getD 0)).run
  have h1 (j) : Same false (if j ∈ D.t.old then (.mk (naming (v j) (do D.partyC j (← drawn j) : Steps G _).run) : Steps G _)
      else newcomer j (D.t.to.getD 0)).run (q j >>= f j) := by
    by_cases hj : j ∈ D.t.old
    · simp only [f, if_pos hj]
      show Same false (naming _ _) (q j >>= fun x => naming (v j) (x.1.replayC D j ∅ x.2).run)
      rw [← naming_quiet_bind _ (hq j), ← run_pair (taped j) (unif (Fin 3 → Coins G)) fun τ c => τ.replayC D j ∅ c]
      exact same_naming _ fun σ h u => (copiedC G D j false σ h u).symm
    · simp only [f, if_neg hj]
      exact (Same.drop (hq j) _).symm
  refine (lawD_together_same _ _ _ h1).trans ((lawD_together_quiet _ _ 31 q hq f).trans ?_)
  rw [lawD_family_pair, PMF.bind_bind]
  exact congrArg _ (funext fun τ => PMF.bind_map _ _ _)

section
variable (τ : Tape G) (D : Scene G) (j : Party G) (p : O)
theorem binds_padC (γ : O) (z : Moulin.Engine.Part G → O) :
    D.Binds {j} 1 γ (({ τ with pad := p } : Tape G).sentC D j γ) z ↔ D.Binds {j} 1 γ (τ.sentC D j γ) z :=
  binds_of_fields D γ _ _ z fun l _ hk => ⟨sent_padC τ j D γ p (by
    rcases l with _ | _ | _ | _ | r | _
    case ko => exact absurd rfl (hk r)
    all_goals simp [Field.step]), sent_padC τ j D γ p (by simp [Field.step])⟩
theorem goes_padC (γ : O) : ({ τ with pad := p } : Tape G).GoesC D j γ ↔ τ.GoesC D j γ :=
  and_congr .rfl (and_congr .rfl (and_congr .rfl (binds_padC τ D j p γ _)))
theorem step_padC (γ : O) {n : ℕ} (hn : n ≠ 2) :
    (fun f : Moulin.Engine.Field G => if f.step = n then ({ τ with pad := p } : Tape G).sentC D j γ f else 0) =
      fun f => if f.step = n then τ.sentC D j γ f else 0 := funext fun f => by
  split_ifs with h
  exacts [sent_padC τ j D γ p (h ▸ hn), rfl]
attribute [local irreducible] cell uncell cen pos near cut E2 Scene.proj Scene.J Scene.digits Scene.shows program
  Scene.exchange Scene.keeps Scene.term Scene.weigh Scene.Ξ Scene.map Scene.Binds Scene.answer Scene.err Scene.E6 Scene.E7 size challenge
  opening Moulin.Engine.Inner co tau six Scene.first Tape.sentC in
theorem replay_padC (skip : Set Test) (c : Fin 3 → Coins G) :
    ({ τ with pad := p } : Tape G).replayC D j skip c = τ.replayC D j skip c := by
  unfold Tape.replayC
  simp only [step_padC τ _ j p _ (show 1 ≠ 2 by omega), step_padC τ _ j p _ (show 3 ≠ 2 by omega),
    step_padC τ _ j p _ (show 6 ≠ 2 by omega), step_padC τ _ j p _ (show 8 ≠ 2 by omega), binds_padC]
  rfl
end

theorem paddedC : PaddedC := by
  refine ⟨padOf_onto, fun G t L n g v hG ht hF hP hv => ?_⟩
  let D (s : Crs G) : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
  obtain ⟨P, h0, hc⟩ : ∃ P : Body G → Party G → O, (∀ b, ∑ j ∈ t.old, P b j = 0) ∧ ∀ b j, Cong QK (padOf (v j b)) (P b j) :=
    ⟨fun b => evened t.old fun i => padOf (v i b), fun _ => sum_evened (old_nonempty hG ht) _, fun b => cong_evened (hv b)⟩
  obtain ⟨B, hB⟩ : ∃ B : Crs G → (Party G → FirstDraws G) → Body G, ∀ s x, openedC (D s) x = B s x := ⟨_, fun _ _ => rfl⟩
  let W (s : Crs G) (τ : Party G → Tape G) (j : Party G) : Tape G := { τ j with pad := P (B s fun i => (τ i).x) j }
  refine completes_ofC W (fun _ _ _ => rfl) (fun s τ j D γ => goes_padC _ _ _ _ _) declinesC g hG ht hF _ _
    (fun s => lifts_namedC (D s) g v) fun s hs τ hτ c out ho hall => ?_
  have h : Witness.Calm.EvenC ⟨W s τ, c, g⟩ (D s) := ⟨ownRC, sums_hold, ⟨hG, ht, ⟨hF, n, hP⟩, rfl, rings_string hs⟩,
    fun j _ => (ranged_family rangedOf hτ j).toSized.padded _, h0 _⟩
  have e := h.named_eq (skip := ∅) (v := v) (fun j _ => by rw [hB]; exact hc _ j) (by simp) (by simp)
  rw [outcomeC, show (Crew.ran ⟨W s τ, c, g⟩ (D s)).1 = some out from ho, Option.elim_some,
    if_pos fun j hj => pass_of_goesC (hall j hj)] at e
  refine ⟨_, Eq.trans ?_ e, h.settled out⟩
  simp only [W, replay_padC]
end MoulinUnaided.Engine.Witness
