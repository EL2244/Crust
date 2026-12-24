import MoulinUnaided.Carries.Witness.EngineParty
import MoulinUnaided.Proof.EngineWitness.OwnSent
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
variable {G : Setup}

variable (τ : Tape G) (j : Party G)
section
variable {s : Crs G} {t : Moulin.Engine.Task G} {L : Layout G} {V V' : Moulin.Engine.Field G → O} {c1 c1' : Coin1 G} {c2 c2' : Coin2}
  {l l' : Fin 3 → Form × Fq}
private theorem e_ct (h : ∀ k, V (.ct k) = V' (.ct k)) :
    (⟨s, t, L, V, c1, c2, l⟩ : Scene G).ct = (⟨s, t, L, V', c1', c2', l'⟩ : Scene G).ct :=
  funext fun k => by simp only [Scene.ct, h]
private theorem e_Ω (h : ∀ r, V (.line (.ko r)) = V' (.line (.ko r))) :
    (⟨s, t, L, V, c1, c2, l⟩ : Scene G).Ω = (⟨s, t, L, V', c1', c2', l'⟩ : Scene G).Ω :=
  funext fun r => by simp only [Scene.Ω, h]
private theorem e_J (h : ∀ k, V (.ct k) = V' (.ct k)) :
    (⟨s, t, L, V, c1, c2, l⟩ : Scene G).J = (⟨s, t, L, V', c1', c2', l'⟩ : Scene G).J := by
  funext sk lk p
  simp only [Scene.J, e_ct (c1' := c1') (c2' := c2') (l' := l') h]
  rfl
private theorem e_J0 (h : ∀ k, V (.ct k) = V' (.ct k)) (h' : ∀ r, V (.line (.ko r)) = V' (.line (.ko r))) :
    (⟨s, t, L, V, c1, c2, l⟩ : Scene G).J0 = (⟨s, t, L, V', c1', c2', l'⟩ : Scene G).J0 := by
  funext p
  simp only [Scene.J0, e_ct (c1' := c1') (c2' := c2') (l' := l') h, e_Ω (c1' := c1') (c2' := c2') (l' := l') h']
  rfl
private theorem e_Ξ (h : ∀ k, V (.ct k) = V' (.ct k)) :
    (⟨s, t, L, V, c1, c2, l⟩ : Scene G).Ξ = (⟨s, t, L, V', c1, c2, l⟩ : Scene G).Ξ := by
  funext c ym v sk lk
  simp only [Scene.Ξ, e_J (c1' := c1) (c2' := c2) (l' := l) h]
  rfl
private theorem e_secret :
    (⟨s, t, L, V, c1, c2, l⟩ : Scene G).secret = (⟨s, t, L, V', c1', c2', l'⟩ : Scene G).secret := by
  funext w x
  cases x <;> rfl
private theorem e_map (h : ∀ k, V (.ct k) = V' (.ct k)) (ha : ∀ r, V (.ka r) = V' (.ka r)) (hb : ∀ r, V (.kb r) = V' (.kb r)) :
    (⟨s, t, L, V, c1, c2, l⟩ : Scene G).map = (⟨s, t, L, V', c1, c2, l⟩ : Scene G).map := by
  funext w x
  rcases x with (i | g | _ | g | r | c)
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Scene.map, Scene.plain, ha, hb]
  · simp only [Scene.map, e_Ξ (c1 := c1) (c2 := c2) (l := l) h, e_secret (c1' := c1) (c2' := c2) (l' := l) (V' := V')]
    rfl
end
theorem term_alike {D D' : Scene G} (h : Alike 3 D D') : τ.term D j = τ.term D' j := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  obtain ⟨hs, ht, hL, hV, -, -⟩ := h
  dsimp only at hs ht hL hV
  subst hs ht hL
  have hct : ∀ k, V (.ct k) = V' (.ct k) := fun k => hV _ (by simp [Field.step])
  funext p
  simp only [Tape.term, Scene.term, e_J (c1' := c1') (c2' := c2') (l' := lane') hct,
    e_J0 (c1' := c1') (c2' := c2') (l' := lane') hct fun r => hV _ (by simp [Field.step])]
  rfl
theorem slots_alike {D D' : Scene G} (h : Alike 3 D D') : τ.slots D j = τ.slots D' j := by
  have e := term_alike τ j h
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  obtain ⟨hs, ht, hL, -, -, -⟩ := h
  dsimp only at hs ht hL
  subst hs ht hL
  unfold Tape.slots
  rw [e]; rfl
theorem sent_congrC {n : ℕ} {D D' : Scene G} (h : Alike n D D') (γ : O) {f : Moulin.Engine.Field G} (hf : f.step ≤ n) :
    τ.sentC D j γ f = τ.sentC D' j γ f := by
  have hX (h3 : 3 ≤ n) := term_alike τ j (h.mono h3)
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  obtain ⟨hs, ht, hL, hV, hc1, hc2⟩ := h
  dsimp only at hs ht hL hV hc1 hc2
  subst hs ht hL
  have hct (h2 : 2 ≤ n) : ∀ k, V (.ct k) = V' (.ct k) := fun k => hV _ (by simp [Field.step]; omega)
  have hka (h2 : 2 ≤ n) : ∀ r, V (.ka r) = V' (.ka r) := fun r => hV _ (by simp [Field.step]; omega)
  have hkb (h2 : 2 ≤ n) : ∀ r, V (.kb r) = V' (.kb r) := fun r => hV _ (by simp [Field.step]; omega)
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x)
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Field.step] at hf
    simp only [Tape.sentC, Scene.plain, hka hf, hkb hf]
  · simp only [Field.step] at hf
    obtain rfl := hc1 hf; obtain ⟨rfl, rfl⟩ := hc2 hf
    simp only [Tape.sentC, e_Ξ (c1 := c1) (c2 := c2) (l := lane) (hct (by omega))]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Field.step] at hf
    simp only [Tape.sentC, hX hf]
    rfl
  · simp only [Field.step] at hf
    obtain rfl := hc1 hf; obtain ⟨rfl, rfl⟩ := hc2 hf
    simp only [Tape.sentC, e_map (c1 := c1) (c2 := c2) (l := lane) (hct (by omega)) (hka (by omega)) (hkb (by omega))]
  · cases x <;> rfl
attribute [local irreducible] cut in
theorem key_eqC (D : Scene G) (γ : O) {p : O} (hp : Cong QK p τ.pad) (f : Moulin.Engine.Field G) :
    τ.key D p f = if f.step = 2 then τ.sentC D j γ f + τ.pad else 0 := by
  by_cases h : ∃ r, f = .line (.ko r)
  · obtain ⟨r, rfl⟩ := h
    refine Eq.trans ?_ (if_pos rfl).symm
    exact (cut_cong 41 ((Cong.refl _ _).add hp)).trans (sub_add_cancel _ _).symm
  · rcases f with (_ | _ | _ | _ | r | _) | _ | _ | _ | _ | _ | _ | _
    any_goals exact (if_neg (by simp [Field.step])).symm
    exact absurd ⟨_, rfl⟩ h
theorem key_zeroC (D : Scene G) (γ : O) (hp : τ.pad = 0) :
    τ.key D (padOf 0) = fun f => if f.step = 2 then τ.sentC D j γ f else 0 := funext fun f => by
  rw [key_eqC τ j D γ (by rw [padOf_zero, hp]; exact Cong.refl _ _), hp, add_zero]
theorem sent_padC (D : Scene G) (γ p : O) {f : Moulin.Engine.Field G} (hf : f.step ≠ 2) :
    ({ τ with pad := p } : Tape G).sentC D j γ f = τ.sentC D j γ f := by
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x)
  case line.ko => exact absurd rfl hf
  case z => cases x <;> rfl
  all_goals rfl
theorem sent_gammaC (D : Scene G) (γ γ' : O) {f : Moulin.Engine.Field G} (hf : f.step ≠ 8) : τ.sentC D j γ f = τ.sentC D j γ' f := by
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x) <;> try rfl
  cases x <;> first | rfl | exact absurd rfl hf
theorem sent_answersC (D D' : Scene G) (γ : O) {f : Moulin.Engine.Field G} (hf : f.step = 8) : τ.sentC D j γ f = τ.sentC D' j γ f := by
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x) <;> simp [Field.step] at hf
  cases x <;> rfl
theorem sent_eqC {D D' : Scene G} (h : Alike 6 D D') (γ : O) : τ.sentC D j γ = τ.sentC D' j γ := by
  funext f
  rcases step_cases f with hf | hf | hf | hf | hf
  · exact sent_congrC τ j h γ (by omega)
  · exact sent_congrC τ j h γ (by omega)
  · exact sent_congrC τ j h γ (by omega)
  · exact sent_congrC τ j h γ (by omega)
  · exact sent_answersC τ j D D' γ hf
theorem goes_congrC {D D' : Scene G} (h : Alike 6 D D') (γ : O) : τ.GoesC D j γ ↔ τ.GoesC D' j γ := by
  simp only [Tape.GoesC, pr_congr τ h.s h.t h.L (h.c1 le_rfl), T15_congr τ h, sent_eqC τ j h γ, binds_congr h.s h.t]
end MoulinUnaided.Engine.Witness
