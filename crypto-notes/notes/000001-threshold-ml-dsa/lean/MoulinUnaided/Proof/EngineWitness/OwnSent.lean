import Moulin.Proof.Engine.FactsCong
import MoulinUnaided.Proof.EngineWitness.Plan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
variable {G : Setup}

structure Alike (n : ℕ) (D D' : Scene G) : Prop where
  s : D.s = D'.s
  t : D.t = D'.t
  L : D.L = D'.L
  V : ∀ f : Moulin.Engine.Field G, f.step < n → D.V f = D'.V f
  c1 : 6 ≤ n → D.c1 = D'.c1
  c2 : 6 ≤ n → D.c2 = D'.c2 ∧ D.lane = D'.lane
theorem Alike.mono {n m : ℕ} {D D' : Scene G} (h : Alike n D D') (hm : m ≤ n) : Alike m D D' :=
  ⟨h.s, h.t, h.L, fun f hf => h.V f (hf.trans_le hm), fun h6 => h.c1 (h6.trans hm), fun h6 => h.c2 (h6.trans hm)⟩
variable (τ : Tape G) (j : Party G)
theorem step_cases (f : Moulin.Engine.Field G) : f.step = 1 ∨ f.step = 2 ∨ f.step = 3 ∨ f.step = 6 ∨ f.step = 8 := by
  rcases f with (l | _ | _ | _ | _ | _ | _ | _)
  · cases l <;> simp [Field.step]
  all_goals simp [Field.step]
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
theorem sent_congr {n : ℕ} {D D' : Scene G} (h : Alike n D D') (γ : O) {f : Moulin.Engine.Field G} (hf : f.step ≤ n) :
    τ.sent D j γ f = τ.sent D' j γ f := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  obtain ⟨hs, ht, hL, hV, hc1, hc2⟩ := h
  dsimp only at hs ht hL hV hc1 hc2
  subst hs ht hL
  have hct (h2 : 2 ≤ n) : ∀ k, V (.ct k) = V' (.ct k) := fun k => hV _ (by simp [Field.step]; omega)
  have hka (h2 : 2 ≤ n) : ∀ r, V (.ka r) = V' (.ka r) := fun r => hV _ (by simp [Field.step]; omega)
  have hkb (h2 : 2 ≤ n) : ∀ r, V (.kb r) = V' (.kb r) := fun r => hV _ (by simp [Field.step]; omega)
  have hko (h3 : 3 ≤ n) : ∀ r, V (.line (.ko r)) = V' (.line (.ko r)) := fun r => hV _ (by simp [Field.step]; omega)
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x)
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Field.step] at hf
    simp only [Tape.sent, Scene.plain, hka hf, hkb hf]
  · simp only [Field.step] at hf
    obtain rfl := hc1 hf; obtain ⟨rfl, rfl⟩ := hc2 hf
    simp only [Tape.sent, e_Ξ (c1 := c1) (c2 := c2) (l := lane) (hct (by omega))]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Field.step] at hf
    simp only [Tape.sent, Scene.third, e_J (c1' := c1') (c2' := c2') (l' := lane') (hct (by omega)),
      e_J0 (c1' := c1') (c2' := c2') (l' := lane') (hct (by omega)) (hko hf)]
    rfl
  · simp only [Field.step] at hf
    obtain rfl := hc1 hf; obtain ⟨rfl, rfl⟩ := hc2 hf
    simp only [Tape.sent, e_map (c1 := c1) (c2 := c2) (l := lane) (hct (by omega)) (hka (by omega)) (hkb (by omega))]
  · cases x <;> rfl
theorem cut_cong (k : ℕ) {x y : O} (h : Cong QK x y) : cut k x = cut k y := by
  unfold cut onCo
  congr 1; funext i
  beta_reduce
  rw [show co x i % QK = co y i % QK from (cong_iff _ _ _).1 h i]
attribute [local irreducible] cut in
theorem key_eq (D : Scene G) (γ : O) {p : O} (hp : Cong QK p τ.pad) (f : Moulin.Engine.Field G) :
    τ.key D p f = if f.step = 2 then τ.sent D j γ f + τ.pad else 0 := by
  by_cases h : ∃ r, f = .line (.ko r)
  · obtain ⟨r, rfl⟩ := h
    refine Eq.trans ?_ (if_pos rfl).symm
    exact (cut_cong 41 ((Cong.refl _ _).add hp)).trans (sub_add_cancel _ _).symm
  · rcases f with (_ | _ | _ | _ | r | _) | _ | _ | _ | _ | _ | _ | _
    any_goals exact (if_neg (by simp [Field.step])).symm
    exact absurd ⟨_, rfl⟩ h
theorem key_zero (D : Scene G) (γ : O) (hp : τ.pad = 0) :
    τ.key D (padOf 0) = fun f => if f.step = 2 then τ.sent D j γ f else 0 := funext fun f => by
  rw [key_eq τ j D γ (by rw [padOf_zero, hp]; exact Cong.refl _ _), hp, add_zero]
theorem sent_pad (D : Scene G) (γ p : O) {f : Moulin.Engine.Field G} (hf : f.step ≠ 2) :
    ({ τ with pad := p } : Tape G).sent D j γ f = τ.sent D j γ f := by
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x)
  case line.ko => exact absurd rfl hf
  case z => cases x <;> rfl
  all_goals rfl
theorem sent_gamma (D : Scene G) (γ γ' : O) {f : Moulin.Engine.Field G} (hf : f.step ≠ 8) : τ.sent D j γ f = τ.sent D j γ' f := by
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x) <;> try rfl
  cases x <;> first | rfl | exact absurd rfl hf
theorem sent_answers (D D' : Scene G) (γ : O) {f : Moulin.Engine.Field G} (hf : f.step = 8) : τ.sent D j γ f = τ.sent D' j γ f := by
  rcases f with ((i | g | _ | g | r | c) | k | r | r | g | p | l | x) <;> simp [Field.step] at hf
  cases x <;> rfl
theorem sent_eq {D D' : Scene G} (h : Alike 6 D D') (γ : O) : τ.sent D j γ = τ.sent D' j γ := by
  funext f
  rcases step_cases f with hf | hf | hf | hf | hf
  · exact sent_congr τ j h γ (by omega)
  · exact sent_congr τ j h γ (by omega)
  · exact sent_congr τ j h γ (by omega)
  · exact sent_congr τ j h γ (by omega)
  · exact sent_answers τ j D D' γ hf
theorem pr_congr {D D' : Scene G} (hs : D.s = D'.s) (ht : D.t = D'.t) (hL : D.L = D'.L) (hc : D.c1 = D'.c1) :
    τ.pr D = τ.pr D' := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  dsimp only at hs ht hL hc
  subst hs ht hL hc
  rfl
theorem hm_congr {D D' : Scene G} (ht : D.t = D'.t) (hL : D.L = D'.L) (p : Fin 192) : τ.hm D p = τ.hm D' p := by
  simp only [Tape.hm, ht, hL]
theorem T15_congr {D D' : Scene G} (h : Alike 6 D D') : τ.E3 D ↔ τ.E3 D' := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  obtain ⟨hs, ht, hL, -, hc1, hc2⟩ := h
  dsimp only at hs ht hL hc1 hc2
  subst hs ht hL
  obtain rfl := hc1 le_rfl; obtain ⟨rfl, rfl⟩ := hc2 le_rfl
  exact Iff.rfl
theorem binds_congr {D D' : Scene G} (hs : D.s = D'.s) (ht : D.t = D'.t) (P : Finset (Party G)) (T : ℕ) (γ : O)
    (B : Moulin.Engine.Field G → O) (z : Moulin.Engine.Part G → O) : D.Binds P T γ B z ↔ D'.Binds P T γ B z := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  dsimp only at hs ht
  subst hs ht
  exact Iff.rfl
theorem goes_congr {D D' : Scene G} (h : Alike 6 D D') (γ : O) : τ.Goes D j γ ↔ τ.Goes D' j γ := by
  simp only [Tape.Goes, pr_congr τ h.s h.t h.L (h.c1 le_rfl), T15_congr τ h, sent_eq τ j h γ, binds_congr h.s h.t]
end MoulinUnaided.Engine.Witness
