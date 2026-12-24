import MoulinUnaided.Carries.Proof.Honest.CtlRun
import MoulinUnaided.Proof.EngineWitness.CtlView
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) (D : Scene G)

def Plot.beforeC (n : ℕ) : Scene G :=
  if n = 1 then D else if n = 2 then X.s1C j τ D else if n = 3 then X.s2C j τ k D else if n = 6 then X.s4C j τ k D
  else X.s6C j τ k D
def Plot.changeC (f : Moulin.Engine.Field G) : O := let B := X.beforeC j τ k D f.step; let γ := if f.step = 8 then challenge k.2.2 else 0
  X.ring B γ (mineC j τ B γ f.step) f
theorem Plot.before_eqC : X.beforeC j τ k D 1 = D ∧ X.beforeC j τ k D 2 = X.s1C j τ D ∧
    X.beforeC j τ k D 3 = X.s2C j τ k D ∧ X.beforeC j τ k D 6 = X.s4C j τ k D ∧ X.beforeC j τ k D 8 = X.s6C j τ k D := by
  simp [Plot.beforeC]
theorem Plot.lateC : (X.s8C j τ k D).c1 = (X.s6C j τ k D).c1 ∧ (X.s8C j τ k D).c2 = (X.s6C j τ k D).c2 ∧
    (X.s8C j τ k D).lane = (X.s6C j τ k D).lane ∧ (X.s6C j τ k D).c1 = (X.s4C j τ k D).c1 ∧
    (X.s6C j τ k D).c2 = (X.s4C j τ k D).c2 ∧ (X.s6C j τ k D).lane = (X.s4C j τ k D).lane :=
  ⟨(took_rest _ _ _).1, (took_rest _ _ _).2.1, (took_rest _ _ _).2.2, (took_rest _ _ _).1, (took_rest _ _ _).2.1,
    (took_rest _ _ _).2.2⟩
theorem Plot.staticC : Static (X.s1C j τ D) D ∧ Static (X.s2C j τ k D) D ∧ Static (X.s3C j τ k D) D ∧
    Static (X.s4C j τ k D) D ∧ Static (X.s6C j τ k D) D ∧ Static (X.s8C j τ k D) D :=
  have h1 : Static (X.s1C j τ D) D := Static.took ⟨rfl, rfl, rfl⟩ _ _
  have h2 : Static (X.s2C j τ k D) D := (h1.took _ _).coin _
  have h3 : Static (X.s3C j τ k D) D := h2.took _ _
  have h4 : Static (X.s4C j τ k D) D := h3.lane _ _
  have h6 : Static (X.s6C j τ k D) D := h4.took _ _
  ⟨h1, h2, h3, h4, h6, h6.took _ _⟩
theorem Plot.c1_eqC : (X.s4C j τ k D).c1 = k.1 ∧ (X.s2C j τ k D).c1 = k.1 ∧ (X.s4C j τ k D).c2 = k.2.1 ∧
    (X.s4C j τ k D).lane = laneOf D k.2.1 (X.ranC j τ k D).2.2 := by
  unfold Plot.s4C Plot.s3C Plot.s2C Plot.nextC took; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Plot.alikeC (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 8) :
    Alike n (X.beforeC j τ k D n) (X.s8C j τ k D) := by
  have v8 {f : Moulin.Engine.Field G} (h : f.step < 8) := X.V8C j τ k D h.ne
  have v6 {f : Moulin.Engine.Field G} (h : f.step < 6) := (v8 (by omega)).trans (X.V6C j τ k D h.ne)
  have v3 {f : Moulin.Engine.Field G} (h : f.step < 3) := (v6 (by omega)).trans (X.V3C j τ k D h.ne)
  have v2 {f : Moulin.Engine.Field G} (h : f.step < 2) := (v3 (by omega)).trans (X.V2C j τ k D h.ne)
  obtain ⟨b1, b2, b3, b6, b8⟩ := X.before_eqC j τ k D
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := X.lateC j τ k D
  obtain ⟨s1, s2, -, s4, s6, s8⟩ := X.staticC j τ k D
  have s0 : Static D D := ⟨rfl, rfl, rfl⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rw [b1]; have h := s0.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => by have := step_cases f; omega, by omega, by omega⟩
  · rw [b2]; have h := s1.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v2 hf).symm, by omega, by omega⟩
  · rw [b3]; have h := s2.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v3 hf).symm, by omega, by omega⟩
  · rw [b6]; have h := s4.join s8
    exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v6 hf).symm, fun _ => (l1.trans l4).symm, fun _ => ⟨(l2.trans l5).symm, (l3.trans l6).symm⟩⟩
  · rw [b8]; have h := s6.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v8 hf).symm, fun _ => l1.symm, fun _ => ⟨l2.symm, l3.symm⟩⟩
theorem Plot.fixedC : let D8 := X.s8C j τ k D; D8.s = D.s ∧ D8.t = D.t ∧ D8.L = D.L ∧ D8.c1 = k.1 ∧ D8.c2 = k.2.1 ∧
    D8.lane = laneOf D k.2.1 (X.ranC j τ k D).2.2 := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := X.lateC j τ k D
  obtain ⟨c1, -, c2, cl⟩ := X.c1_eqC j τ k D
  have h := (X.staticC j τ k D).2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2, l1.trans (l4.trans c1), l2.trans (l5.trans c2), l3.trans (l6.trans cl)⟩
theorem Plot.mine_eqC (f : Moulin.Engine.Field G) : let γ := if f.step = 8 then challenge k.2.2 else 0
    mineC j τ (X.beforeC j τ k D f.step) γ f.step f = τ.sentC (X.s8C j τ k D) j (challenge k.2.2) f := by
  intro γ
  rw [mineC, if_pos rfl, sent_congrC τ j (X.alikeC j τ k D _ (step_cases f)) γ le_rfl]
  by_cases h : f.step = 8
  · rw [show γ = challenge k.2.2 from if_pos h]
  · exact sent_gammaC τ j _ _ _ h
theorem Plot.back_eqC (f : Moulin.Engine.Field G) : let γ := if f.step = 8 then challenge k.2.2 else 0
    X.backC j τ (X.beforeC j τ k D f.step) γ f.step f =
      τ.sentC (X.s8C j τ k D) j (challenge k.2.2) f + X.changeC j τ k D f := by
  intro γ
  rw [← X.mine_eqC j τ k D f]; rfl
theorem Plot.V_eqC (f : Moulin.Engine.Field G) :
    (X.s8C j τ k D).V f = τ.sentC (X.s8C j τ k D) j (challenge k.2.2) f + X.changeC j τ k D f := by
  rw [← X.back_eqC j τ k D f]
  rcases step_cases f with h | h | h | h | h
  · rw [X.V8C j τ k D (by omega), X.V6C j τ k D (by omega), X.V3C j τ k D (by omega), X.V2C j τ k D (by omega), h]
    exact took_eq _ _ h
  · rw [X.V8C j τ k D (by omega), X.V6C j τ k D (by omega), X.V3C j τ k D (by omega), h]; exact took_eq _ _ h
  · rw [X.V8C j τ k D (by omega), X.V6C j τ k D (by omega), h]; exact took_eq _ _ h
  · rw [X.V8C j τ k D (by omega), h]; exact took_eq _ _ h
  · rw [h]; exact took_eq _ _ h
theorem Plot.cells_eqC : τ.slots (X.s2C j τ k D) j = τ.slots (X.s8C j τ k D) j :=
  slots_alike τ j ((X.before_eqC j τ k D).2.2.1 ▸ X.alikeC j τ k D 3 (by omega))
theorem Plot.goes_iffC : τ.GoesC (X.s6C j τ k D) j (challenge k.2.2) ↔ τ.GoesC (X.s8C j τ k D) j (challenge k.2.2) :=
  goes_congrC τ j ((X.alikeC j τ k D 8 (by omega)).mono (by omega)) _
theorem Plot.pr_eqC : τ.pr (X.s2C j τ k D) = τ.pr (X.s8C j τ k D) := by
  obtain ⟨-, s2, -, -, -, s8⟩ := X.staticC j τ k D
  have h := s2.join s8
  exact pr_congr τ h.1 h.2.1 h.2.2 ((X.c1_eqC j τ k D).2.1.trans (X.fixedC j τ k D).2.2.2.1.symm)
theorem Plot.shapesC (hm : Shaped j (τ.sentC (X.s8C j τ k D) j (challenge k.2.2)))
    (h : ∀ f, In f.stride (X.changeC j τ k D f) ∧ (f.Of j → X.changeC j τ k D f = 0)) :
    X.ShapesC j τ D 0 1 ∧ X.ShapesC j τ (X.s1C j τ D) 0 2 ∧ X.ShapesC j τ (X.s2C j τ k D) 0 3 ∧
      X.ShapesC j τ (X.s4C j τ k D) 0 6 ∧ X.ShapesC j τ (X.s6C j τ k D) (challenge k.2.2) 8 := by
  have key (n : ℕ) : X.ShapesC j τ (X.beforeC j τ k D n) (if n = 8 then challenge k.2.2 else 0) n := by
    rintro f rfl
    rw [X.back_eqC j τ k D f, X.mine_eqC j τ k D f]
    exact ⟨In.add (stride_dvd f) (hm f).1 (h f).1, fun hf => by rw [(h f).2 hf, add_zero]⟩
  obtain ⟨b1, b2, b3, b6, b8⟩ := X.before_eqC j τ k D
  exact ⟨by have h := key 1; rw [b1] at h; exact h, b2 ▸ key 2, b3 ▸ key 3, b6 ▸ key 6, b8 ▸ key 8⟩
theorem term_off {B B' : Scene G} (hs : B'.s = B.s) (ht : B'.t = B.t) (hL : B'.L = B.L)
    (hV : ∀ f, (∀ g, f ≠ .cm g) → B'.V f = B.V f) (cu gm) : let τ' : Tape G := { τ with x.cu := cu, x.gm := gm }
    τ'.term B' j = τ.term B j ∧ τ'.slots B' j = τ.slots B j := by
  let B'' : Scene G := { B' with V := B.V }
  have a : Alike 3 B'' B := ⟨hs, ht, hL, fun _ _ => rfl, by omega, by omega⟩
  have hct : B'.ct = B''.ct := funext fun i => congrArg _ (hV _ fun _ h => by cases h)
  have hΩ : B'.Ω = B''.Ω := funext fun r => congrArg (fun y => rounded Γ (cen QK y)) (hV _ fun _ h => by cases h)
  have hw : ({ τ with x.cu := cu, x.gm := gm } : Tape G).w = τ.w := funext fun p => by cases p <;> rfl
  have e : ({ τ with x.cu := cu, x.gm := gm } : Tape G).term B' j = τ.term B'' j := funext fun p => by
    simp only [Tape.term, Scene.term, Scene.J, Scene.J0, hct, hΩ, hw]; rfl
  refine ⟨e.trans (term_alike τ j a), Eq.trans ?_ (slots_alike τ j a)⟩
  unfold Tape.slots
  rw [e]; rfl
theorem sent_offC {B B' : Scene G} (hs : B'.s = B.s) (ht : B'.t = B.t) (hL : B'.L = B.L)
    (hV : ∀ f, (∀ g, f ≠ .cm g) → B'.V f = B.V f) (cu gm) (n : ℕ) (hn : n ≤ 3) (f : Moulin.Engine.Field G) (hf : ∀ g, f ≠ .cm g) :
    mineC j { τ with x.cu := cu, x.gm := gm } B' 0 n f = mineC j τ B 0 n f := by
  unfold mineC
  split_ifs with h
  swap; · rfl
  let B'' : Scene G := { B' with V := B.V }
  refine Eq.trans ?_ (sent_congrC τ j (D := B'') (D' := B) (n := 3)
    ⟨hs, ht, hL, fun _ _ => rfl, by omega, by omega⟩ 0 (h ▸ hn))
  rcases f with l | _ | _ | _ | g | p | l | p
  · cases l
    case ko r =>
      show cut 41 (B'.V (.kb r) * _ + B'.V (.ka r) * _ + _ + _ - _ + _) - _ =
        cut 41 (B.V (.kb r) * _ + B.V (.ka r) * _ + _ + _ - _ + _) - _
      rw [hV (.kb r) (fun _ h => by cases h), hV (.ka r) (fun _ h => by cases h)]; rfl
    case cl c => simp [Field.step] at h; omega
    all_goals rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl (hf g)
  · simp only [Tape.sentC, (term_off j τ (B := B'') (B' := B') rfl rfl rfl hV cu gm).1]; rfl
  · simp [Field.step] at h; omega
  · simp [Field.step] at h; omega
theorem Plot.lane_apartC (h : ∀ B B' m m' f, f.step ≤ 3 → (∀ g, f ≠ .cm g) → B.s = B'.s → B.t = B'.t → B.L = B'.L →
      (∀ f, (∀ g, f ≠ .cm g) → m f = m' f) → X.ring B 0 m f = X.ring B' 0 m' f) (cu gm) :
    (X.s6C j { τ with x.cu := cu, x.gm := gm } k D).lane = (X.s6C j τ k D).lane := by
  set τ' : Tape G := { τ with x.cu := cu, x.gm := gm }
  have step {B B' : Scene G} (hs : B'.s = B.s) (ht : B'.t = B.t) (hL : B'.L = B.L)
      (hV : ∀ f, (∀ g, f ≠ .cm g) → B'.V f = B.V f) (n : ℕ) (hn : n ≤ 3) (f : Moulin.Engine.Field G) (hf : ∀ g, f ≠ .cm g) :
      (X.nextC j τ' B' 0 n).V f = (X.nextC j τ B 0 n).V f := by
    by_cases e : f.step = n
    · refine (took_eq _ _ e).trans (Eq.trans ?_ (took_eq _ _ e).symm)
      exact congrArg₂ (· + ·) (sent_offC j τ hs ht hL hV cu gm n hn f hf)
        (h _ _ _ _ f (e ▸ hn) hf hs ht hL (sent_offC j τ hs ht hL hV cu gm n hn))
    · exact (took_ne _ _ e).trans ((hV f hf).trans (took_ne _ _ e).symm)
  have h1 := step (B := D) (B' := D) rfl rfl rfl (fun _ _ => rfl) 1 (by omega)
  have a := X.staticC j τ k D; have a' := X.staticC j τ' k D
  have j1 := a'.1.join a.1; have j2 := a'.2.1.join a.2.1
  have h2 := step j1.1 j1.2.1 j1.2.2 h1 2 (by omega)
  have hc : τ'.slots (X.s2C j τ' k D) j = τ.slots (X.s2C j τ k D) j := (term_off j τ j2.1 j2.2.1 j2.2.2 h2 cu gm).2
  have ht : X.totalC j τ' k D = X.totalC j τ k D := by
    have h1 : D.phase τ'.x = D.phase τ.x := rfl
    unfold Plot.totalC; simp only [hc, h1]
  rw [(X.lateC j τ' k D).2.2.2.2.2, (X.lateC j τ k D).2.2.2.2.2, (X.c1_eqC j τ' k D).2.2.2, (X.c1_eqC j τ k D).2.2.2]
  unfold Plot.ranC; rw [ht]
theorem Plot.log_eqC (f : Moulin.Engine.Field G) (hf : f.step = 1) : (X.logC j τ D).1 f = (X.s8C j τ k D).V f ∧
    (X.logC j τ D).2.1 f = τ.sentC (X.s8C j τ k D) j (challenge k.2.2) f := by
  have h1 := X.back_eqC j τ k D f; have h2 := X.mine_eqC j τ k D f
  rw [hf] at h1 h2
  exact ⟨h1.trans (X.V_eqC j τ k D f).symm, h2⟩
end MoulinUnaided.Engine.Witness.Ctl
