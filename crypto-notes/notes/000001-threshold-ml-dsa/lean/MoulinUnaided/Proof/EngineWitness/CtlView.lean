import MoulinUnaided.Proof.EngineWitness.CtlRun
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) (D : Scene G)

def Plot.before (n : ℕ) : Scene G :=
  if n = 1 then D else if n = 2 then X.s1 j τ D else if n = 3 then X.s2 j τ k D else if n = 6 then X.s4 j τ k D
  else X.s6 j τ k D
def Plot.change (f : Moulin.Engine.Field G) : O := let B := X.before j τ k D f.step; let γ := if f.step = 8 then challenge k.2.2 else 0
  X.ring B γ (mine j τ B γ f.step) f
theorem Plot.before_eq : X.before j τ k D 1 = D ∧ X.before j τ k D 2 = X.s1 j τ D ∧
    X.before j τ k D 3 = X.s2 j τ k D ∧ X.before j τ k D 6 = X.s4 j τ k D ∧ X.before j τ k D 8 = X.s6 j τ k D := by
  simp [Plot.before]
theorem took_rest (n : ℕ) (r : Moulin.Engine.Field G → O) : (took D n r).c1 = D.c1 ∧ (took D n r).c2 = D.c2 ∧ (took D n r).lane = D.lane :=
  ⟨rfl, rfl, rfl⟩
theorem Plot.late : (X.s8 j τ k D).c1 = (X.s6 j τ k D).c1 ∧ (X.s8 j τ k D).c2 = (X.s6 j τ k D).c2 ∧
    (X.s8 j τ k D).lane = (X.s6 j τ k D).lane ∧ (X.s6 j τ k D).c1 = (X.s4 j τ k D).c1 ∧
    (X.s6 j τ k D).c2 = (X.s4 j τ k D).c2 ∧ (X.s6 j τ k D).lane = (X.s4 j τ k D).lane :=
  ⟨(took_rest _ _ _).1, (took_rest _ _ _).2.1, (took_rest _ _ _).2.2, (took_rest _ _ _).1, (took_rest _ _ _).2.1,
    (took_rest _ _ _).2.2⟩
def Static (B D : Scene G) : Prop := B.s = D.s ∧ B.t = D.t ∧ B.L = D.L
theorem Static.took {B D : Scene G} (h : Static B D) (n : ℕ) (r : Moulin.Engine.Field G → O) : Static (Ctl.took B n r) D := h
theorem Static.coin {B D : Scene G} (h : Static B D) (c : Coin1 G) : Static { B with c1 := c } D := h
theorem Static.lane {B D : Scene G} (h : Static B D) (c : Coin2) (l) : Static { B with c2 := c, lane := l } D := h
theorem Plot.static : Static (X.s1 j τ D) D ∧ Static (X.s2 j τ k D) D ∧ Static (X.s3 j τ k D) D ∧
    Static (X.s4 j τ k D) D ∧ Static (X.s6 j τ k D) D ∧ Static (X.s8 j τ k D) D :=
  have h1 : Static (X.s1 j τ D) D := Static.took ⟨rfl, rfl, rfl⟩ _ _
  have h2 : Static (X.s2 j τ k D) D := (h1.took _ _).coin _
  have h3 : Static (X.s3 j τ k D) D := h2.took _ _
  have h4 : Static (X.s4 j τ k D) D := h3.lane _ _
  have h6 : Static (X.s6 j τ k D) D := h4.took _ _
  ⟨h1, h2, h3, h4, h6, h6.took _ _⟩
theorem Static.join {A B D : Scene G} (h : Static A D) (h' : Static B D) : Static A B :=
  ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem Plot.c1_eq : (X.s4 j τ k D).c1 = k.1 ∧ (X.s2 j τ k D).c1 = k.1 ∧ (X.s4 j τ k D).c2 = k.2.1 ∧
    (X.s4 j τ k D).lane = laneOf D k.2.1 (X.ran j τ k D).2.2 := by
  unfold Plot.s4 Plot.s3 Plot.s2 Plot.next took; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Plot.alike (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 8) :
    Alike n (X.before j τ k D n) (X.s8 j τ k D) := by
  have v8 {f : Moulin.Engine.Field G} (h : f.step < 8) := X.V8 j τ k D h.ne
  have v6 {f : Moulin.Engine.Field G} (h : f.step < 6) := (v8 (by omega)).trans (X.V6 j τ k D h.ne)
  have v3 {f : Moulin.Engine.Field G} (h : f.step < 3) := (v6 (by omega)).trans (X.V3 j τ k D h.ne)
  have v2 {f : Moulin.Engine.Field G} (h : f.step < 2) := (v3 (by omega)).trans (X.V2 j τ k D h.ne)
  obtain ⟨b1, b2, b3, b6, b8⟩ := X.before_eq j τ k D
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := X.late j τ k D
  obtain ⟨s1, s2, -, s4, s6, s8⟩ := X.static j τ k D
  have s0 : Static D D := ⟨rfl, rfl, rfl⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · rw [b1]; have h := s0.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => by have := step_cases f; omega, by omega, by omega⟩
  · rw [b2]; have h := s1.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v2 hf).symm, by omega, by omega⟩
  · rw [b3]; have h := s2.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v3 hf).symm, by omega, by omega⟩
  · rw [b6]; have h := s4.join s8
    exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v6 hf).symm, fun _ => (l1.trans l4).symm, fun _ => ⟨(l2.trans l5).symm, (l3.trans l6).symm⟩⟩
  · rw [b8]; have h := s6.join s8; exact ⟨h.1, h.2.1, h.2.2, fun f hf => (v8 hf).symm, fun _ => l1.symm, fun _ => ⟨l2.symm, l3.symm⟩⟩
theorem Plot.fixed : let D8 := X.s8 j τ k D; D8.s = D.s ∧ D8.t = D.t ∧ D8.L = D.L ∧ D8.c1 = k.1 ∧ D8.c2 = k.2.1 ∧
    D8.lane = laneOf D k.2.1 (X.ran j τ k D).2.2 := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := X.late j τ k D
  obtain ⟨c1, -, c2, cl⟩ := X.c1_eq j τ k D
  have h := (X.static j τ k D).2.2.2.2.2
  exact ⟨h.1, h.2.1, h.2.2, l1.trans (l4.trans c1), l2.trans (l5.trans c2), l3.trans (l6.trans cl)⟩
theorem Plot.mine_eq (f : Moulin.Engine.Field G) : let γ := if f.step = 8 then challenge k.2.2 else 0
    mine j τ (X.before j τ k D f.step) γ f.step f = τ.sent (X.s8 j τ k D) j (challenge k.2.2) f := by
  intro γ
  rw [mine, if_pos rfl, sent_congr τ j (X.alike j τ k D _ (step_cases f)) γ le_rfl]
  by_cases h : f.step = 8
  · rw [show γ = challenge k.2.2 from if_pos h]
  · exact sent_gamma τ j _ _ _ h
theorem Plot.back_eq (f : Moulin.Engine.Field G) : let γ := if f.step = 8 then challenge k.2.2 else 0
    X.back j τ (X.before j τ k D f.step) γ f.step f =
      τ.sent (X.s8 j τ k D) j (challenge k.2.2) f + X.change j τ k D f := by
  intro γ
  rw [← X.mine_eq j τ k D f]; rfl
theorem Plot.V_eq (f : Moulin.Engine.Field G) :
    (X.s8 j τ k D).V f = τ.sent (X.s8 j τ k D) j (challenge k.2.2) f + X.change j τ k D f := by
  rw [← X.back_eq j τ k D f]
  rcases step_cases f with h | h | h | h | h
  · rw [X.V8 j τ k D (by omega), X.V6 j τ k D (by omega), X.V3 j τ k D (by omega), X.V2 j τ k D (by omega), h]
    exact took_eq _ _ h
  · rw [X.V8 j τ k D (by omega), X.V6 j τ k D (by omega), X.V3 j τ k D (by omega), h]; exact took_eq _ _ h
  · rw [X.V8 j τ k D (by omega), X.V6 j τ k D (by omega), h]; exact took_eq _ _ h
  · rw [X.V8 j τ k D (by omega), h]; exact took_eq _ _ h
  · rw [h]; exact took_eq _ _ h
theorem cellsOf_congr {B B' : Scene G} (ht : B.t = B'.t) (hV : ∀ p, B.V (.x p) = B'.V (.x p)) : cellsOf B = cellsOf B' := by
  unfold cellsOf Scene.T; simp only [ht, hV]
theorem Plot.cells_eq : cellsOf (X.s3 j τ k D) = cellsOf (X.s8 j τ k D) :=
  have h := X.static j τ k D
  cellsOf_congr (h.2.2.1.join h.2.2.2.2.2).2.1 fun _ =>
    ((X.V8 j τ k D (by simp [Field.step])).trans (X.V6 j τ k D (by simp [Field.step]))).symm
theorem Plot.goes_iff : τ.Goes (X.s6 j τ k D) j (challenge k.2.2) ↔ τ.Goes (X.s8 j τ k D) j (challenge k.2.2) :=
  goes_congr τ j ((X.alike j τ k D 8 (by omega)).mono (by omega)) _
theorem Plot.pr_eq : τ.pr (X.s2 j τ k D) = τ.pr (X.s8 j τ k D) := by
  obtain ⟨-, s2, -, -, -, s8⟩ := X.static j τ k D
  have h := s2.join s8
  exact pr_congr τ h.1 h.2.1 h.2.2 ((X.c1_eq j τ k D).2.1.trans (X.fixed j τ k D).2.2.2.1.symm)
theorem stride_dvd (f : Moulin.Engine.Field G) : f.stride ∣ 16384 := by
  rcases f with l | _ | _ | _ | _ | _ | l | p
  all_goals first | (cases l <;> simp [Field.stride, Relation.stride]) | (cases p <;> simp [Field.stride, Part.stride]) |
    simp [Field.stride]
theorem Plot.shapes (hm : Shaped j (τ.sent (X.s8 j τ k D) j (challenge k.2.2)))
    (h : ∀ f, In f.stride (X.change j τ k D f) ∧ (f.Of j → X.change j τ k D f = 0)) :
    X.Shapes j τ D 0 1 ∧ X.Shapes j τ (X.s1 j τ D) 0 2 ∧ X.Shapes j τ (X.s2 j τ k D) 0 3 ∧
      X.Shapes j τ (X.s4 j τ k D) 0 6 ∧ X.Shapes j τ (X.s6 j τ k D) (challenge k.2.2) 8 := by
  have key (n : ℕ) : X.Shapes j τ (X.before j τ k D n) (if n = 8 then challenge k.2.2 else 0) n := by
    rintro f rfl
    rw [X.back_eq j τ k D f, X.mine_eq j τ k D f]
    exact ⟨In.add (stride_dvd f) (hm f).1 (h f).1, fun hf => by rw [(h f).2 hf, add_zero]⟩
  obtain ⟨b1, b2, b3, b6, b8⟩ := X.before_eq j τ k D
  exact ⟨by have h := key 1; rw [b1] at h; exact h, b2 ▸ key 2, b3 ▸ key 3, b6 ▸ key 6, b8 ▸ key 8⟩
theorem sent_off {B B' : Scene G} (hs : B'.s = B.s) (ht : B'.t = B.t) (hL : B'.L = B.L)
    (hV : ∀ f, (∀ g, f ≠ .cm g) → B'.V f = B.V f) (cu gm) (n : ℕ) (hn : n ≤ 3) (f : Moulin.Engine.Field G) (hf : ∀ g, f ≠ .cm g) :
    mine j { τ with x.cu := cu, x.gm := gm } B' 0 n f = mine j τ B 0 n f := by
  unfold mine
  split_ifs with h
  swap; · rfl
  let B'' : Scene G := { B' with V := B.V }
  refine Eq.trans ?_ (sent_congr τ j (D := B'') (D' := B) (n := 3)
    ⟨hs, ht, hL, fun _ _ => rfl, by omega, by omega⟩ 0 (h ▸ hn))
  have hct : B'.ct = B''.ct := funext fun i => congrArg _ (hV _ fun _ h => by cases h)
  have hΩ : B'.Ω = B''.Ω := funext fun r => congrArg (fun y => rounded Γ (cen QK y)) (hV _ fun _ h => by cases h)
  have hw : ({ τ with x.cu := cu, x.gm := gm } : Tape G).w = τ.w := funext fun p => by cases p <;> rfl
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
  · simp only [Tape.sent, Scene.third, Scene.J, Scene.J0, hct, hΩ, hw]; rfl
  · simp [Field.step] at h; omega
  · simp [Field.step] at h; omega
theorem Plot.lane_apart (h : ∀ B B' m m' f, f.step ≤ 3 → (∀ g, f ≠ .cm g) → B.s = B'.s → B.t = B'.t → B.L = B'.L →
      (∀ f, (∀ g, f ≠ .cm g) → m f = m' f) → X.ring B 0 m f = X.ring B' 0 m' f) (cu gm) :
    (X.s6 j { τ with x.cu := cu, x.gm := gm } k D).lane = (X.s6 j τ k D).lane := by
  set τ' : Tape G := { τ with x.cu := cu, x.gm := gm }
  have step {B B' : Scene G} (hs : B'.s = B.s) (ht : B'.t = B.t) (hL : B'.L = B.L)
      (hV : ∀ f, (∀ g, f ≠ .cm g) → B'.V f = B.V f) (n : ℕ) (hn : n ≤ 3) (f : Moulin.Engine.Field G) (hf : ∀ g, f ≠ .cm g) :
      (X.next j τ' B' 0 n).V f = (X.next j τ B 0 n).V f := by
    by_cases e : f.step = n
    · refine (took_eq _ _ e).trans (Eq.trans ?_ (took_eq _ _ e).symm)
      exact congrArg₂ (· + ·) (sent_off j τ hs ht hL hV cu gm n hn f hf)
        (h _ _ _ _ f (e ▸ hn) hf hs ht hL (sent_off j τ hs ht hL hV cu gm n hn))
    · exact (took_ne _ _ e).trans ((hV f hf).trans (took_ne _ _ e).symm)
  have h1 := step (B := D) (B' := D) rfl rfl rfl (fun _ _ => rfl) 1 (by omega)
  have a := X.static j τ k D; have a' := X.static j τ' k D
  have j1 := a'.1.join a.1; have j2 := a'.2.1.join a.2.1
  have h2 := step j1.1 j1.2.1 j1.2.2 h1 2 (by omega)
  have h3 := step j2.1 j2.2.1 j2.2.2 h2 3 le_rfl
  have hc : cellsOf (X.s3 j τ' k D) = cellsOf (X.s3 j τ k D) :=
    cellsOf_congr (a'.2.2.1.join a.2.2.1).2.1 fun p => h3 (.x p) fun _ h => by cases h
  have ht : X.total j τ' k D = X.total j τ k D := by
    have h1 : D.phase τ'.x = D.phase τ.x := rfl
    have h2 : τ'.hm D = τ.hm D := rfl
    unfold Plot.total; simp only [hc, h1, h2]
  rw [(X.late j τ' k D).2.2.2.2.2, (X.late j τ k D).2.2.2.2.2, (X.c1_eq j τ' k D).2.2.2, (X.c1_eq j τ k D).2.2.2]
  unfold Plot.ran; rw [ht]
theorem Plot.log_eq (f : Moulin.Engine.Field G) (hf : f.step = 1) : (X.log j τ D).1 f = (X.s8 j τ k D).V f ∧
    (X.log j τ D).2.1 f = τ.sent (X.s8 j τ k D) j (challenge k.2.2) f := by
  have h1 := X.back_eq j τ k D f; have h2 := X.mine_eq j τ k D f
  rw [hf] at h1 h2
  exact ⟨h1.trans (X.V_eq j τ k D f).symm, h2⟩
end MoulinUnaided.Engine.Witness.Ctl
