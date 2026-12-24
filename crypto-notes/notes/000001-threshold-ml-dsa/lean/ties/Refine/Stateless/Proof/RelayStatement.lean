import Refine.Stateless.Proof.RelayNine
/-!
# The relay answers steps 6 to 9 as the evaluators' steps on bytes do

Against the model's parties on the true values, each move of steps 6 to 9 of Statement.Relay gives the reply of the honest
evaluator's step of Statement.Messages, in the setting of that evaluator, and the model's book gains at least the cookies
on the facts that the relay reports.
-/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece cOf)
open Refine.Nunatak (H)
open nunatak_stateless (Abort)

variable {a s J n Z key F κ} (T : Truth s J n key F κ) {k : ℕ} {p : Passed} {N : Notes} {b : Book}
  (hk : N.passed[k]? = some p) (G : Good a s key F κ p N b)
include T hk G

theorem answer_step6 (h : p.s.model.E₂ ≠ J) : semB a s J key F κ (answer a (image a.2 s) J n Z (.step6 k)) N b =
    pure ((.ok (settingAt a s J key F κ p p.s.model.E₂).step6, N), b) := by
  have hS : p.s.model ∈ b.passed := G.passed
  simp [semB, answer, passedAt, heard6, hk, h]
  rw [sem_bind, sem_need, sem_pureHost, respond_step6, if_pos ⟨hS, h⟩]
  simp only [pure_bind, sem_pure]
  exact congrArg (fun x => (pure ((Except.ok x, N), b) : world.Prog ((Except (Option Abort) Bytes × Notes) × Book)))
    (bytes6_send6 T G h)

theorem answer_step7 (h : p.s.model.E₁ ≠ J) (m6 : Slice U8) :
    let L := settingAt a s J key F κ p p.s.model.E₁
    let mu := muAt a (image a.2 s) p.s
    ∃ b', semB a s J key F κ (answer a (image a.2 s) J n Z (.step7 k m6)) N b = pure (match L.step7
      (heard a s J key F κ p (bytes m6.val)) with
      | .error e => ((.error (some e), N), b')
      | .ok y => ((.ok (y.1, y.2.1.map (Z.report mu p.s.model.E₁)), N.told mu p.s.model.E₁ y.2.1), b')) ∧
    Gains b b' p.s.model.E₁ (label mu) (((L.step7 (heard a s J key F κ p (bytes m6.val))).toOption).elim [] (·.2.1)) := by
  intro L mu
  let C : Ctx := ⟨a, s, J, n, key, F, κ, p⟩
  have start := sem_passedAt (C := C) (b := b) hk (·.E₁) h
  cases hr : C.L₁.refusal (C.read6 (bytes m6.val)) with
  | some e =>
    rw [show L.step7 _ = _ from step7_refused (C := C) _ hr]
    refine ⟨b, ?_, rfl, rfl, fun _ x => x, fun _ x => by cases x⟩
    exact (sem_bind_ok _ _ _ start).trans (sem_bind_error _ _ _ (seven_refused (C := C) T G h _ hr))
  | none =>
    obtain ⟨o, ho, -⟩ := step7_taken (C := C) T G h _ hr
    rw [show L.step7 _ = _ from ho]
    refine ⟨_, (sem_bind_ok _ _ _ start).trans (sem_bind_ok _ _ _ (seven_taken (C := C) T G h _ hr)), ?_⟩
    exact ⟨rfl, rfl, Set.subset_union_left, fun f hf => mem_give _ _ _ (told7_facts (C := C) _ hf)⟩

theorem answer_step8 (h : p.s.model.E₂ ≠ J) (m7 : Slice U8) :
    let L := settingAt a s J key F κ p p.s.model.E₂
    let mu := muAt a (image a.2 s) p.s
    ∃ b', semB a s J key F κ (answer a (image a.2 s) J n Z (.step8 k m7)) N b = pure
      (match heard7 a s J key F κ p (bytes m7.val) with
      | none => ((.error none, N), b')
      | some x => match L.step8 x with
        | .error e => ((.error (some e), N), b')
        | .ok y => ((.ok (y.1, y.2.map (Z.report mu p.s.model.E₂)), N.told mu p.s.model.E₂ y.2), b')) ∧
    Gains b b' p.s.model.E₂ (label mu)
      (((heard7 a s J key F κ p (bytes m7.val)).bind fun x => (L.step8 x).toOption).elim [] (·.2)) := by
  intro L mu
  let C : Ctx := ⟨a, s, J, n, key, F, κ, p⟩
  have start := sem_passedAt (C := C) (b := b) hk (·.E₂) h
  obtain ⟨b₁, g₁, h₁⟩ := sem_eight (C := C) T G h (bytes m7.val)
  have G₁ := good_grows (C := C) G g₁
  cases hx : heard7 a s J key F κ p (bytes m7.val) with
  | none =>
    rw [hx] at h₁
    exact ⟨b₁, (sem_bind_ok _ _ _ start).trans (sem_bind_error _ _ _ h₁), g₁.1, g₁.2.1, g₁.2.2, fun _ y => by cases y⟩
  | some x =>
    rw [hx] at h₁
    dsimp only [Option.bind_some]
    cases hr : C.L₂.refusal (read7 C.items [] x) with
    | some e =>
      rw [show L.step8 x = _ from step8_refused (C := C) hr]
      exact ⟨b₁, (sem_bind_ok _ _ _ start).trans (sem_bind_error _ _ _ (h₁.2.trans (eightOn_refused (C := C) T G₁ h h₁.1 hr))),
        g₁.1, g₁.2.1, g₁.2.2, fun _ y => by cases y⟩
    | none =>
      rw [show L.step8 x = _ from step8_taken (C := C) T G h h₁.1 hr]
      refine ⟨_, (sem_bind_ok _ _ _ start).trans (sem_bind_ok _ _ _ (h₁.2.trans (eightOn_taken (C := C) T G₁ h h₁.1 hr))), ?_⟩
      exact ⟨g₁.1, g₁.2.1, g₁.2.2.trans Set.subset_union_left, fun f hf => mem_give _ _ _ (told8_facts (C := C) T G h₁.1 hr hf)⟩

theorem answer_step9 (h : p.s.model.E₁ ≠ J) (m6 m8 : Slice U8) :
    let L := settingAt a s J key F κ p p.s.model.E₁
    let mu := muAt a (image a.2 s) p.s
    let x8 : Option Bytes := if p.s.model.E₂ = J then some (bytes m8.val) else
      (heard7 a s J key F κ p []).bind fun x => ((settingAt a s J key F κ p p.s.model.E₂).step8 x).toOption.map (·.1)
    ∃ b', semB a s J key F κ (answer a (image a.2 s) J n Z (.step9 k m6 m8)) N b = pure
      (match L.step7 (heard a s J key F κ p (bytes m6.val)) with
      | .error e => ((.error (some e), N), b')
      | .ok z => match x8 with
        | none => ((.error none, N), b')
        | some x => match L.step9 z.2.2 x with
          | .error e => ((.error (some e), N), b')
          | .ok y => ((.ok (y.1.map (Z.report mu p.s.model.E₁), y.2), N.told mu p.s.model.E₁ y.1), b')) ∧
    b'.passed = b.passed ∧ b'.approved = b.approved ∧ b.cookies ⊆ b'.cookies ∧
    ∀ z y, L.step7 (heard a s J key F κ p (bytes m6.val)) = .ok z → (x8.map (L.step9 z.2.2)) = some (.ok y) →
      ∀ f ∈ y.1, (p.s.model.E₁, label mu, f.fact) ∈ b'.cookies := by
  intro L mu x8
  let C : Ctx := ⟨a, s, J, n, key, F, κ, p⟩
  have start := sem_passedAt (C := C) (b := b) hk (·.E₁) h
  cases hr : C.L₁.refusal (C.read6 (bytes m6.val)) with
  | some e =>
    rw [show L.step7 _ = _ from step7_refused (C := C) _ hr]
    exact ⟨b, (sem_bind_ok _ _ _ start).trans (sem_bind_error _ _ _ (seven_refused (C := C) T G h _ hr)), rfl, rfl,
      fun _ x => x, fun _ _ x => by cases x⟩
  | none =>
    obtain ⟨o, ho, hmem⟩ := step7_taken (C := C) T G h _ hr
    rw [show L.step7 _ = _ from ho]
    have g₁ := grows_give b C.S.E₁ (label C.mu) (facts7 H C.pk C.t C.V C.S (C.six (bytes m6.val)))
    obtain ⟨b₂, g₂, h₂⟩ := sem_heard8 (C := C) T (good_grows (C := C) G g₁) h Z (bytes m6.val) (bytes m8.val)
    have g := g₁.trans g₂
    have first : semB a s J key F κ (answer a (image a.2 s) J n Z (.step9 k m6 m8)) N b =
        sem C.host (afterSeven C Z (bytes m8.val) ((C.read6 (bytes m6.val)).1, C.seven (bytes m6.val))) N _ :=
      (sem_bind_ok _ _ _ start).trans (sem_bind_ok _ _ _ (seven_taken (C := C) T G h _ hr))
    cases hx : x8 with
    | none =>
      rw [show heard8 C (bytes m8.val) = none from hx] at h₂
      exact ⟨b₂, first.trans h₂, g.1, g.2.1, g.2.2, fun _ _ _ x => by cases x⟩
    | some x =>
      rw [show heard8 C (bytes m8.val) = some x from hx] at h₂
      obtain ⟨b₃, g₃, h₃, hf⟩ := sem_nineOn (C := C) T (good_grows (C := C) G g) h Z
        (six_read (C := C) T G _ hr).2.1 h₂.1 hmem
      refine ⟨b₃, first.trans (h₂.2.trans h₃), (g.trans g₃).1, (g.trans g₃).2.1, (g.trans g₃).2.2, fun z y hz hy => ?_⟩
      rw [← Except.ok.inj hz] at hy
      exact hf y (Option.some.inj hy)

end Refine.Stateless.Code
