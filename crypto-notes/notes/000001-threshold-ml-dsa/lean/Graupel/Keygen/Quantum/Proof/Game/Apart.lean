import Graupel.Keygen.Quantum.Proof.Game.Core
import Graupel.Keygen.Links.Proof.Top
/-! # The two games have one chance behind the keys

The code for keys passes each call of an oracle on, so a host on the oracles may stand above it or below it. -/
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire

section
variable {Q Q₁ Q₂ Q₃ α β s τ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type}
/-- The program under the host h, without the last state. -/
abbrev closed (h : (x : Q) → τ → Prog Q₁ R₁ (R x × τ)) (t : τ) (p : Prog Q R α) : Prog Q₁ R₁ α := Prod.fst <$> p.serve h t
theorem closed_serve {g₁ : (x : Q) → s → Prog Q₁ R₁ (R x × s)} {h₁ : (x : Q₁) → τ → Prog Q₃ R₃ (R₁ x × τ)}
    {g₂ : (x : Q) → τ → Prog Q₂ R₂ (R x × τ)} {h₂ : (x : Q₂) → s → Prog Q₃ R₃ (R₂ x × s)}
    (e : ∀ x u t, (g₁ x u).serve h₁ t = (fun r => ((r.1.1, r.2), r.1.2)) <$> (g₂ x t).serve h₂ u) (f : α × s → β) (p : Prog Q R α) (u t) :
    closed h₁ t (f <$> p.serve g₁ u) = f <$> (closed g₂ t p).serve h₂ u := by
  rw [closed, closed, serve_map, serve_map]
  erw [WireKeys.square id e p u t]
  simp only [Functor.map_map]; rfl
theorem closed_via {g₁ : (x : Q) → Prog Q₁ R₁ (R x)} {h₁ : (x : Q₁) → τ → Prog Q₃ R₃ (R₁ x × τ)}
    {g₂ : (x : Q) → τ → Prog Q₂ R₂ (R x × τ)} {h₂ : (x : Q₂) → Prog Q₃ R₃ (R₂ x)}
    (e : ∀ x t, (g₁ x).serve h₁ t = (g₂ x t).via h₂) (p : Prog Q R α) (t) : closed h₁ t (p.via g₁) = (closed g₂ t p).via h₂ := by
  rw [closed, closed, serve_via, via_map, via_serve]
  exact congrArg (fun h => Prod.fst <$> p.serve h t) (funext fun x => funext (e x))
end

section
variable {O O' Y Z τ α : Type} {RO : O → Type} {RO' : O' → Type} {RY : Y → Type} {V : Z → Type}
  (h : (z : O) → τ → Prog O' RO' (RO z × τ)) (t : τ)
theorem closed_keeps {β : Type} (ν : (z : Z) → PMF (V z)) (f : α × Tab V → β) (p : Prog (O ⊕ Z) (Two RO V) α) (T) :
    closed h t (f <$> p.serve (keeps ν) T) = f <$> (closed (onLeft h) t p).serve (keeps ν) T := by
  refine closed_serve ?_ f p T t
  rintro (x | z) u t
  · show (h x t >>= fun r => Prog.ret ((r.1, u), r.2)) = _ <$> Prog.serve _ (Prog.via _ (h x t)) u
    induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
  · show _ = _ <$> (keeps ν (.inr z) u >>= _)
    rw [keeps, keeps]; split <;> rfl
theorem closed_aside (ν : (z : Z) → PMF (V z)) (p : Prog (O ⊕ Z) (Two RO V) α) :
    closed h t (aside ν p) = aside ν (closed (onLeft h) t p) := closed_keeps h t ν _ p _
end

section
open KeyChain (Plan sided siding)
variable {O O' τ K₀ K X Y Z α : Type} {RO : O → Type} {RO' : O' → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id)
  [Inhabited Y] [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (h : (z : O) → τ → Prog O' RO' (RO z × τ)) (t : τ) (D : Crossed.Reader π κ σ O RO Z K Y)
theorem closed_gated : closed (onLeft (onLeft h)) t (Crossed.gated party D) = Crossed.gated party (closed (onLeft (onLeft h)) t D) := by
  refine closed_serve ?_ _ D _ t
  rintro ((x | x | ⟨s, a, u, c⟩) | ⟨b, x⟩) T t
  · simp only [Crossed.gate, Prog.serve, onLeft]
    induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
  · rfl
  · show _ = _ <$> (Crossed.gate party _ T >>= _)
    rw [Crossed.gate, Crossed.gate]; split <;> rfl
  · show _ = _ <$> (Crossed.gate party _ T >>= _)
    rw [Crossed.gate, Crossed.gate]; split <;> rfl
theorem closed_real : closed h t (Crossed.real party F₀ F hashed D) = Crossed.real party F₀ F hashed (closed (onLeft (onLeft h)) t D) := by
  rw [Crossed.real, Crossed.real, ← closed_gated]
  refine congrArg (Prog.draw _) (funext fun w => closed_via ?_ _ t)
  rintro ((x | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩) t <;> try rfl
  show h x t >>= Prog.ret = Prog.via _ (Prog.via _ (Prog.via _ (h x t)))
  induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
theorem closed_sided {Q : Type} {R : Q → Type} (p : Prog ((O ⊕ Public κ σ Z) ⊕ Q) (Two (Two RO (Public.Ans κ σ K)) R) α) :
    closed (onLeft h) t (sided F₀ p) = sided F₀ (closed (onLeft (onLeft h)) t p) := by
  refine congrArg (Prog.draw _) (funext fun w => closed_serve ?_ _ p _ t)
  rintro ((x | _ | _ | ⟨j, c, z⟩) | _) T t <;> try rfl
  · simp only [siding, Prog.serve, onLeft]
    induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
  · show _ = _ <$> (siding F₀ w _ T >>= _)
    simp only [siding, KeyChain.publicSide, byOrigin]
    cases slotOf _ j c none
    · rfl
    · simp only [Option.elim, Suite.lookup]; split <;> rfl
theorem closed_judged : closed (onLeft h) t (Crossed.judged party F₀ D) = Crossed.judged party F₀ (closed (onLeft (onLeft h)) t D) := by
  rw [Crossed.judged, Crossed.judged, closed_sided]
  refine congrArg _ (closed_serve ?_ _ D _ t)
  rintro ((x | x | ⟨s, a, u, c⟩) | y) T t
  · simp only [Crossed.judge, Prog.serve, onLeft]
    induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
  · rfl
  · show _ = _ <$> (Crossed.judge party _ T >>= _)
    rw [Crossed.judge, Crossed.judge]; split
    · refine congrArg (Prog.ask _) (funext fun r => ?_)
      simp only [Prog.bind, Prog.via]
      split <;> rfl
    · rfl
  · rfl
theorem closed_apart (p : Crossed.Cutter π O RO Y Prop) :
    closed (onLeft h) t (Crossed.apart p) = Crossed.apart (closed (onLeft h) t p) := by
  refine closed_serve ?_ _ p _ t
  rintro (x | _ | ⟨_, _⟩) T t <;> try rfl
  simp only [Crossed.marking, Prog.serve, onLeft]
  induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
end
section
variable {O O' τ : Type} {RO : O → Type} {RO' : O' → Type} (h : (z : O) → τ → Prog O' RO' (RO z × τ)) (t : τ) {Λ : Tools} (Φ : Rooted Λ)
  (Y : Drawer Λ RO)
theorem closed_derived : closed h t (derived Φ Y) = derived Φ (closed (onLeft h) t Y) := by
  have e : closed (onLeft h) t (rooted Y) = rooted (closed (onLeft h) t Y) := by
    rw [rooted, rooted, closed_aside]
    refine congrArg _ (closed_via ?_ _ t)
    rintro (x | _ | _ | _ | _) t <;> try rfl
    show Prog.via _ (Prog.via _ (h x t)) >>= Prog.ret = Prog.via _ (Prog.via _ (h x t))
    induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
  rw [derived, derived, ← e]
  refine closed_serve ?_ _ _ _ t
  rintro (x | y) T t
  · show (h x t >>= fun r => Prog.ret ((r.1, T), r.2)) = _ <$> Prog.serve _ (Prog.via _ (h x t)) T
    induction h x t <;> first | rfl | exact congrArg (Prog.draw _) (funext ‹_›) | exact congrArg (Prog.ask _) (funext ‹_›)
  · show _ = _ <$> (underKeys Φ.F (.inr y) T >>= _)
    simp only [underKeys, Suite.lookup]; split <;> rfl
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (A : Adversary J loads F Q κ σ)
theorem pr_oracles (p : Prog (Oracles J) (Oracles.Ans J) Prop) :
    (Env.random (Oracles.law J)).Pr p = (Env.random Links.Public.dist).Pr (closed (keeps Raw.law) (fun _ => none) p) :=
  (Counts.pr_aside _ _ (Oracles.law J) (fun _ => rfl) (fun _ => rfl) p).symm
theorem pr_outer (p : Prog (Outer J) (Outer.Ans J) Prop) :
    (Env.random (Outer.law J)).Pr p = (Env.random Links.Outer.dist).Pr (closed (onLeft (keeps Raw.law)) (fun _ => none) p) := by
  rw [← Counts.pr_aside (Oracles.law J) (fun _ => unif _) (Outer.law J) (fun _ => rfl) (fun _ => rfl), pr_oracles, closed_aside]
  exact Counts.pr_aside _ _ Links.Outer.dist (fun _ => rfl) (fun _ => rfl) _
theorem apart_eq : (Env.random (Outer.law J)).Pr (aside (fun _ => unif Broad)
      (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A)))) =
    (Env.random Links.Outer.dist).Pr (aside (fun _ => unif Broad)
      (Crossed.apart (Crossed.judged party (OnKem.half party G) (Own.reading L n A)))) := by
  rw [pr_outer, closed_aside, closed_apart, closed_judged]
  refine Prog.Same.pr (.map (.serve (.map (.serve ?_ _ _) _) _ _) _) _
  exact Prog.Same.sample_right _ fun w _ => .map (.serve (.map (.serve (reading_same L n A).symm _ _) _) _ _) _
theorem ties : Ties := fun T N C R J loads E F Q L n K₀ κ σ _ _ _ party G Φ A => by
  rw [forgery, pr_oracles, closed_derived, real, closed_real]
  refine Prog.Same.pr (.map (.serve (.map (.serve (.via ?_ _) _ _) _) _ _) _) _
  exact Prog.Same.sample_right _ fun w _ => .via (.map (.serve (reading_same L n A).symm _ _) _) _
end Graupel.Keygen.Quantum.Game
