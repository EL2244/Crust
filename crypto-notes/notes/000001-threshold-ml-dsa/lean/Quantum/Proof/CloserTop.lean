import Quantum.Proof.CloserBase
import Quantum.Proof.BaseTop
import Quantum.Proof.RationalTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Closer, with the laws of Nearby -/
noncomputable section
namespace Quantum
open Classical Common
open scoped ENNReal
variable {I Q Q' G Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} {η η' : ℝ}
variable {p p' p'' : Prog Q R α}

namespace Nearby
theorem nonneg {μ ν : PMF β} (h : ∀ E : Set β, |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤ η) : 0 ≤ η :=
  (abs_nonneg _).trans (h ∅)
theorem symm (h : Nearby η p p') : Nearby η p' p := fun σ g t E => (abs_sub_comm _ _).trans_le (h σ g t E)
theorem trans (h : Nearby η p p') (h' : Nearby η' p' p'') : Nearby (η + η') p p'' := fun σ g t E =>
  (abs_sub_le _ _ _).trans (add_le_add (h σ g t E) (h' σ g t E))
theorem mono (h : Nearby η p p') (l : η ≤ η') : Nearby η' p p' := fun σ g t E => (h σ g t E).trans l
theorem of_same (h : Same p p') : Nearby 0 p p' := fun σ g t E => by rw [h σ g t, sub_self, abs_zero]
theorem of_alike (h : Alike p p') : Nearby 0 p p' := of_same (same_of_alike h)
theorem refl (p : Prog Q R α) : Nearby 0 p p := of_alike (.refl p)
theorem same_right (h : Nearby η p p') (e : Same p' p'') : Nearby η p p'' := fun σ g t E => e σ g t ▸ h σ g t E
theorem same_left (e : Same p p') (h : Nearby η p' p'') : Nearby η p p'' := fun σ g t E => (e σ g t).symm ▸ h σ g t E
theorem ev (h : Nearby η p p') (g : (x : Q) → σ → PMF (R x × σ)) (t : σ) : Ev (.ofReal η) (lawWith g p t) (lawWith g p' t) :=
  ev_of_abs (h σ g t)
/-- The mean of a test with values in [0, 1] moves by η at most. -/
theorem mean (h : Nearby η p p') (g : (x : Q) → σ → PMF (R x × σ)) (t : σ) (φ : α × σ → ℝ≥0∞) (hφ : ∀ y, φ y ≤ 1) :
    Quantum.mean g p t φ ≤ Quantum.mean g p' t φ + .ofReal η := mean_le (h.ev g t) φ hφ
theorem bind (h : Nearby η p p') (f : α → Prog Q R β) : Nearby η (p >>= f) (p' >>= f) := fun σ g t E => by
  simp only [bind_eq, lawWith_bind]
  exact abs_of_ev (nonneg (h σ g t)) (bind_left (h.ev g t) _) (bind_left (h.symm.ev g t) _) E
theorem after (p : Prog Q R α) {f f' : α → Prog Q R β} (h : ∀ a, Nearby η (f a) (f' a)) : Nearby η (p >>= f) (p >>= f') :=
  fun σ g t E => by
  obtain ⟨r, _⟩ := (lawWith g p t).support_nonempty
  simp only [bind_eq, lawWith_bind]
  have one : ∀ y : α × σ, Ev (.ofReal η) (lawWith g (f y.1) y.2) (lawWith g (f' y.1) y.2) := fun y => (h y.1).ev g y.2
  have two : ∀ y : α × σ, Ev (.ofReal η) (lawWith g (f' y.1) y.2) (lawWith g (f y.1) y.2) := fun y => (h y.1).symm.ev g y.2
  exact abs_of_ev (nonneg (h r.1 σ g t)) (bind_right (lawWith g p t) one) (bind_right (lawWith g p t) two) E
theorem fmap (h : Nearby η p p') (f : α → β) : Nearby η (f <$> p) (f <$> p') := h.bind _
theorem serve (h : Nearby η p p') (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Nearby η (p.serve k s) (p'.serve k s) :=
  fun τ g t E => by
  simp only [lawWith_serve, PMF.toOuterMeasure_map_apply]
  exact h _ _ _ _
theorem aside (ν : (z : Z) → PMF (V z)) {c c' : Prog (Q ⊕ Z) (Two R V) α} (h : Nearby η c c') :
    Nearby η (Common.aside ν c) (Common.aside ν c') := (h.serve _ _).fmap _
theorem relay (W : Relay R RG) (h : Nearby η p p') : Nearby η (W.run p) (W.run p') := aside W.ν ((h.serve _ _).fmap _)
theorem run {K : Keeps R RG} (w : Wrap K I α β) {c c' : I → Prog Q R α} (h : ∀ i, Nearby η (c i) (c' i)) :
    Nearby η (w.run c) (w.run c') := aside K.ν (after _ fun y => ((h y.1).serve _ _).bind _)
end Nearby

/-- Closer for any predicate on routines under which the wrap's host keeps its state. -/
theorem closer_of_stays {K : Keeps R RG} (w : Wrap K I α β) (A : Attacker I Q R α) {c : I → Prog Q R α} {o ok q d h}
    (hA : A.Meets o ok q d h) (hok : ∀ f, ok f → Stays w.host f) (hc : ∀ i, Nearby η (A.shadow i) (c i)) :
    Nearby η (w.run c) (Common.aside K.ν ((A.wrap w).shadow ())) :=
  (Nearby.run w fun i => (hc i).symm).same_right (same_of_alike (wrap_alike w A hA hok fun _ => .refl _))
theorem closer : Closer := fun _ _ _ _ _ _ _ _ w A _ _ _ _ _ _ _ _ _ hw hA hc =>
  closer_of_stays w A hA (fun _ => stays_plain hw.pointwise) hc
/-- A reduction that is Built has, at a program near A, a law near that of its code around A itself. -/
theorem Built.closer {C : Type*} {K : Keeps R RG} {o a k n} {P : C → Prop} {view : C → I → Prog Q R α} {F : C → Prog G RG β}
    (hF : Built K o a k n P view F) : ∃ w : Wrap K I α β, w.Ok o a k ∧ ∀ (A : Attacker I Q R α) c j q d h η, A.Caps o j q d h →
      (∀ i, Nearby η (A.shadow i) (view c i)) → Nearby η (F c) (Common.aside K.ν ((A.wrap w).shadow ())) :=
  let ⟨w, hw, e⟩ := hF
  ⟨w, hw, fun A c j q d h η hA hc => .same_left (e c).1 (Quantum.closer _ _ _ _ _ _ _ _ w A _ o a j k q d h η hw hA hc)⟩
/-- Rational in the words of Nearby, for an adversary with caps and routines that draw nothing. -/
theorem rational_nearby [Nonempty α] (A : Attacker I Q R α) {o ok q d h} (hη : 0 < η) (hA : A.Meets o ok q d h)
    (hok : ∀ f, ok f → NoDraw f) : ∃ (start : A.S.Basis → ℂ) (tree : I → Tree A.S Q R α) (c : I → Common.Coin.Prog Q R α),
      Attacker.Plays ⟨A.S, start, tree⟩ c ∧ (∀ o ok q d h, A.Meets o ok q d h → Attacker.Meets ⟨A.S, start, tree⟩ o ok q d h) ∧
      ∀ i, Nearby η (A.shadow i) (ofCoins (c i)) :=
  let ⟨start, tree, c, m, pl, caps, near⟩ := rational I Q α R A η hη hA.1
  ⟨start, tree, c, pl, fun o ok q d h u => ⟨m, fun i => caps i o ok q d h (u.2 i)⟩, fun i => near i o ok q d h (hA.2 i) hok⟩
end Quantum
