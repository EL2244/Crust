import Graupel.Keygen.Links.Proof.Plan
/-! # The real game is the program over the real key store -/
noncomputable section
namespace Graupel.Keygen.Links.Counts
open Classical Finset Function Common Common.Threshold Whole
open Common.Channels (win)

theorem serve_below {Q Q' Q'' α β σ τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (abs : σ × τ → ρ)
    {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {h : (x : Q') → τ → Prog Q'' R'' (R' x × τ)} {k : (x : Q) → ρ → Prog Q'' R'' (R x × ρ)}
    (e : ∀ x u, (fun r => (r.1.1, abs (r.1.2, r.2))) <$> (g x u.1).serve h u.2 = k x (abs u))
    {l : α × σ → Prog Q' R' β} {l' : α × ρ → Prog Q'' R'' β} (e' : ∀ r t, Prod.fst <$> (l r).serve h t = l' (r.1, abs (r.2, t)))
    (p : Prog Q R α) (s : σ) (t : τ) : Prod.fst <$> (p.serve g s >>= l).serve h t = p.serve k (abs (s, t)) >>= l' := by
  rw [← serve_abs abs (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve h u.2)
    (fun x u => by rw [Functor.map_map, e]), serve_seq, serve_serve_pair, _root_.map_bind, bind_map_left, bind_map_left]
  simp only [e']
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
theorem below_oracles {α : Type} (p : Prog Oracle Oracle.Ans α) (w : Ring Λ) : (onOracles Λ p).serve (below Λ N C) w =
    (·, w) <$> p.via fun x => (.ask (.inl (.inl (.inl x))) .ret : Base Λ _) := by
  rw [onOracles, serve_via, ← serve_still]; rfl
theorem below_closing (f : Forgery types) (s : Floor Λ T N F) (w : Ring Λ) :
    Prod.fst <$> (closing Λ T N F f s).serve (below Λ N C) w = (wire Λ T N C loads F).last f (s, w) := by
  rw [closing, serve_map, below_oracles, Functor.map_map, Functor.map_map]; rfl
theorem below_front (x : Call Λ T N F) (b : Bool) (s : Floor Λ T N F) (w : Ring Λ) :
    (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (upper Λ T N C loads F (.inl x) (b, s)).serve (below Λ N C) w =
      (fun r => (r.1, b, r.2)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$> (front Λ T N C loads F x s).serve (below Λ N C) w := by
  rw [upper, serve_map, Functor.map_map, Functor.map_map]
theorem below_atop (A : Adversary Λ T N C loads F) :
    Prod.fst <$> (atop A).serve (below Λ N C) (.init Λ) = opened A := by
  refine serve_below (fun u : (Bool × Floor Λ T N F) × Ring Λ => (u.1.1, u.1.2, u.2)) (k := (wire Λ T N C loads F).ideal N C)
    (l := fun r => closing Λ T N F r.1 r.2.2) (g := upper Λ T N C loads F) (h := below Λ N C)
    (l' := fun r => (wire Λ T N C loads F).last r.1 r.2.2) (fun x ⟨⟨b, f⟩, w⟩ => ?_) (fun r w => below_closing r.1 r.2.2 w) (A ()) _ _
  rcases x with x | σ
  · exact below_front x b f w
  · cases b <;> rfl
theorem _root_.Graupel.Keygen.Links.opens : Opens := fun Λ T N C loads E F A => by
  refine (congrArg (fun p => (Env.random _).law p True) (below_atop A).symm).trans ((Env.law_true ..).trans ?_)
  refine (mean_pure _ _).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
end Graupel.Keygen.Links.Counts
