import Common.Hops.Proof.LawVia
/-! # Composes: a composed layer runs as one layer under the other -/
noncomputable section
namespace Common.Hop
open Classical Function
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ β γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {V : Z → Type} {V₀ : Z₀ → Type}

theorem aside_down (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) β) :
    aside ν p = (down ν p fun _ => none).bind fun r => .ret r.1 := by rw [aside, serve_keeps]; rfl
/-- The layer's host as a relay from the state s. -/
def relayAt (L : Layer I' R' α' I'' R'' α'') (s : L.σ) : Relay R' R'' := ⟨L.σ, L.Z, L.V, L.ν, s, L.host⟩
variable (L : Layer I' R' α' I'' R'' α'') (ν₀ : (z : Z₀) → PMF (V₀ z))
theorem inner_eq (s : L.σ) : L.inner V₀ = (relayAt L s).inner V₀ := by funext y t; rcases y with x | z <;> rfl
/-- Code with private oracles under a relay's host, with both tables kept below. -/
theorem down_relay (W : Relay R' R'') (u : Prog (Q' ⊕ Z₀) (Two R' V₀) β) (F : β × W.σ → Side (Two V₀ W.V) → Prog Q'' R'' γ)
    (s T₀ T) : ((down (laws ν₀ W.ν) (u.serve (W.inner V₀) s) (beside T₀ T)).bind fun r => F r.1 r.2) =
      (down W.ν ((down ν₀ u T₀).serve W.answer s) T).bind fun r => F (r.1.1.1, r.1.2) (beside r.1.1.2 r.2) := by
  induction u generalizing s T₀ T with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s T₀ T)
  | ask y k ih =>
    rcases y with x | z
    · rw [down_inner_call, Law.bind_assoc]
      refine Eq.trans ?_ (congrArg (Prog.bind · _) (down_bind W.ν (W.answer x s) _ T)).symm
      rw [Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1.1 r.1.2 T₀ r.2)
    · cases e : T₀ z with
      | some v => rw [down_some _ k e, down_inner_some W ν₀ k s T e]; exact ih v s T₀ T
      | none => rw [down_none _ k e, down_inner_none W ν₀ k s T e]; exact congrArg _ (funext fun v => ih v s _ T)
theorem down_inner (u : Prog (Q' ⊕ Z₀) (Two R' V₀) β) (F : β × L.σ → Side (Two V₀ L.V) → Prog Q'' R'' γ) (s T₀ T) :
    ((down (laws ν₀ L.ν) (u.serve (L.inner V₀) s) (beside T₀ T)).bind fun r => F r.1 r.2) =
      (down L.ν ((down ν₀ u T₀).serve L.host s) T).bind fun r => F (r.1.1.1, r.1.2) (beside r.1.1.2 r.2) := by
  rw [inner_eq L s]; exact down_relay ν₀ (relayAt L s) u F s T₀ T
theorem run_comp (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (A : I → Prog Q R α) (i : I'') :
    (L.comp L').run A i = L'.run (L.run A) i := by
  have body (j : I') (t : L'.σ) : ((fun r => (r.1.1, r.1.2, r.2)) <$> (L.first j).serve (L'.inner L.V) t >>= fun y =>
      (A y.1).serve (L.comp L').host y.2 >>= fun r => (L.comp L').last r.1 r.2) =
      (L.first j >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2).serve (L'.inner L.V) t >>=
        fun r => right (L'.last r.1 r.2) := by
    refine (Law.map_bind ..).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (Law.serve_bind ..)).symm)
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (Law.bind_assoc ..).symm
    refine (congrArg (Prog.bind · _) (Law.serve_serve ..)).trans ((Law.map_bind ..).trans ?_)
    exact Eq.trans (Law.bind_assoc ..).symm (congrArg (Prog.bind · fun r => right (L'.last r.1 r.2))
      (Law.serve_bind ((A y.1.1).serve L.host y.1.2) (fun r => L.last r.1 r.2) y.2)).symm
  have left : (L.comp L').run A i = aside (laws L.ν L'.ν) (right (L'.first i) >>= fun y =>
      (L.first y.1 >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2).serve (L'.inner L.V) y.2 >>=
        fun r => right (L'.last r.1 r.2)) :=
    congrArg (aside (laws L.ν L'.ν)) ((Law.bind_assoc ..).trans (congrArg _ (funext fun y => body y.1 y.2)))
  rw [left, Layer.run, aside_down, aside_down, ← beside_none]
  refine (congrArg (Prog.bind · _) (down_bind ..)).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (down_bind ..)).symm)
  rw [down_right, Law.map_bind, Law.bind_assoc, Law.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  refine (congrArg (Prog.bind · _) (down_bind ..)).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (down_bind ..)).symm)
  rw [Law.bind_assoc, Law.bind_assoc, down_inner L' L.ν _ fun r T => (down _ (right (L'.last r.1 r.2)) T).bind fun r => .ret r.1,
    Layer.run, aside_down, Law.serve_bind, down_bind, Law.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  rw [down_right]
  exact Law.map_bind ..
theorem composes : Composes := fun _ _ _ _ _ _ _ _ _ _ _ _ L L' A => funext (run_comp L L' A)
end Common.Hop
