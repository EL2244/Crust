import Common.Tools.Law
/-! # One distribution as the image of another, with a property of the states that occur -/
noncomputable section
namespace Common
variable {Q α β γ σ τ : Type} {R : Q → Type} {abs : σ → τ}

def Tracks (abs : σ → τ) (I : β → σ → Prop) (p : PMF (β × σ)) (p' : PMF (β × τ)) : Prop :=
  p.map (fun r => (r.1, abs r.2)) = p' ∧ ∀ r ∈ p.support, I r.1 r.2
variable {I I' : β → σ → Prop} {p : PMF (β × σ)} {p' : PMF (β × τ)}
theorem Tracks.pure {b : β} {s : σ} (h : I b s) : Tracks abs I (.pure (b, s)) (.pure (b, abs s)) :=
  ⟨PMF.pure_map .., fun _ hr => (PMF.mem_support_pure_iff _ _).1 hr ▸ h⟩
theorem Tracks.mono (h : Tracks abs I p p') (hI : ∀ r ∈ p.support, I r.1 r.2 → I' r.1 r.2) : Tracks abs I' p p' :=
  ⟨h.1, fun r hr => hI r hr (h.2 r hr)⟩
theorem Tracks.bind {σ' τ' : Type} {abs' : σ' → τ'} {J : γ → σ' → Prop} {f : β × σ → PMF (γ × σ')} {f' : β × τ → PMF (γ × τ')}
    (h : Tracks abs I p p') (hf : ∀ b s, I b s → Tracks abs' J (f (b, s)) (f' (b, abs s))) :
    Tracks abs' J (p.bind f) (p'.bind f') := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [← h.1, PMF.map_bind, PMF.bind_map]
    exact bind_congr_support _ fun r hr => (hf r.1 r.2 (h.2 r hr)).1
  · obtain ⟨z, hz, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (hf z.1 z.2 (h.2 z hz)).2 r hi
theorem Tracks.map {σ' τ' : Type} {abs' : σ' → τ'} {J : γ → σ' → Prop} {f : β × σ → γ × σ'} {f' : β × τ → γ × τ'}
    (h : Tracks abs I p p') (hf : ∀ b s, I b s → f' (b, abs s) = ((f (b, s)).1, abs' (f (b, s)).2) ∧ J (f (b, s)).1 (f (b, s)).2) :
    Tracks abs' J (p.map f) (p'.map f') :=
  h.bind (f := fun r => .pure (f r)) (f' := fun r => .pure (f' r)) fun b s hs => (hf b s hs).1 ▸ .pure (hf b s hs).2
theorem Tracks.draw {J : γ → σ → Prop} (q : PMF α) {f : α → PMF (γ × σ)} {f' : α → PMF (γ × τ)}
    (hf : ∀ a ∈ q.support, Tracks abs J (f a) (f' a)) : Tracks abs J (q.bind f) (q.bind f') := by
  refine ⟨(PMF.map_bind ..).trans (bind_congr_support _ fun a ha => (hf a ha).1), fun r hr => ?_⟩
  obtain ⟨z, hz, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact (hf z hz).2 r hi
theorem Tracks.lawWith {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {K : σ → Prop}
    (hh : ∀ x s, K s → Tracks abs (fun _ => K) (h x s) (h' x (abs s))) (A : Prog Q R α) {s : σ} (hs : K s) :
    Tracks abs (fun _ => K) (lawWith h A s) (lawWith h' A (abs s)) := by
  induction A generalizing s with
  | ret a => exact .pure hs
  | draw q k ih => exact .draw q fun b _ => ih b hs
  | ask x k ih => exact (hh x s hs).bind fun r s' h' => ih r h'
end Common
