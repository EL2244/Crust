import LargeFew.Proof.Wire.Ends.Book

/-! # Twins: two programs on cells that read alike and end in related results -/
noncomputable section
namespace LargeFew.Wire.Ends
open Common Common.KeyOnly Function Classical Finset
variable {p : Profile} {R : Rings p} {α β α' β' γ σ τ : Type}

def Twin (Rel : α → β → Prop) (c : OnCells R α) (c' : OnCells R β) : Prop := ∀ T,
  Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) 1 0 (lawWith (ro Table.law) c T) (lawWith (ro Table.law) c' T)
namespace Twin
variable {Rel : α → β → Prop} {Rel' : α' → β' → Prop} {c : OnCells R α} {c' : OnCells R β}
theorem pure {a b} (h : Rel a b) : Twin (R := R) Rel (pure a) (pure b) := fun _ => Coupled.pure ⟨h, rfl⟩
theorem bind {f : α → OnCells R α'} {f' : β → OnCells R β'} (h : Twin Rel c c') (k : ∀ a b, Rel a b → Twin Rel' (f a) (f' b)) : Twin Rel' (c >>= f) (c' >>= f') :=
  fun T => by
    rw [lawWith_seq, lawWith_seq]
    exact ((h T).bind (k₂ := 1) (ε₂ := 0) fun r r' z => by rw [← z.2]; exact k _ _ z.1 r.2).mono (fun _ _ e => e) (by simp) (by simp)
theorem refl (c : OnCells R α) : Twin Eq c c := fun _ => (Coupled.refl _).mono (fun _ _ e => ⟨congrArg _ e, congrArg _ e⟩) le_rfl le_rfl
theorem mono {Rel₂ : α → β → Prop} (h : Twin Rel c c') (i : ∀ a b, Rel a b → Rel₂ a b) : Twin Rel₂ c c' :=
  fun T => (h T).mono (fun _ _ z => ⟨i _ _ z.1, z.2⟩) le_rfl le_rfl
theorem map {f : α → α'} {f' : β → β'} (h : Twin (fun a b => Rel' (f a) (f' b)) c c') : Twin Rel' (f <$> c) (f' <$> c') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ z => pure z
/-- The same code, and then related code. -/
theorem same (c : OnCells R γ) {f : γ → OnCells R α} {f' : γ → OnCells R β} (k : ∀ a, Twin Rel (f a) (f' a)) : Twin Rel (c >>= f) (c >>= f') :=
  (refl c).bind fun _ _ e => e ▸ k _
theorem maps (c : OnCells R γ) {f : γ → α} {f' : γ → β} (k : ∀ a, Rel (f a) (f' a)) : Twin Rel (f <$> c) (f' <$> c) := map ((refl c).mono fun _ _ e => e ▸ k _)
theorem draws {l : PMF α} {l' : PMF β} (h : Coupled Rel 1 0 l l') : Twin (R := R) Rel (sample l) (sample l') := fun T => by
  rw [lawWith_sample, lawWith_sample]; exact Coupled.map (h.mono (fun _ _ z => ⟨z, rfl⟩) le_rfl le_rfl)
theorem of_same {d : OnCells R α} {d' : OnCells R β} (e : c.Same d) (e' : c'.Same d') (h : Twin Rel d d') : Twin Rel c c' := fun T => by
  rw [e _ _ T, e' _ _ T]; exact h T
theorem foldlM {f : α → γ → OnCells R α} {f' : β → γ → OnCells R β} (k : ∀ a b x, Rel a b → Twin Rel (f a x) (f' b x)) (l : List γ) {a b} (h : Rel a b) :
    Twin Rel (l.foldlM f a) (l.foldlM f' b) := by
  induction l generalizing a b with
  | nil => exact pure h
  | cons x l ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (k a b x h).bind fun _ _ z => ih z
/-- A draw on the right side alone. -/
theorem right {l : PMF γ} {f' : γ → OnCells R β} (k : ∀ b ∈ l.support, Twin Rel c (f' b)) : Twin Rel c (sample l >>= f') := fun T F F' h1 e => by
  rw [lawWith_sample_seq, mean_bind, one_mul, add_zero, ← mean_const l (mean _ F)]
  exact mean_mono _ fun b hb => by simpa only [one_mul, add_zero] using k b hb T F F' h1 e
end Twin
/-- A law with itself, on its support. -/
theorem coupled_self (l : PMF γ) {f : γ → α} {f' : γ → β} {Rel : α → β → Prop} (h : ∀ a ∈ l.support, Rel (f a) (f' a)) : Coupled Rel 1 0 (l.map f) (l.map f') :=
  fun F F' _ e => by rw [mean_map, mean_map, one_mul, add_zero]; exact mean_mono _ fun a ha => e _ _ (h a ha)
theorem score_twin {h : (x : Bytes ⊕ Move R) → σ → OnCells R (Two (fun _ => Out) Move.Reply x × σ)}
    {h' : (x : Bytes ⊕ Move R) → τ → OnCells R (Two (fun _ => Out) Move.Reply x × τ)} (Rel : σ → τ → Prop)
    (step : ∀ x s t, Rel s t → Twin (fun r r' => r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t)) {s t} (first : Rel s t) (A : Player R α) {φ φ'}
    (one : ∀ a s, φ a s ≤ 1) (ends : ∀ a s t, Rel s t → φ a s ≤ φ' a t) : score h s A φ ≤ score h' t A φ' :=
  score_le (fun u u' => Rel u.1 u'.1 ∧ u.2 = u'.2) (fun x u u' z => Coupled.map (by
    rw [← z.2]; exact (step x _ _ z.1 u.2).mono (fun _ _ y => ⟨y.1.1, y.1.2, y.2⟩) le_rfl le_rfl)) ⟨first, rfl⟩ A one fun a _ _ z => ends a _ _ z.1

/-! ## Serving -/
variable {X X' : Type} {Y : X → Type} {Y' : X' → Type}
theorem serve_elim (h : (x : X) → σ → Prog X' Y' (Y x × σ)) (o : Option γ) (q : Prog X Y α) (f : γ → Prog X Y α) (s : σ) :
    (o.elim q f).serve h s = o.elim (q.serve h s) fun a => (f a).serve h s := by cases o <;> rfl
theorem serve_foldlM (h : (x : X) → σ → Prog X' Y' (Y x × σ)) (f : α → γ → Prog X Y α) (l : List γ) (a : α) (s : σ) :
    (l.foldlM f a).serve h s = l.foldlM (fun (u : α × σ) x => (f u.1 x).serve h u.2) (a, s) := by
  induction l generalizing a s with
  | nil => rfl
  | cons x l ih => simp only [List.foldlM_cons, serve_seq, ih]

end LargeFew.Wire.Ends
