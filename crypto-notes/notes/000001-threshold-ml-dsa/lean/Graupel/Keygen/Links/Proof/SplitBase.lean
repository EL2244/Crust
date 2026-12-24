import Common.Channels.Proof.LayerBase
import Common.Tools.OracleTable
import Common.Ladder.Proof.Each
/-! # Two programs side by side under two hosts -/
noncomputable section
namespace Graupel.Keygen.Links.Split
open Classical Function Common
open Common.Channels (Cp Only)
variable {Q Q₁ Q₂ α β γ δ σ τ ω ω' : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}

/-- On each path that can occur the program makes calls that meet G alone. -/
def Near (G : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Near G (k b)
  | .ask x k => G x ∧ ∀ r, Near G (k r)
theorem Near.of_only {G : Q → Prop} {p : Prog Q R α} (h : Only G p) : Near G p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b _ => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Near.of_calls {o : Q → Bool} {p : Prog Q R α} (h : Law.Calls o p 0) : Near (o · = false) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b hb => ih b (h b hb)
  | ask x _ ih =>
    have l : o x = false := by cases l : o x; exacts [rfl, absurd h.1 (by simp [l])]
    exact ⟨l, fun r => ih r (by simpa using h.2 r)⟩
theorem Near.both {G G' G'' : Q → Prop} {p : Prog Q R α} (h : Near G p) (h' : Near G' p) (e : ∀ x, G x → G' x → G'' x) : Near G'' p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask _ _ ih => exact ⟨e _ h.1 h'.1, fun r => ih r (h.2 r) (h'.2 r)⟩
theorem only_each {G : Q → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ k, Only G (f k)) : Only G (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun k => h k.succ).bind fun _ => trivial
theorem only_ite {G : Q → Prop} {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} (h : c → Only G p) (h' : ¬ c → Only G p') :
    Only G (if c then p else p') := by split_ifs with e; exacts [h e, h' e]
theorem leaves_map {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r => ih r (h r)
theorem leaves_ite {P : α → Prop} {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} (h : c → Leaves P p) (h' : ¬ c → Leaves P p') :
    Leaves P (if c then p else p') := by split_ifs with e; exacts [h e, h' e]
theorem leaves_imp {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (e : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret => exact e _ h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r => ih r (h r)

theorem cp_on {Rel : β → γ → Prop} (p : PMF α) {f : α → PMF β} {f' : α → PMF γ} (c : ∀ a ∈ p.support, Cp Rel (f a) (f' a)) :
    Cp Rel (p.bind f) (p.bind f') := Cp.bind (Cp.left (Coupled.refl p) fun _ h => h) fun a _ e => e.1 ▸ c a e.2
theorem cp_left {Rel : α → β → Prop} {p : PMF α} (q : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) : Cp Rel p q :=
  (Cp.left (Coupled.of_forall (Rel := fun _ _ => True) p fun _ _ _ => trivial) h).imp fun _ b e => e.2 b
/-- Two random oracles are read at one point each, where the tables agree through φ. -/
theorem cp_ro {ν : (z : Q₁) → PMF (R₁ z)} {ν' : (z : Q₂) → PMF (R₂ z)} {a b} (φ : R₁ a → R₂ b) (e : (ν a).map φ = ν' b) {T : Tab R₁} {T' : Tab R₂}
    (t : (T a).map φ = T' b) : Cp (fun r r' => φ r.1 = r'.1 ∧ (r.2 a).map φ = r'.2 b ∧ (∀ z, z ≠ a → r.2 z = T z) ∧ ∀ z, z ≠ b → r'.2 z = T' z)
      (ro ν a T) (ro ν' b T') := by
  cases h : T a with
  | some v =>
    rw [ro_some ν h, ro_some ν' (v := φ v) (by rw [← t, h]; rfl)]
    exact Coupled.pure ⟨rfl, t, fun _ _ => rfl, fun _ _ => rfl⟩
  | none =>
    rw [ro_none ν h, ro_none ν' (by rw [← t, h]; rfl), ← e, PMF.map_comp]
    exact Cp.maps _ fun v _ => ⟨rfl, by simp, fun z n => update_of_ne n .., fun z n => update_of_ne n ..⟩
theorem under_inl {ν : (z : Q₁) → PMF (R₁ z)} (g : (y : Q) → σ → PMF (R y × σ)) (y : Q) (T : Tab R₁) (e : σ) :
    under g (keeps ν) (.inl y) (T, e) = (g y e).map fun r => (r.1, T, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem under_inr {ν : (z : Q₁) → PMF (R₁ z)} (g : (y : Q) → σ → PMF (R y × σ)) (z : Q₁) (T : Tab R₁) (e : σ) :
    under g (keeps ν) (.inr z) (T, e) = (ro ν z T).map fun r => (r.1, r.2, e) := by
  cases h : T z with
  | some v => rw [ro_some ν h]; simp only [under, keeps, h, lawWith_pure, PMF.pure_map]
  | none => rw [ro_none ν h]; simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem lawWith_ask (g : (y : Q) → σ → PMF (R y × σ)) (y : Q) (f : R y → α) (s : σ) :
    lawWith g (.ask y fun r => .ret (f r)) s = (g y s).map fun r => (f r.1, r.2) := rfl
theorem pr_marked {ν : (z : Q₁) → PMF (R₁ z)} {ν' : (z : Q₂) → PMF (R₂ z)} (k : (x : Q) → σ → Prog (Q₁ ⊕ Q₂) (Two R₁ R₂) (R x × σ))
    (p : Prog Q R Prop) (s : σ) (late : σ → Prop) : (Env.random ν).Pr (aside ν' ((fun r => r.1 ∧ ¬ late r.2) <$> p.serve k s)) =
      (mean (lawWith (under (under (ro ν) (keeps ν')) k) p (s, fun _ => none, fun _ => none)) fun r => ind (r.1 ∧ ¬ late r.2.1)).toReal := by
  rw [Env.pr_eq_mean]
  refine congrArg _ ((mean_pure _ _).trans ?_)
  refine (mean_lawWith_map (ro ν) _ _ _ _).trans ((mean_lawWith_serve (ro ν) _ _ _ _ _).trans ?_)
  rw [mean_lawWith_map, mean_lawWith_serve]
theorem under_ask {g : (y : Q₁) → τ → PMF (R₁ y × τ)} {k : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {x s y} {f : R₁ y → R x × σ}
    (e : k x s = .ask y fun r => .ret (f r)) (t : τ) : under g k x (s, t) = (g y t).map fun r => ((f r.1).1, (f r.1).2, r.2) := by
  rw [under, e, lawWith_ask, PMF.map_comp]; rfl
theorem map_fst {A B : Type} (i : Fintype (A × B)) (j : Fintype A) [Fintype B] [Nonempty A] [Nonempty B] (k) :
    (@unif (A × B) i k).map (·.1) = @unif A j _ := by
  cases Subsingleton.elim i (@instFintypeProd A B j _); exact Ladder.unif_fst
theorem map_snd {A B : Type} (i : Fintype (A × B)) (j : Fintype B) [Fintype A] [Nonempty A] [Nonempty B] (k) :
    (@unif (A × B) i k).map (·.2) = @unif B j _ := by
  cases Subsingleton.elim i (@instFintypeProd A B _ j); exact Ladder.unif_snd

variable {g : (y : Q₁) → σ → PMF (R₁ y × σ)} {g' : (y : Q₂) → τ → PMF (R₂ y × τ)}
theorem cp_map_left {Rel : γ × σ → β → Prop} {f : α → γ} {p : Prog Q₁ R₁ α} {u} {q : PMF β} (h : Cp (fun r r' => Rel (f r.1, r.2) r') (lawWith g p u) q) :
    Cp Rel (lawWith g (f <$> p) u) q := by rw [lawWith_map, ← PMF.map_id q]; exact Coupled.map h
theorem cp_map_right {Rel : α → δ × τ → Prop} {f : β → δ} {p : PMF α} {q : Prog Q₂ R₂ β} {v} (h : Cp (fun r r' => Rel r (f r'.1, r'.2)) p (lawWith g' q v)) :
    Cp Rel p (lawWith g' (f <$> q) v) := by rw [lawWith_map, ← PMF.map_id p]; exact Coupled.map h
/-- Each turn of a loop sets a mark that stays. -/
theorem each_all {n : ℕ} {f : Fin n → Prog Q₁ R₁ α} {A : Fin n → σ → Prop} (stay : ∀ k x u, A k u → ∀ r ∈ (g x u).support, A k r.2)
    (get : ∀ k u, ∀ r ∈ (lawWith g (f k) u).support, A k r.2) (u : σ) : ∀ r ∈ (lawWith g (each n f) u).support, ∀ k, A k r.2 := by
  induction n generalizing u with
  | zero => exact fun _ _ k => k.elim0
  | succ n ih =>
    intro r hr k
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    refine Fin.cases (lawWith_inv (stay 0) _ (get 0 u a ha) r hr) (fun k => ?_) k
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    cases mem_lawWith_pure.1 hr
    exact ih (fun k => stay k.succ) (fun k => get k.succ) _ b hb k
/-- One program under two pairs of hosts, until a bad state on the left. -/
theorem serve_until {k : (x : Q) → ω → Prog Q₁ R₁ (R x × ω)} {k' : (x : Q) → ω' → Prog Q₂ R₂ (R x × ω')} {G : Q → Prop} {Bad : σ → Prop}
    {I : ω → σ → ω' → τ → Prop} (stays : ∀ y u, Bad u → ∀ r ∈ (g y u).support, Bad r.2)
    (step : ∀ x w u w' v, G x → I w u w' v →
      Cp (fun r r' => Bad r.2 ∨ r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2) (lawWith g (k x w) u) (lawWith g' (k' x w') v))
    {p : Prog Q R α} (hp : Near G p) {w u w' v} (i : I w u w' v) :
    Cp (fun r r' => Bad r.2 ∨ r.1.1 = r'.1.1 ∧ I r.1.2 r.2 r'.1.2 r'.2) (lawWith g (p.serve k w) u) (lawWith g' (p.serve k' w') v) := by
  induction p generalizing w u w' v with
  | ret a => exact Coupled.pure (.inr ⟨rfl, i⟩)
  | draw p f ih => exact cp_on p fun b hb => ih b (hp b hb) i
  | ask x f ih =>
    refine (step x w u w' v hp.1 i).seq fun a b e => e.elim (fun e => cp_left _ fun r hr _ => .inl (lawWith_inv stays _ e r hr)) fun e => ?_
    exact e.1 ▸ ih a.1.1 (hp.2 _) e.2

variable (g g') in
/-- From states in the relation I, both programs end with results in the relation P and states in I. -/
def Along (I : σ → τ → Prop) (P : α → β → Prop) (p : Prog Q₁ R₁ α) (p' : Prog Q₂ R₂ β) : Prop :=
  ∀ u v, I u v → Cp (fun r r' => P r.1 r'.1 ∧ I r.2 r'.2) (lawWith g p u) (lawWith g' p' v)
namespace Along
variable {I : σ → τ → Prop} {P : α → β → Prop} {P' : γ → δ → Prop} {p : Prog Q₁ R₁ α} {p' : Prog Q₂ R₂ β}
theorem pure {a b} (e : P a b) : Along g g' I P (pure a) (pure b) := fun _ _ i => Coupled.pure ⟨e, i⟩
theorem bind {f : α → Prog Q₁ R₁ γ} {f' : β → Prog Q₂ R₂ δ} (h : Along g g' I P p p') (k : ∀ a b, P a b → Along g g' I P' (f a) (f' b)) :
    Along g g' I P' (p >>= f) (p' >>= f') := fun u v i => (h u v i).seq fun _ _ e => k _ _ e.1 _ _ e.2
theorem map {f : α → γ} {f' : β → δ} (h : Along g g' I P p p') (k : ∀ a b, P a b → P' (f a) (f' b)) :
    Along g g' I P' (f <$> p) (f' <$> p') := h.bind fun _ _ e => pure (k _ _ e)
theorem seq {p' : Prog Q₂ R₂ α} {f : α → Prog Q₁ R₁ γ} {f' : α → Prog Q₂ R₂ δ} (h : Along g g' I Eq p p')
    (k : ∀ a, Along g g' I P' (f a) (f' a)) : Along g g' I P' (p >>= f) (p' >>= f') := h.bind fun a _ e => e ▸ k a
theorem same {p' : Prog Q₂ R₂ α} {f : α → γ} {f' : α → δ} (h : Along g g' I Eq p p') (k : ∀ a, P' (f a) (f' a)) :
    Along g g' I P' (f <$> p) (f' <$> p') := h.map fun a _ e => e ▸ k a
theorem sample (μ : PMF α) : Along g g' I Eq (sample μ) (sample μ) := fun _ _ i => Cp.maps μ fun _ _ => ⟨rfl, i⟩
theorem ite {c : Prop} {_ : Decidable c} {q q'} (h : c → Along g g' I P p p') (h' : ¬ c → Along g g' I P q q') :
    Along g g' I P (if c then p else q) (if c then p' else q') := by split_ifs with e; exacts [h e, h' e]
theorem each {n : ℕ} {f : Fin n → Prog Q₁ R₁ α} {f' : Fin n → Prog Q₂ R₂ α} (h : ∀ k, Along g g' I Eq (f k) (f' k)) :
    Along g g' I Eq (each n f) (each n f') := by
  induction n with
  | zero => exact pure rfl
  | succ n ih => exact (h 0).seq fun _ => (ih fun k => h k.succ).seq fun _ => pure rfl
theorem leaves {A : α → Prop} (h : Along g g' I P p p') (l : Leaves A p) : Along g g' I (fun a b => P a b ∧ A a) p p' :=
  fun u v i => ((h u v i).left (lawWith_leaves l u)).imp fun _ _ e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩
theorem serve {k : (x : Q) → ω → Prog Q₁ R₁ (R x × ω)} {k' : (x : Q) → ω' → Prog Q₂ R₂ (R x × ω')} {G : Q → Prop} {W : ω → ω' → Prop}
    (step : ∀ x w w', G x → W w w' → Along g g' I (fun r r' => r.1 = r'.1 ∧ W r.2 r'.2) (k x w) (k' x w'))
    {p : Prog Q R α} (hp : Near G p) {w w'} (e : W w w') : Along g g' I (fun r r' => r.1 = r'.1 ∧ W r.2 r'.2) (p.serve k w) (p.serve k' w') :=
  fun _ _ i => (serve_until (Bad := fun _ => False) (I := fun w u w' v => W w w' ∧ I u v) (fun _ _ h => h.elim)
    (fun x w u w' v hx i => (step x w w' hx i.1 u v i.2).imp fun _ _ e => .inr ⟨e.1.1, e.1.2, e.2⟩) hp ⟨e, i⟩).imp
      fun _ _ e => (e.resolve_left id).elim fun a b => ⟨⟨a, b.1⟩, b.2⟩
theorem via {k : (x : Q) → Prog Q₁ R₁ (R x)} {k' : (x : Q) → Prog Q₂ R₂ (R x)} (step : ∀ x, Along g g' I Eq (k x) (k' x))
    (p : Prog Q R α) : Along g g' I Eq (p.via k) (p.via k') := by
  induction p with
  | ret a => exact pure rfl
  | draw p f ih => exact fun u v i => Cp.same p fun b => ih b u v i
  | ask x f ih => exact (step x).seq ih
end Along
end Graupel.Keygen.Links.Split
