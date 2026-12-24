import Ml87.Glaze.Centred.Game.Proof.Fixed.FactorDefs
-- A copy of `Glaze.Centred.Game.Proof.Fixed.FactorTools` at the constants of ML-DSA-87.
/-! # Rules for a program with draws beside a program with calls on units -/
noncomputable section
namespace Glaze.Game.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Q Q' M U α β γ δ : Type} {R : Q → Type} {R' : Q' → Type}

theorem cap_calls {ι : Type} {R : Rotation} (p : Over ι R α) (m : ℕ) : (p.serve cap m).Calls starts m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b m
  | ask y k ih =>
    obtain ⟨j, _ | _ | _⟩ := y
    · rcases m with _ | m
      · exact ih _ _
      · exact ⟨by simp [starts], fun r => ih r _⟩
    all_goals exact ⟨Nat.zero_le _, fun r => ih r _⟩

theorem law_each {n : ℕ} (h : (x : Q) → M → PMF (R x × M)) (l : Fin n → PMF α) (m : M) :
    lawWith h (each n fun j => sample (l j)) m = lawWith h (sample (each n l)) m := by
  induction n with
  | zero => exact (PMF.pure_map (·, m) _).symm
  | succ n ih =>
    simp only [each_succ, lawWith_seq, lawWith_sample, lawWith_pure, PMF.bind_map, Function.comp_def, ih]
    simp only [bind, pure, PMF.map_bind, PMF.pure_map]

variable (h : (x : Q) → M → PMF (R x × M)) (g : (y : Q') → U → PMF (R' y × U))
theorem law_left (p : Prog Q R α) (m : M) (u : U) :
    lawWith (under g (drawing h)) (onOracles p) (m, u) = (lawWith h p m).map fun r => (r.1, r.2, u) := by
  rw [onOracles, lawWith_via]
  exact (lawWith_abs (·, u) (fun x m => by simp only [lawWith_call, under, drawing, lawWith_sample, PMF.map_comp]; rfl) p m).symm
theorem law_right (y : Q') (m : M) (u : U) :
    lawWith (under g (drawing h)) (call (R := Two R R') (.inr y)) (m, u) = (g y u).map fun r => (r.1, m, r.2) := by
  simp only [lawWith_call, under, drawing, lawWith_map, PMF.map_comp]; rfl

/-- From states that meet `P`, the two programs end with one state of `h`, and with results that meet `E`. -/
def Sim (P : M → U → Prop) (p : Prog Q R α) (q : Prog (Q ⊕ Q') (Two R R') β) (E : α → β → M → U → Prop) : Prop :=
  ∀ m u, P m u → Tied (fun r r' => r'.2.1 = r.2 ∧ E r.1 r'.1 r.2 r'.2.2) (lawWith h p m) (lawWith (under g (drawing h)) q (m, u))
namespace Sim
variable {h g} {P P' : M → U → Prop} {p : Prog Q R α} {q : Prog (Q ⊕ Q') (Two R R') β} {E E' : α → β → M → U → Prop}
  {F : γ → δ → M → U → Prop}
theorem pure {a : α} {b : β} (e : ∀ m u, P m u → E a b m u) : Sim h g P (pure a) (pure b) E :=
  fun m u s => Coupled.pure ⟨rfl, e m u s⟩
theorem bind {f : α → Prog Q R γ} {f' : β → Prog (Q ⊕ Q') (Two R R') δ} (c : Sim h g P p q E)
    (c' : ∀ a b, Sim h g (E a b) (f a) (f' b) F) : Sim h g P (p >>= f) (q >>= f') F := fun m u s => by
  rw [lawWith_seq, lawWith_seq]
  refine (c m u s).seq ?_
  rintro ⟨a, m⟩ ⟨b, m', u⟩ ⟨rfl, e⟩
  exact c' a b _ u e
theorem mono (c : Sim h g P p q E) (i : ∀ m u, P' m u → P m u) (o : ∀ a b m u, E a b m u → E' a b m u) : Sim h g P' p q E' :=
  fun m u s => (c m u (i m u s)).imp fun _ _ e => ⟨e.1, o _ _ _ _ e.2⟩
theorem map {f : α → γ} {f' : β → δ} (c : Sim h g P p q fun a b => F (f a) (f' b)) : Sim h g P (f <$> p) (f' <$> q) F :=
  c.bind fun _ _ => pure fun _ _ => id
/-- A fact with no state may be read off the start. -/
theorem fact {X : Prop} (c : X → Sim h g P p q E) : Sim h g (fun m u => X ∧ P m u) p q E := fun m u s => c s.1 m u s.2
theorem know {X : Prop} (i : ∀ m u, P m u → X) (c : X → Sim h g P p q E) : Sim h g P p q E := fun m u s => c (i m u s) m u s
theorem pre (i : ∀ m u, P' m u → P m u) (c : Sim h g P p q E) : Sim h g P' p q E := fun m u s => c m u (i m u s)
/-- A part of the first state may be named, with facts on it. -/
theorem fix {S : Type} (cell : U → S) {X : S → Prop} {I : S → M → U → Prop} (i : ∀ m u, P m u → X (cell u) ∧ I (cell u) m u)
    (c : ∀ s, X s → Sim h g (fun m u => cell u = s ∧ I s m u) p q E) : Sim h g P p q E :=
  fun m u s => c _ (i m u s).1 m u ⟨rfl, (i m u s).2⟩
theorem same {E : α → α → M → U → Prop} (p : Prog Q R α) (e : ∀ m u, P m u → ∀ r ∈ (lawWith h p m).support, E r.1 r.1 r.2 u) :
    Sim h g P p (onOracles p) E := fun m u s => by
  rw [law_left, ← PMF.map_id (p := lawWith h p m), PMF.map_comp]
  exact Tied.maps _ fun r hr => ⟨rfl, e m u s r hr⟩
/-- The same code on both sides, under an invariant. -/
theorem step {f : α → Prog Q R γ} {f' : α → Prog (Q ⊕ Q') (Two R R') δ} (keep : ∀ u x m, P m u → ∀ r ∈ (h x m).support, P r.2 u)
    (p : Prog Q R α) (c : ∀ a, Sim h g P (f a) (f' a) F) : Sim h g P (p >>= f) (onOracles p >>= f') F :=
  (same (E := fun a b m u => a = b ∧ P m u) p fun _ u s r hr => ⟨rfl, lawWith_inv (Inv := (P · u)) (keep u) p s r hr⟩).bind
    fun a _ => fact fun e => e ▸ c a
theorem unit {l : PMF α} {y : Q'} {E : α → R' y → M → U → Prop}
    (e : ∀ m u, P m u → Tied (fun a r => E a r.1 m r.2) l (g y u)) : Sim h g P (sample l) (call (R := Two R R') (.inr y)) E :=
  fun m u s => by rw [law_right, lawWith_sample]; exact Coupled.map ((e m u s).imp fun _ _ e => ⟨rfl, e⟩)
/-- A loop in which each pass has a cell of its own. -/
theorem each {ι S : Type} {n : ℕ} {cell : U → ι → S} {σ : Fin n → ι} (inj : Injective σ) {I : ℕ → M → U → Prop} {Pre : Fin n → S → Prop}
    {Post : Fin n → α → β → S → Prop} {f : Fin n → Prog Q R α} {f' : Fin n → Prog (Q ⊕ Q') (Two R R') β}
    (pass : ∀ (j : Fin n) c, Pre j (c (σ j)) → Sim h g (fun m u => cell u = c ∧ I j m u) (f j) (f' j) fun a b m u =>
      I (j + 1) m u ∧ Post j a b (cell u (σ j)) ∧ ∀ y ≠ σ j, cell u y = c y) (c : ι → S) (pre : ∀ j, Pre j (c (σ j))) :
    Sim h g (fun m u => cell u = c ∧ I 0 m u) (each n f) (each n f') fun a b m u =>
      I n m u ∧ (∀ j, Post j (a j) (b j) (cell u (σ j))) ∧ ∀ y, (∀ j, y ≠ σ j) → cell u y = c y := by
  induction n generalizing I c with
  | zero => exact pure fun m u s => ⟨s.2, fun j => j.elim0, fun y _ => by rw [s.1]⟩
  | succ n ih =>
    have ne (j : Fin n) : σ j.succ ≠ σ 0 := fun e => Fin.succ_ne_zero j (inj e)
    refine (pass 0 c (pre 0)).bind fun a b m u s => ?_
    refine Sim.bind (F := fun (a : Fin (n + 1) → α) (b : Fin (n + 1) → β) m u => I (n + 1) m u ∧ (∀ j, Post j (a j) (b j) (cell u (σ j))) ∧ ∀ y, (∀ j, y ≠ σ j) → cell u y = c y)
      (ih (inj.comp (Fin.succ_injective n)) (I := fun j => I (j + 1)) (fun j => pass j.succ) (cell u)
      fun j => (s.2.2 _ (ne j)).symm ▸ pre j.succ) (fun v w => pure fun m' u' s' => ⟨s'.1, Fin.cases ?_ s'.2.1, fun y hy => ?_⟩)
      m u ⟨rfl, s.1⟩
    · rw [s'.2.2 y fun j => hy j.succ, s.2.2 y (hy 0)]
    · rw [s'.2.2 _ fun j => (ne j).symm]; exact s.2.1
theorem draws {n : ℕ} {l : Fin n → PMF α} {q : Prog (Q ⊕ Q') (Two R R') β} {E : (Fin n → α) → β → M → U → Prop}
    (c : Sim h g P (Common.each n fun j => sample (l j)) q E) : Sim h g P (sample (Common.each n l)) q E :=
  fun m u s => law_each h l m ▸ c m u s
end Sim

/-! ## Paths beside a ghost -/
variable {Ready : Q → γ → Prop} {Goes : (x : Q) → γ → R x → γ → Prop} {G : γ}
theorem wp_only {A : Q → Prop} {p : Prog Q R α} (o : Only A p) (e : ∀ x, A x → Ready x G ∧ ∀ r G', Goes x G r G' → G' = G) :
    Wp Ready Goes p G fun _ G' => G' = G := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact o.elim
  | ask x k ih => exact ⟨(e x o.1).1, fun r G' m => (e x o.1).2 r G' m ▸ ih r (o.2 r)⟩
theorem wp_call {x : Q} {P : R x → γ → Prop} (r : Ready x G) (e : ∀ r G', Goes x G r G' → P r G') : Wp Ready Goes (call x) G P := ⟨r, e⟩
theorem wp_map {p : Prog Q R α} {f : α → β} {P : β → γ → Prop} (w : Wp Ready Goes p G fun a => P (f a)) : Wp Ready Goes (f <$> p) G P :=
  w.bind fun _ _ => id
theorem wp_via {e : (y : Q') → Prog Q R (R' y)} (he : ∀ y, Wp Ready Goes (e y) G fun _ G' => G' = G) (p : Prog Q' R' α) :
    Wp Ready Goes (p.via e) G fun _ G' => G' = G := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact (he x).bind fun r G' m => m ▸ ih r

end Glaze.Game.Fixed.Factor
