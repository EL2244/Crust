import Common.Hops.Proof.LawVal
import Common.OracleGames.Proof.ReprogramWhole
noncomputable section
namespace Graupel.Proof.Offsets
open Classical Function Common
variable {Z Z' W Q α β σ : Type} {R : Q → Type}

abbrev put (T : Z → Option W) (c : Z) (v : W) : Z → Option W := update T c (some v)
theorem put_self (T : Z → Option W) (c : Z) (v : W) : put T c v c = some v := update_self ..
theorem put_ne (T : Z → Option W) {c c' : Z} (h : c' ≠ c) (v : W) : put T c v c' = T c' := update_of_ne h ..
abbrev Both (Z Z' W : Type) := Prog (Z ⊕ Z') fun _ => W
def Once : Both Z Z' W α → Set Z' → (α → Set Z' → Prop) → Prop
  | .ret a, S, P => P a S
  | .draw _ k, S, P => ∀ b, Once (k b) S P
  | .ask (.inl _) k, S, P => ∀ v, Once (k v) S P
  | .ask (.inr y) k, S, P => y ∉ S ∧ ∀ v, Once (k v) (insert y S) P
theorem Once.bind {p : Both Z Z' W α} {f : α → Both Z Z' W β} {S P P'} (h : Once p S P)
    (hf : ∀ a S', P a S' → Once (f a) S' P') : Once (p >>= f) S P' := by
  induction p generalizing S with
  | ret a => exact hf a S h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    rcases z with z | y
    · exact fun v => ih v (h v)
    · exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Once.serve {h : (x : Q) → σ → Both Z Z' W (R x × σ)} {Inv : σ → Set Z' → Prop}
    (step : ∀ x s S, Inv s S → Once (h x s) S fun r S' => Inv r.2 S') (p : Prog Q R α) {s S} (hs : Inv s S) :
    Once (p.serve h s) S fun r S' => Inv r.2 S' := by
  induction p generalizing s S with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b hs
  | ask x k ih => exact (step x s S hs).bind fun r S' e => ih r.1 e
theorem once_each {n : ℕ} {f : Fin n → Both Z Z' W α} {S : Set Z'} (h : ∀ k, Once (f k) S fun _ S' => S' = S) :
    Once (each n f) S fun _ S' => S' = S := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact (h 0).bind fun _ _ e => by subst e; exact (ih fun k => h k.succ).bind fun _ _ e => e
def freshly (μ : PMF W) : (c : Z ⊕ Z') → Prog Z (fun _ => W) W | .inl z => call z | .inr _ => sample μ
theorem Once.law (ν μ : PMF W) {p : Both Z Z' W α} {S P} (h : Once p S P) {T : Z ⊕ Z' → Option W}
    (hT : ∀ y ∉ S, T (.inr y) = none) :
    lazy (Sum.elim (fun _ => ν) fun _ => μ) p T = lazy (fun _ => ν) (p.via (freshly μ)) fun z => T (.inl z) := by
  induction p generalizing S T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b) hT)
  | ask z k ih =>
    rcases z with z | y
    · show _ = lazy _ (.ask z fun v => (k v).via (freshly μ)) _
      cases e : T (.inl z) with
      | some v => rw [lazy_ask_some k e, lazy_ask_some (T := fun z => T (.inl z)) _ e]; exact ih v (h v) hT
      | none =>
        rw [lazy_ask_none k e, lazy_ask_none (T := fun z => T (.inl z)) _ e]
        refine congrArg ν.bind (funext fun v => (ih v (h v) (T := put T (.inl z) v) fun y hy =>
          (put_ne T (by simp) v).trans (hT y hy)).trans (congrArg _ (funext fun z' => ?_)))
        by_cases c : z' = z
        · subst c; exact (put_self ..).trans (put_self (fun z => T (.inl z)) z' v).symm
        · exact (put_ne T (by simpa) v).trans (put_ne (fun z => T (.inl z)) c v).symm
    · rw [lazy_ask_none k (hT y h.1)]
      refine congrArg μ.bind (funext fun v => (ih v (h.2 v) (T := put T (.inr y) v) fun y' hy => ?_).trans
        (congrArg _ (funext fun z' => put_ne T (by simp) v)))
      rw [Set.mem_insert_iff, not_or] at hy
      rw [put_ne T (by simpa using hy.1), hT y' hy.2]

variable [AddCommGroup W] (π : Z → Z') (δ : Z → W → W)
def shearing : (c : Z ⊕ Z') → Both Z Z' W W
  | .inl z => .ask (.inr (π z)) fun φ => .ask (.inl z) fun v => .ret (v + δ z φ)
  | .inr y => call (.inr y)
def sheared (g : Z ⊕ Z' → W) : Z ⊕ Z' → W | .inl z => g (.inl z) + δ z (g (.inr (π z))) | .inr y => g (.inr y)
theorem fixed_shearing (g : Z ⊕ Z' → W) (p : Both Z Z' W α) : fixed g (p.via (shearing π δ)) = fixed (sheared π δ g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => rcases z with z | y <;> exact ih _
def Shifted (T T' : Z ⊕ Z' → Option W) : Prop := (∀ y, T' (.inr y) = T (.inr y)) ∧ ∀ z,
  (T (.inl z) = none ∧ T' (.inl z) = none) ∨ ∃ φ v, T (.inr (π z)) = some φ ∧ T' (.inl z) = some v ∧ T (.inl z) = some (v + δ z φ)
variable {π δ}
theorem Shifted.right {T T' : Z ⊕ Z' → Option W} (h : Shifted π δ T T') {y : Z'} (e : T (.inr y) = none) (φ : W) :
    Shifted π δ (put T (.inr y) φ) (put T' (.inr y) φ) := by
  refine ⟨fun y' => by simp [update_apply, h.1], fun z => (h.2 z).imp (by simp) fun ⟨φ', v, a, b, c⟩ => ⟨φ', v, ?_, by simpa, by simpa⟩⟩
  rw [put_ne, a]; intro c; rw [c, e] at a; cases a
theorem Shifted.left {T T' : Z ⊕ Z' → Option W} (h : Shifted π δ T T') {z : Z} {φ : W} (e : T (.inr (π z)) = some φ) (v : W) :
    Shifted π δ (put T (.inl z) (v + δ z φ)) (put T' (.inl z) v) := by
  refine ⟨fun y => by simp [h.1], fun z' => ?_⟩
  by_cases c : z' = z
  · subst c; exact .inr ⟨φ, v, by simpa, by simp, by simp⟩
  · simpa [update_apply, c] using h.2 z'
theorem shear_at [Fintype W] (μ : PMF W) (p : Both Z Z' W α) {T T' : Z ⊕ Z' → Option W} (h : Shifted π δ T T') :
    lazy (Sum.elim (fun _ => unif W) fun _ => μ) (p.via (shearing π δ)) T' = lazy (Sum.elim (fun _ => unif W) fun _ => μ) p T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b h)
  | ask c k ih =>
    rcases c with z | y
    · have key {T T' : Z ⊕ Z' → Option W} (h : Shifted π δ T T') {φ : W} (e : T (.inr (π z)) = some φ) :
          lazy (Sum.elim (fun _ => unif W) fun _ => μ) (.ask (.inl z) fun v => (k (v + δ z φ)).via (shearing π δ) : Both Z Z' W α) T' =
            lazy (Sum.elim (fun _ => unif W) fun _ => μ) (.ask (.inl z) k) T := by
        rcases h.2 z with ⟨a, b⟩ | ⟨φ', v, a, b, c⟩
        · rw [lazy_ask_none _ a, lazy_ask_none _ b]
          exact (congrArg (unif W).bind (funext fun v => ih _ (h.left e v))).trans
            (Reprogram.unif_equiv (Equiv.addRight (δ z φ)) fun v => lazy _ (k v) (put T (.inl z) v))
        · rw [lazy_ask_some _ b, lazy_ask_some _ c, Option.some.inj (e.symm.trans a)]; exact ih _ h
      show lazy _ (.ask (.inr (π z)) fun φ => .ask (.inl z) fun v => (k (v + δ z φ)).via (shearing π δ) : Both Z Z' W α) T' = _
      cases e : T (.inr (π z)) with
      | some φ => rw [lazy_ask_some _ ((h.1 _).trans e)]; exact key h e
      | none =>
        rw [lazy_ask_none _ ((h.1 _).trans e), ← fill _ e]
        exact congrArg μ.bind (funext fun φ => key (h.right e φ) (put_self ..))
    · show lazy _ (.ask (.inr y) fun v => (k v).via (shearing π δ) : Both Z Z' W α) T' = _
      cases e : T (.inr y) with
      | some φ => rw [lazy_ask_some _ ((h.1 _).trans e), lazy_ask_some _ e]; exact ih _ h
      | none =>
        rw [lazy_ask_none _ ((h.1 _).trans e), lazy_ask_none _ e]
        exact congrArg μ.bind (funext fun φ => ih _ (h.right e φ))

theorem lazy_congr {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have one (p p' : Prog Z V Bool) (h : ∀ g, fixed g p true = fixed g p' true) :=
    Hop.lazy_le ν p p' (pure false) 1 0 fun g => by simp [h g]
  have z : lazy ν (pure false) (fun _ => none) true = 0 := by simp [lazy_pure]
  exact le_antisymm (by simpa [z] using one p p' h) (by simpa [z] using one p' p fun g => (h g).symm)
theorem shear [Fintype W] (μ : PMF W) {p p' : Both Z Z' W Bool} (h : ∀ g, fixed (sheared π δ g) p true = fixed g p' true) :
    lazy (Sum.elim (fun _ => unif W) fun _ => μ) p (fun _ => none) true =
      lazy (Sum.elim (fun _ => unif W) fun _ => μ) p' (fun _ => none) true := by
  rw [← shear_at (π := π) (δ := δ) μ p (T' := fun _ => none) ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩]
  exact lazy_congr _ fun g => by rw [fixed_shearing, h]
end Graupel.Proof.Offsets
