import Common.OracleGames.Proof.RelayTop
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # One relay after another -/
noncomputable section
namespace Common
open Classical Function
variable {Q Q' G Z Z₀ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type}

/-- The program with its side oracles named in the second part of a sum. -/
def right : Prog (G ⊕ Z) (Two RG V) β → Prog (G ⊕ Z₀ ⊕ Z) (Two RG (Two V₀ V)) β
  | .ret a => .ret a
  | .draw p k => .draw p fun b => right (k b)
  | .ask (.inl g) k => .ask (.inl g) fun r => right (k r)
  | .ask (.inr z) k => .ask (.inr (.inr z)) fun r => right (k r)
def beside (T₀ : Side V₀) (T : Side V) : Side (Two V₀ V) | .inl z => T₀ z | .inr z => T z
def laws (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z)) : (z : Z₀ ⊕ Z) → PMF (Two V₀ V z)
  | .inl z => ν₀ z | .inr z => ν z
theorem beside_left [DecidableEq (Z₀ ⊕ Z)] (T₀ : Side V₀) (T : Side V) (z : Z₀) (v : V₀ z) :
    update (beside T₀ T) (.inl z) (some v) = beside (update T₀ z (some v)) T := by
  funext y
  rcases y with y | y
  · by_cases e : y = z
    · subst e; simp [beside]
    · rw [update_of_ne (by simpa using e)]; simp [beside, update_of_ne e]
  · rw [update_of_ne (by simp)]; rfl
theorem beside_right [DecidableEq (Z₀ ⊕ Z)] (T₀ : Side V₀) (T : Side V) (z : Z) (v : V z) :
    update (beside T₀ T) (.inr z) (some v) = beside T₀ (update T z (some v)) := by
  funext y
  rcases y with y | y
  · rw [update_of_ne (by simp)]; rfl
  · by_cases e : y = z
    · subst e; simp [beside]
    · rw [update_of_ne (by simpa using e)]; simp [beside, update_of_ne e]
theorem down_right (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z)) (t : Prog (G ⊕ Z) (Two RG V) β) (T₀ : Side V₀)
    (T : Side V) : down (laws ν₀ ν) (right t) (beside T₀ T) = (fun r => (r.1, beside T₀ r.2)) <$> down ν t T := by
  induction t generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with g | z
    · exact congrArg _ (funext fun r => ih r T)
    · cases h : T z with
      | some v => rw [down_some _ k h]; exact (down_some (laws ν₀ ν) (z := Sum.inr z) (T := beside T₀ T) _ h).trans (ih v T)
      | none =>
        rw [down_none _ k h]
        exact (down_none (laws ν₀ ν) (z := Sum.inr z) (T := beside T₀ T) _ h).trans 
          (congrArg (Prog.draw (ν z)) (funext fun v => (congrArg (down _ _) (@beside_right _ _ _ _ (_) T₀ T z v)).trans (ih v _)))
theorem plain_right {a : G → Bool} {t : Prog (G ⊕ Z) (Two RG V) β} {k : ℕ} (h : Law.Plain (Sum.elim a fun _ => true) t k) :
    Law.Plain (Sum.elim a fun _ => true) (right (V₀ := V₀) t) k := by
  induction t generalizing k with
  | ret a => trivial
  | draw p c ih => exact h
  | ask y c ih => rcases y with g | z <;> exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem right_map (f : β → γ) (t : Prog (G ⊕ Z) (Two RG V) β) : right (V₀ := V₀) (f <$> t) = f <$> right t := by
  induction t with
  | ret a => rfl
  | draw p c ih => exact congrArg _ (funext ih)
  | ask y c ih => rcases y with g | z <;> exact congrArg _ (funext ih)
/-- The second relay answers the calls of the first, and passes the first one's side calls on. -/
def Relay.inner (W : Relay R' RG) (V₀ : Z₀ → Type) :
    (y : Q' ⊕ Z₀) → W.σ → Prog (G ⊕ Z₀ ⊕ W.Z) (Two RG (Two V₀ W.V)) (Two R' V₀ y × W.σ)
  | .inl x, s => right (W.answer x s)
  | .inr z, s => .ask (.inr (.inl z)) fun v => .ret (v, s)
def Relay.comp (W₀ : Relay R R') (W : Relay R' RG) : Relay R RG :=
  ⟨W₀.σ × W.σ, W₀.Z ⊕ W.Z, Two W₀.V W.V, laws W₀.ν W.ν, (W₀.start, W.start), Law.nest W₀.answer (W.inner W₀.V)⟩
variable (W : Relay R' RG) (ν₀ : (z : Z₀) → PMF (V₀ z))
theorem down_inner_call (x : Q') (k : R' x → Prog (Q' ⊕ Z₀) (Two R' V₀) β) (s : W.σ) (T₀ : Side V₀) (T : Side W.V) :
    down (laws ν₀ W.ν) ((Prog.ask (.inl x) k).serve (W.inner V₀) s) (beside T₀ T) = (down W.ν (W.answer x s) T).bind fun r =>
      down (laws ν₀ W.ν) ((k r.1.1).serve (W.inner V₀) r.1.2) (beside T₀ r.2) := by
  rw [Prog.serve, down_bind]
  exact (congrArg (Prog.bind · _) (down_right ν₀ W.ν _ T₀ T)).trans (Law.map_bind ..)
theorem down_inner_some {z : Z₀} {v : V₀ z} (k : V₀ z → Prog (Q' ⊕ Z₀) (Two R' V₀) β) (s : W.σ) {T₀ : Side V₀}
    (T : Side W.V) (e : T₀ z = some v) : down (laws ν₀ W.ν) ((Prog.ask (.inr z) k).serve (W.inner V₀) s) (beside T₀ T) =
      down (laws ν₀ W.ν) ((k v).serve (W.inner V₀) s) (beside T₀ T) :=
  down_some (laws ν₀ W.ν) (z := Sum.inl z) (T := beside T₀ T) _ e
theorem down_inner_none {z : Z₀} (k : V₀ z → Prog (Q' ⊕ Z₀) (Two R' V₀) β) (s : W.σ) {T₀ : Side V₀}
    (T : Side W.V) (e : T₀ z = none) : down (laws ν₀ W.ν) ((Prog.ask (.inr z) k).serve (W.inner V₀) s) (beside T₀ T) =
      .draw (ν₀ z) fun v => down (laws ν₀ W.ν) ((k v).serve (W.inner V₀) s) (beside (update T₀ z (some v)) T) :=
  (down_none (laws ν₀ W.ν) (z := Sum.inl z) (T := beside T₀ T) _ e).trans
    (congrArg (Prog.draw (ν₀ z)) (funext fun v => congrArg (down _ _) (@beside_left _ _ _ _ (_) T₀ T z v)))
theorem go_inner (u : Prog (Q' ⊕ Z₀) (Two R' V₀) β) (F : β × Side V₀ → Prog Q' R' γ)
    (F' : β → W.σ → Side (Two V₀ W.V) → Prog G RG γ) (h : ∀ b s T₀ T, F' b s (beside T₀ T) = W.go (F (b, T₀)) s T) (s T₀ T) :
    ((down (laws ν₀ W.ν) (u.serve (W.inner V₀) s) (beside T₀ T)).bind fun r => F' r.1.1 r.1.2 r.2) =
      W.go ((down ν₀ u T₀).bind F) s T := by
  induction u generalizing s T₀ T with
  | ret a => exact h a s T₀ T
  | draw p k ih => exact congrArg _ (funext fun b => ih b s T₀ T)
  | ask y k ih =>
    rcases y with x | z
    · rw [down_inner_call, Law.bind_assoc]; exact congrArg _ (funext fun r => ih r.1.1 r.1.2 T₀ r.2)
    · cases e : T₀ z with
      | some v => rw [down_some _ k e, down_inner_some W ν₀ k s T e]; exact ih v s T₀ T
      | none => rw [down_none _ k e, down_inner_none W ν₀ k s T e]; exact congrArg _ (funext fun v => ih v s _ T)
theorem down_comp (W₀ : Relay R R') (x : Q) (s₀ : W₀.σ) (s : W.σ) (J : Side (Two W₀.V W.V)) :
    down (W₀.comp W).ν ((W₀.comp W).answer x (s₀, s)) J = (fun r => ((r.1.1.1, r.1.1.2, r.1.2), r.2)) <$>
      down (laws W₀.ν W.ν) ((W₀.answer x s₀).serve (W.inner W₀.V) s) J := down_bind ..
theorem beside_none : (beside (fun _ => none) fun _ => none : Side (Two V₀ V)) = fun _ => none := by
  funext y; rcases y with y | y <;> rfl
theorem run_comp (W₀ : Relay R R') (p : Prog Q R α) : (W₀.comp W).run p = W.run (W₀.run p) := by
  have all : ∀ s₀ s T₀ T, (W₀.comp W).go p (s₀, s) (beside T₀ T) = W.go (W₀.go p s₀ T₀) s T := by
    induction p with
    | ret a => exact fun _ _ _ _ => rfl
    | draw p k ih => exact fun s₀ s T₀ T => congrArg _ (funext fun b => ih b s₀ s T₀ T)
    | ask x k ih =>
      intro s₀ s T₀ T
      refine (congrArg (Prog.bind · _) (down_comp W W₀ x s₀ s _)).trans ((Law.map_bind ..).trans ?_)
      exact go_inner W W₀.ν (W₀.answer x s₀) (fun r => W₀.go (k r.1.1) r.1.2 r.2)
        (fun b s J => (W₀.comp W).go (k b.1) (b.2, s) J)
        (fun b s T₀ T => ih b.1 b.2 s T₀ T) s T₀ T
  rw [Relay.run_eq, Relay.run_eq, Relay.run_eq, ← all, beside_none]; rfl
variable {o : Q → Bool} {o' : Q' → Bool} {a c : G → Bool} {k : ℕ}
theorem mine_inner (h : Law.Pointwise o' (Sum.elim a fun _ => true) k W.answer) (b : Bool) (u : Prog (Q' ⊕ Z₀) (Two R' V₀) β)
    (F : β × Side V₀ → Prog Q' R' γ) {P₀ : β × Side V₀ → ℕ → Prop} {s T₀ T} {n₀ n N : ℕ}
    (h₀ : Law.Spends (fun x => o' x && b) (down ν₀ u T₀) n₀ P₀) (m : W.Mine o' c ((down ν₀ u T₀).bind F) s T n)
    (l : n + k * n₀ ≤ N) :
    Law.Spends (fun g => c g && b) (down (laws ν₀ W.ν) (u.serve (W.inner V₀) s) (beside T₀ T)) N fun r j => ∃ T₀ T n₀ n,
      r.2 = beside T₀ T ∧ P₀ (r.1.1, T₀) n₀ ∧ W.Mine o' c (F (r.1.1, T₀)) r.1.2 T n ∧ n + k * n₀ ≤ j := by
  induction u generalizing s T₀ T n₀ n N with
  | ret y => exact ⟨T₀, T, n₀, n, rfl, h₀, m, l⟩
  | draw p f ih => exact fun y hy => ih y (h₀ y hy) (m y hy) l
  | ask y f ih =>
    rcases y with x | z
    · rw [down_inner_call, Law.spends_bind]
      obtain ⟨c1, c2⟩ := h₀
      dsimp only at c1 c2
      by_cases e : (o' x && b) = true
      · rw [e] at c1 c2; obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' c1
        exact (spends_two (d := k * n₀) m (W.calls_answer c h (Bool.and_eq_true_iff.1 e).1 s T)
          (fun g hg => .inr (Bool.and_eq_true_iff.1 hg).1) (by simp [Nat.mul_add] at l; omega)).imp
          fun r j ⟨i, e', l'⟩ => ih _ (c2 _) e' (by simpa using l')
      · rw [Bool.not_eq_true] at e; rw [e] at c2
        exact (spends_two (d := k * n₀) m (calls_none _)
          (fun g hg => .inl (by revert e hg; cases o' x <;> cases b <;> simp)) (by omega)).imp
          fun r j ⟨i, e', l'⟩ => ih _ (c2 _) e' (by simpa using l')
    · cases e : T₀ z with
      | some v => rw [down_some _ f e] at h₀ m; rw [down_inner_some W ν₀ f s T e]; exact ih v h₀ m l
      | none =>
        rw [down_none _ f e] at h₀ m; rw [down_inner_none W ν₀ f s T e]
        exact fun v hv => ih v (h₀ v hv) (m v hv) l
theorem fits_comp (W₀ : Relay R R') {p : Prog Q R α} {k₀ n₀ n : ℕ} (pos : 0 < k) (f₀ : W₀.Fits o o' o' p k₀ n₀)
    (f : W.Fits o' a c (W₀.run p) k n) : (W₀.comp W).Fits o a c p (k₀ * k) (n + k * n₀) := by
  have inner : Law.Pointwise (Sum.elim o' fun _ => true) (Sum.elim a fun _ => true) k (W.inner W₀.V) := by
    rintro (x | z) s hx
    · obtain ⟨g, pl, e⟩ := f.1 x s hx
      exact ⟨right g, plain_right pl, (congrArg right e).trans (right_map ..)⟩
    · exact ⟨.ask (.inr (.inl z)) .ret, ⟨rfl, pos, fun _ => trivial⟩, rfl⟩
  have all (p : Prog Q R α) : ∀ s₀ s T₀ T n₀ n N, W₀.Mine o o' p s₀ T₀ n₀ → W.Mine o' c (W₀.go p s₀ T₀) s T n →
      n + k * n₀ ≤ N → (W₀.comp W).Mine o c p (s₀, s) (beside T₀ T) N := by
    induction p with
    | ret _ => exact fun _ _ _ _ _ _ _ _ _ _ => trivial
    | draw p g ih => exact fun s₀ s T₀ T n₀ n N u v l b hb => ih b s₀ s T₀ T n₀ n N (u b hb) (v b hb) l
    | ask x g ih =>
      intro s₀ s T₀ T n₀ n N u v l
      refine (Eq.to_iff (congrArg (Law.Spends _ · N _) (down_comp W W₀ x s₀ s _))).2 (Law.spends_map.2 ?_)
      refine (mine_inner W W₀.ν f.1 (!o x) _ _ u v l).imp ?_
      rintro r j ⟨T₀, T, n₀, n, e, u, v, l⟩
      exact (show (W₀.comp W).Mine o c _ (_, _) r.2 j from e ▸ ih _ _ _ T₀ T n₀ n j u v l)
  refine ⟨f₀.1.nest inner, (W₀.comp W).mine_iff.2 ?_⟩
  have := all p _ _ _ _ _ _ _ (W₀.mine_iff.1 f₀.2) (W₀.run_eq p ▸ W.mine_iff.1 f.2) le_rfl
  rwa [beside_none] at this
theorem Relay.Fits.mono {W : Relay R RG} {p : Prog Q R α} {k k' n n' : ℕ} (f : W.Fits o a c p k n) (l : k ≤ k') (l' : n ≤ n') :
    W.Fits o a c p k' n' := ⟨f.1.mono l, Law.calls_mono f.2 l'⟩
end Common
