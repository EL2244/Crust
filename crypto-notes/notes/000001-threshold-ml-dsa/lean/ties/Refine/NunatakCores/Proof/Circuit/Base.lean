import Refine.NunatakCores.Statement.Circuit
import Rust.Std.Spec
/-! # Scripts: steps, lists and gates that always return -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open Refine.SeedEngine.Batch.Build (vec)
variable {C α β σ : Type}

theorem bind_ok {m : Result α} {k : α → Result β} {y} (h : m >>= k = ok y) : ∃ a, m = ok a ∧ k a = ok y := by
  induction m using Result.cases <;> simp_all
theorem run_bind (x : Script C α) (f : α → Script C β) (c : C) : (x >>= f) c = x c >>= fun r => f r.1 r.2 := rfl
theorem run_pure (a : α) (c : C) : (pure a : Script C α) c = ok (a, c) := rfl
theorem run_map (g : α → β) (x : Script C α) (c : C) : (g <$> x) c = x c >>= fun r => ok (g r.1, r.2) := rfl
theorem run_bind_ok {x : Script C α} {f : α → Script C β} {c y} (h : (x >>= f) c = ok y) : ∃ a d, x c = ok (a, d) ∧ f a d = ok y := by
  obtain ⟨⟨a, d⟩, h1, h2⟩ := bind_ok (run_bind x f c ▸ h); exact ⟨a, d, h1, h2⟩
theorem item_ok {l : List α} {i : ℕ} {c d : C} {x} (h : item l i c = ok (x, d)) : l[i]? = some x ∧ d = c := by
  unfold item at h; split at h <;> simp_all
theorem item_eq {l : List α} {i : ℕ} (c : C) (h : i < l.length) : item l i c = ok (l[i], c) := by simp [item, h]
theorem spec_of_eq {m : Result α} {y} {Q : α → Prop} (h : m = ok y) (q : Q y) : m ⦃ r => Q r ⦄ := by subst h; exact .ret q
theorem vec_val {l : List α} (h : l.length < 2 ^ 32) : (vec l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [Batch.Build.vec, this]
theorem vec_of_val (v : alloc.vec.Vec α) : vec v.val = v := by
  have : v.val.length ≤ Usize.max := by scalar_tac
  simp [Batch.Build.vec, this]

/-- A fold over a list, with an invariant on the items that are done. -/
theorem foldlM_spec (l : List α) (f : σ → α → Script C σ) (I : List α → σ → C → Prop) (s : σ) (c : C) (h0 : I [] s c)
    (hs : ∀ pre a post s c, l = pre ++ a :: post → I pre s c → f s a c ⦃ s' c' => I (pre ++ [a]) s' c' ⦄) :
    l.foldlM f s c ⦃ s' c' => I l s' c' ⦄ := by
  suffices h : ∀ post pre s c, l = pre ++ post → I pre s c → post.foldlM f s c ⦃ s' c' => I l s' c' ⦄ from h l [] s c rfl h0
  intro post; induction post with
  | nil => rintro pre s c rfl h; exact .ret (by simpa using h)
  | cons a post ih =>
    intro pre s c e h
    rw [List.foldlM_cons, run_bind]
    exact spec_bind (hs pre a post s c e h) fun ⟨s', c'⟩ h' => ih (pre ++ [a]) s' c' (by simp [e]) h'
/-- The same for a map. -/
theorem mapM_spec (l : List α) (f : α → Script C β) (I : List α → List β → C → Prop) (c : C) (h0 : I [] [] c)
    (hs : ∀ pre a post out c, l = pre ++ a :: post → I pre out c → f a c ⦃ b c' => I (pre ++ [a]) (out ++ [b]) c' ⦄) :
    l.mapM f c ⦃ out c' => I l out c' ⦄ := by
  suffices h : ∀ post pre out c, l = pre ++ post → I pre out c → post.mapM f c ⦃ r c' => I l (out ++ r) c' ⦄ by
    simpa using h l [] [] c rfl h0
  intro post; induction post with
  | nil => rintro pre s c rfl h; exact .ret (by simpa using h)
  | cons a post ih =>
    intro pre out c e h
    rw [List.mapM_cons, run_bind]
    refine spec_bind (hs pre a post out c e h) fun ⟨b, c'⟩ h' => ?_
    rw [run_bind]
    exact spec_bind (ih (pre ++ [a]) _ c' (by simp [e]) h') fun ⟨r, d⟩ h'' => .ret (by simpa using h'')

/-- A state with a count of its size, and the relation of a later state to an earlier one. -/
structure Counted (St : C → ℕ → Prop) (Ext : C → C → Prop) : Prop where
  refl : ∀ c, Ext c c
  trans : ∀ {a b c}, Ext a b → Ext b c → Ext a c
  mono : ∀ {c n m}, St c n → n ≤ m → St c m
/-- A map whose turns cost K each, and give facts that last. -/
theorem Counted.mapM {St : C → ℕ → Prop} {Ext} (S : Counted St Ext) (l : List α) (f : α → Script C β) (R : α → β → C → Prop) (K : ℕ)
    {c₀ n₀} (h0 : St c₀ n₀) (hn : n₀ + l.length * K < 2 ^ 31) (lasts : ∀ a b c c', Ext c c' → R a b c → R a b c')
    (hs : ∀ a ∈ l, ∀ c n, Ext c₀ c → St c n → n + K < 2 ^ 31 → f a c ⦃ b c' => St c' (n + K) ∧ Ext c c' ∧ R a b c' ⦄) :
    l.mapM f c₀ ⦃ out c' => St c' (n₀ + l.length * K) ∧ Ext c₀ c' ∧ List.Forall₂ (R · · c') l out ⦄ := by
  refine mapM_spec l f (fun pre out c => St c (n₀ + pre.length * K) ∧ Ext c₀ c ∧ List.Forall₂ (R · · c) pre out) c₀
    ⟨by simpa using h0, S.refl _, .nil⟩ ?_
  rintro pre a post out c e ⟨h1, h2, h3⟩
  have : (pre.length + 1) * K ≤ l.length * K := Nat.mul_le_mul_right _ (by simp [e])
  refine spec_mono (hs a (by simp [e]) c _ h2 h1 (by rw [Nat.add_mul] at this; omega)) ?_
  rintro ⟨b, c'⟩ ⟨u, v, w⟩
  exact ⟨by simpa [Nat.add_mul, Nat.add_assoc] using u, S.trans h2 v,
    List.rel_append (h3.imp fun _ _ => lasts _ _ _ _ v) (.cons w .nil)⟩

/-- Gates that return on the wires that a state has, at these costs. -/
structure Steady {B P : Type} (G : circuit.Gates C B P) (St : C → ℕ → Prop) (Ext : C → C → Prop) (Has : C → B → Prop)
    (Pub : C → P → Prop) (M : ℕ) : Prop extends Counted St Ext where
  has : ∀ {c c' a}, Ext c c' → Has c a → Has c' a
  pub : ∀ {c c' a}, Ext c c' → Pub c a → Pub c' a
  ready : ∀ {c n a}, St c n → Has c a → Gate.ready G a c ⦃ _r c' => c' = c ⦄
  xor : ∀ {c n a b}, St c n → n + 1 < 2 ^ 31 → Has c a → Has c b → Gate.xor G a b c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has c' w ⦄
  not : ∀ {c n a}, St c n → n + 1 < 2 ^ 31 → Has c a → Gate.not G a c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has c' w ⦄
  and : ∀ {c n a p}, St c n → n + 1 < 2 ^ 31 → Has c a → Pub c p → Gate.and G a p c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has c' w ⦄
  flip : ∀ {c n a p}, St c n → n + 1 < 2 ^ 31 → Has c a → Pub c p → Gate.flip G a p c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has c' w ⦄
  keep : ∀ {c n l e}, St c n → n + (l.length + 3) * M < 2 ^ 31 → l ≠ [] → (∀ x ∈ l, Has c x.1 ∧ Has c x.2) → (∀ a ∈ e, Has c a) →
    Gate.keep G l e c ⦃ w c' => St c' (n + (l.length + 3) * M) ∧ Ext c c' ∧ Has c' w ⦄

end Refine.NunatakCores.Proof
