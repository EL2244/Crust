import Common.LowBits.Proof.GameWorld
import Common.Tools.Mean
/-! # Worlds in which a new input of the hash gets a uniform answer -/
noncomputable section
namespace Common.LowBits
open Classical Function Finset
open scoped ENNReal
variable {W : World} {μ : PMF (Rho × Mat)} {α β : Type}

/-- No answer is fixed at the start, a new input gets a uniform answer, and a call fixes no answer but its own. -/
structure Lazy (T : Settles W μ) : Prop where
  start : ∀ s ∈ W.env.start.support, ∀ x o, ¬ T.Has s x o
  fresh : ∀ s x, (∀ o, ¬ T.Has s x o) →
    ∃ next : Out → W.env.σ, lawWith W.env.answer (W.hash x) s = (unif Out).map fun o => (o, next o)
  only : ∀ s x, ∀ r ∈ (lawWith W.env.answer (W.hash x) s).support, ∀ y o, T.Has r.2 y o → y = x ∨ T.Has s y o

theorem tabled_only {Q : Type} {R : Q → Type} (ν : (x : Q) → PMF (R x)) (T : (x : Q) → Option (R x)) (x : Q) :
    ∀ r ∈ (tabled ν x T).support, ∀ y o, r.2 y = some o → y = x ∨ T y = some o := by
  intro r hr y o h
  cases e : T x with
  | some v =>
    rw [random_some ν e, PMF.mem_support_pure_iff] at hr
    subst hr
    exact .inr h
  | none =>
    rw [random_none ν e, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    by_cases xy : y = x
    · exact .inl xy
    · exact .inr ((update_of_ne xy (some v) T).symm.trans h)
theorem lazyRom : Lazy settlesRom where
  start s hs x o h := by
    obtain rfl : s = fun _ => none := (PMF.mem_support_pure_iff ..).1 hs
    cases h
  fresh T x h := ⟨_, (lawWith_call ..).trans (random_none _ (Option.eq_none_iff_forall_ne_some.2 h))⟩
  only T x r hr := tabled_only _ T x r (lawWith_call (tabled fun _ : Bytes => unif Out) x T ▸ hr)
theorem lazyRomWith {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Lazy (settlesRomWith ν) where
  start s hs x o h := by
    obtain rfl : s = fun _ => none := (PMF.mem_support_pure_iff ..).1 hs
    cases h
  fresh T x h := ⟨_, (lawWith_call ..).trans (random_none _ (Option.eq_none_iff_forall_ne_some.2 h))⟩
  only T x r hr y o h :=
    (tabled_only _ T (Sum.inl x) r ((lawWith_call ..).symm.trans rfl ▸ hr) (.inl y) o h).imp_left Sum.inl.inj

variable (T : Settles W μ)
/-- The state has fixed at most `n` answers. -/
def Few (s : W.env.σ) (n : ℕ) : Prop := ∃ D : Finset Bytes, #D ≤ n ∧ ∀ x o, T.Has s x o → x ∈ D
/-- The program fixes at most `m` more answers. -/
def Adds (p : W.Prog α) (m : ℕ) : Prop :=
  ∀ s n, Few T s n → ∀ r ∈ (lawWith W.env.answer p s).support, Few T r.2 (n + m)
variable {T}
theorem Few.mono {s : W.env.σ} {n n' : ℕ} (h : Few T s n) (e : n ≤ n') : Few T s n' :=
  h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem Adds.mono {p : W.Prog α} {m m' : ℕ} (h : Adds T p m) (e : m ≤ m') : Adds T p m' :=
  fun s n hs r hr => (h s n hs r hr).mono (by omega)
theorem adds_pure (a : α) : Adds T (pure a) 0 := fun s n hs r hr => by
  obtain rfl : r = (a, s) := (PMF.mem_support_pure_iff ..).1 hr
  exact hs
theorem adds_sample (p : PMF α) : Adds T (sample p) 0 := fun s n hs r hr => by
  obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain rfl : r = (a, s) := (PMF.mem_support_pure_iff ..).1 ha
  exact hs
theorem Adds.bind {p : W.Prog α} {f : α → W.Prog β} {m m' : ℕ} (h : Adds T p m) (h' : ∀ a, Adds T (f a) m') :
    Adds T (p >>= f) (m + m') := fun s n hs r hr => by
  rw [lawWith_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨r₁, h₁, h₂⟩ := hr
  exact add_assoc n m m' ▸ h' _ _ _ (h s n hs r₁ h₁) r h₂
theorem Lazy.adds (Z : Lazy T) (x : Bytes) : Adds T (W.hash x) 1 := fun s n ⟨D, hD, h⟩ r hr =>
  ⟨insert x D, (card_insert_le _ _).trans (by omega), fun y o e =>
    mem_insert.2 ((Z.only s x r hr y o e).imp_right (h y o))⟩

theorem mean_le_bad (p : PMF α) {g g' : α → ℝ≥0∞} {B : α → Prop} (h1 : ∀ a, g a ≤ 1)
    (h : ∀ a ∈ p.support, ¬ B a → g a ≤ g' a) : mean p g ≤ mean p g' + mean p fun a => oneIf (B a) :=
  Common.mean_le_add_bad p h1 h

/-- A call on a drawn input, then a call on the first 48 bytes of its answer: the second answer is uniform and independent
of the draw, unless one of the two inputs was met before. -/
theorem Lazy.two_calls (Z : Lazy T) {s : W.env.σ} {n : ℕ} (hs : Few T s n) (ν : PMF β) (inp : β → Bytes) {ε : ℝ≥0∞}
    (hit : ∀ D : Finset Bytes, #D ≤ n → mean ν (fun y => oneIf (inp y ∈ D)) ≤ ε)
    (Φ : β → Out → Out → W.env.σ → ℝ≥0∞) (Ψ : β → Out → ℝ≥0∞) (h1 : ∀ y o o' s', Φ y o o' s' ≤ 1)
    (hΦ : ∀ y o o' s', T.Has s' (take 48 o) o' → Φ y o o' s' ≤ Ψ y o') :
    mean ν (fun y => mean (lawWith W.env.answer (W.hash (inp y)) s) fun r =>
      mean (lawWith W.env.answer (W.hash (take 48 r.1)) r.2) fun r' => Φ y r.1 r'.1 r'.2) ≤
    mean ν (fun y => mean (unif Out) (Ψ y)) + (n + 1 : ℕ) / 2 ^ 384 + ε := by
  obtain ⟨D, hD, h⟩ := hs
  refine (mean_le_bad ν (B := fun y => inp y ∈ D) (g' := fun y => mean (unif Out) (Ψ y) + (n + 1 : ℕ) / 2 ^ 384)
    (fun y => mean_le fun _ _ => mean_le fun _ _ => h1 ..) fun y _ hy => ?_).trans ?_; swap
  · rw [mean_add, mean_const]
    exact add_le_add le_rfl (hit D hD)
  refine (mean_le_bad _ (B := fun r => take 48 r.1 ∈ insert (inp y) D) (g' := fun _ => mean (unif Out) (Ψ y))
    (fun r => mean_le fun _ _ => h1 ..) fun r hr new => ?_).trans ?_
  · obtain ⟨next, e⟩ := Z.fresh r.2 (take 48 r.1) fun o c =>
      new (mem_insert.2 ((Z.only s _ r hr _ o c).imp_right (h _ o)))
    refine le_trans (mean_mono_on fun r' hr' => hΦ y r.1 r'.1 r'.2 (T.learns _ _ r' hr').1) ?_
    rw [e, mean_map]
  · obtain ⟨next, e⟩ := Z.fresh s (inp y) fun o c => hy (h _ o c)
    rw [mean_const, e, mean_map]
    refine add_le_add le_rfl (Common.mean_take_set 48 (by norm_num) (↑(insert (inp y) D) : Set Bytes) (n + 1) ?_)
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (card_insert_le _ _).trans (by omega)
end Common.LowBits
