import Glaze.Finer.Game.Proof.Generated.WireSealsPlan
import Glaze.Finer.Game.Proof.Generated.WireServiceTools
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFoldsTools` for cells of 11 bits and more signers.
/-! # Values that ignore early reads, and simulations between the desk and the inner game -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Fold
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {α β γ δ : Type} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {z : Stock π R₀}

theorem ro_comm {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (y y' : Z) (T : Tab V) (F : V y' → Tab V → ℝ≥0∞) :
    mean (ro ν y T) (fun r => mean (ro ν y' r.2) fun s => F s.1 s.2) = mean (ro ν y' T) fun s => mean (ro ν y s.2) fun r => F s.1 r.2 := by
  by_cases e : y = y'
  · subst e
    rcases h : T y with _ | v
    · simp only [ro_none ν h, mean_map, fun v => ro_some ν (update_self y (some v) T), mean_pure]
    · simp only [ro_some ν h, mean_pure]
  · have e' : y' ≠ y := Ne.symm e
    rcases h : T y with _ | v <;> rcases h' : T y' with _ | v'
    · simp only [ro_none ν h, ro_none ν h', mean_map, fun v => ro_none ν ((update_of_ne e' (some v) T).trans h'),
        fun v => ro_none ν ((update_of_ne e (some v) T).trans h)]
      rw [mean_comm]; simp only [update_comm e]
    · simp only [ro_none ν h, ro_some ν h', mean_map, mean_pure, fun v => ro_some ν ((update_of_ne e' (some v) T).trans h')]
    · simp only [ro_some ν h, ro_none ν h', mean_map, mean_pure, fun v => ro_some ν ((update_of_ne e (some v) T).trans h)]
    · simp only [ro_some ν h, ro_some ν h', mean_pure]
/-- A read of the table of channels does not move the value. -/
def Still (F : Tabs Γ → ℝ≥0∞) : Prop := ∀ y t, mean (ro Ora₆.law y t.six) (fun r => F { t with six := r.2 }) = F t
theorem still_read (y : Ora₆ Γ.ρ) {F : y.Ans × Tabs Γ → ℝ≥0∞} (h : ∀ a, Still fun t => F (a, t)) : Still fun t => mean (t.read y) F := fun y' t => by
  simp only [Tabs.read, mean_map]
  rw [ro_comm Ora₆.law y' y t.six fun a T => F (a, { t with six := T })]
  exact congrArg _ (funext fun s => h s.1 y' { t with six := s.2 })
theorem still_low (y : Chan Γ) {F : y.Ans × Tabs Γ → ℝ≥0∞} (h : ∀ a, Still fun t => F (a, t)) : Still fun t => mean (low C 4 z y t) F := by
  have key (x s) {F : B32 × Tabs Γ → ℝ≥0∞} (h : ∀ a, Still fun t => F (a, t)) : Still fun t => mean (t.keyAt C 4 z x s) F := by
    simp only [Tabs.keyAt, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, or_self, false_and, if_false]
    exact still_read (point C z x s) h
  cases y with
  | hash y => intro y' t; simp only [low, mean_map]; rw [mean_comm]; exact congrArg _ (funext fun s => h s.1 y' { t with five := s.2 })
  | pub y => exact still_read y h
  | key x s =>
    simp only [low]; split
    · simpa only [mean_pure'] using h 0
    · exact key x s h
  | hid x j =>
    simp only [low]; split
    · simpa only [mean_pure'] using h _
    by_cases hx : Hidden C z x
    · simp only [hx, true_and, Nat.reduceLeDiff, true_or, if_true, mean_map]
      intro y' t
      by_cases f : x ∉ t.names ∧ cap Γ R₀ ≤ #t.names
      · simp only [f, not_false_eq_true, and_self, not_true_eq_false, if_false]
        rw [mean_comm]; exact congrArg _ (funext fun s => h s.1 y' { t with apart := s.2 })
      · simp only [f, not_false_eq_true, if_true]
        rw [mean_comm]; exact congrArg _ (funext fun s => h s.1 y' { t with apart := s.2, names := insert x t.names })
    · simp only [hx, false_and, if_false, mean_bind]
      refine key x 0 (F := fun r => mean (r.2.under r.1 x j) F) fun a => ?_
      cases j with
      | none => exact still_read (.mask a x.1 x.2.1 x.2.2) h
      | some U => exact still_read (.pad a U) h
theorem still_run (p : OnChan Γ α) {φ : α × Tabs Γ → ℝ≥0∞} (h : ∀ a, Still fun t => φ (a, t)) :
    Still fun t => mean (lawWith (low C 4 z) p t) φ := by
  induction p with
  | ret a => simpa only [lawWith, mean_pure] using h a
  | draw l k ih =>
    intro y t; simp only [lawWith, mean_bind]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b y t)
  | ask x k ih => simpa only [lawWith, mean_bind] using still_low x (F := fun r => mean (lawWith (low C 4 z) (k r.1) r.2) φ) ih

variable (C z) in
/-- The run of `p` at the last level lies below `μ`, for values that `P` relates. -/
def Sim (p : OnChan Γ α) (t : Tabs Γ) (μ : PMF β) (P : α × Tabs Γ → β → Prop) : Prop :=
  ∀ φ ψ, (∀ a, Still fun t => φ (a, t)) → (∀ a b, P a b → φ a ≤ ψ b) → mean (lawWith (low C 4 z) p t) φ ≤ mean μ ψ
namespace Sim
variable {p : OnChan Γ α} {t : Tabs Γ} {μ : PMF β} {P : α × Tabs Γ → β → Prop}
theorem bind {f : α → OnChan Γ γ} {ν : β → PMF δ} {P' : γ × Tabs Γ → δ → Prop} (h : Sim C z p t μ P)
    (h' : ∀ a b, P a b → Sim C z (f a.1) a.2 (ν b) P') : Sim C z (p >>= f) t (μ.bind ν) P' := fun φ ψ s l => by
  rw [mean_lawWith_seq, mean_bind]
  exact h _ _ (fun a => still_run (f a) s) fun a b e => h' a b e φ ψ s l
theorem pure {a : α} {b : β} (h : P (a, t) b) : Sim C z (Pure.pure a) t (PMF.pure b) P := fun φ ψ _ l => by
  rw [mean_lawWith_pure, mean_pure]; exact l _ _ h
theorem mono {P' : α × Tabs Γ → β → Prop} (h : Sim C z p t μ P) (i : ∀ a b, P a b → P' a b) : Sim C z p t μ P' :=
  fun φ ψ s l => h φ ψ s fun a b e => l a b (i a b e)
theorem map {f : α → γ} {g : β → δ} {P' : γ × Tabs Γ → δ → Prop} (h : Sim C z p t μ fun a b => P' (f a.1, a.2) (g b)) :
    Sim C z (f <$> p) t (μ.map g) P' := fun φ ψ s l => by
  rw [mean_lawWith_map, mean_map]; exact h _ _ (fun a => s (f a)) fun a b e => l _ _ e
theorem left {f : α → γ} {P' : γ × Tabs Γ → β → Prop} (h : Sim C z p t μ fun a b => P' (f a.1, a.2) b) : Sim C z (f <$> p) t μ P' :=
  fun φ ψ s l => by rw [mean_lawWith_map]; exact h _ _ (fun a => s (f a)) fun a b e => l _ _ e
theorem right {g : β → δ} {P' : α × Tabs Γ → δ → Prop} (h : Sim C z p t μ fun a b => P' a (g b)) : Sim C z p t (μ.map g) P' :=
  fun φ ψ s l => by rw [mean_map]; exact h _ _ s fun a b e => l _ _ e
/-- Both sides have one distribution below them. -/
theorem of_law {l : PMF γ} {f : γ → α × Tabs Γ} {g : γ → β} (e : lawWith (low C 4 z) p t = l.map f) (e' : μ = l.map g)
    (h : ∀ c, P (f c) (g c)) : Sim C z p t μ P := fun φ ψ _ i => by
  rw [e, e', mean_map, mean_map]; exact mean_mono _ fun c _ => i _ _ (h c)
/-- A read whose value is dropped. -/
theorem skip {p : OnChan Γ γ} {f : γ → OnChan Γ α} {q : OnChan Γ α} (e : ∀ c, f c = q)
    (r : (∃ c, lawWith (low C 4 z) p t = PMF.pure (c, t)) ∨ ∃ (y : Ora₆ Γ.ρ) (g : y.Ans → γ), lawWith (low C 4 z) p t = (t.read y).map fun r => (g r.1, r.2))
    (h : Sim C z q t μ P) : Sim C z (p >>= f) t μ P := fun φ ψ s l => by
  refine le_trans (le_of_eq ?_) (h φ ψ s l)
  rw [mean_lawWith_seq]; simp only [e]
  rcases r with ⟨c, r⟩ | ⟨y, g, r⟩
  · rw [r, mean_pure]
  · rw [r, mean_map, Tabs.read, mean_map]; exact still_run q s y t
theorem each {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {I : Tabs Γ → σ → Prop} {n : ℕ} {f : Fin n → OnChan Γ α}
    {g : Fin n → Prog Q R β} {V : Fin n → α → β → Prop}
    (e : ∀ k t s, I t s → Sim C z (f k) t (lawWith h (g k) s) fun a b => V k a.1 b.1 ∧ I a.2 b.2) {s : σ} (i : I t s) :
    Sim C z (Common.each n f) t (lawWith h (Common.each n g) s) fun a b => (∀ k, V k (a.1 k) (b.1 k)) ∧ I a.2 b.2 := by
  induction n generalizing t s with
  | zero => exact pure ⟨fun k => k.elim0, i⟩
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq]
    refine (e 0 t s i).bind fun a b v => ?_
    rw [lawWith_seq]
    refine (ih (fun k => e k.succ) v.2).bind fun a' b' v' => pure ⟨fun k => ?_, v'.2⟩
    exact Fin.cases v.1 (fun k => v'.1 k) k
theorem across {Q σ ι : Type} [Fintype ι] {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {I : Tabs Γ → σ → Prop} {f : ι → OnChan Γ α}
    {g : ι → Prog Q R α} (e : ∀ k t s, I t s → Sim C z (f k) t (lawWith h (g k) s) fun a b => a.1 = b.1 ∧ I a.2 b.2) {s : σ} (i : I t s) :
    Sim C z (Generated.across f) t (lawWith h (Generated.across g) s) fun a b => a.1 = b.1 ∧ I a.2 b.2 := by
  rw [Generated.across, Generated.across, map_eq_pure_bind, map_eq_pure_bind, lawWith_seq]
  exact (each (V := fun _ => Eq) (fun k => e _) i).bind fun a b v => pure ⟨by rw [funext v.1], v.2⟩
end Sim

/-- A loop of steps that draw nothing, each of which adds one index to the state. -/
theorem each_adds {Q σ ι : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} (E : Set ι → σ) (f : ι → Prog Q R α)
    (hf : ∀ k S, k ∉ S → ∃ a, lawWith h (f k) (E S) = PMF.pure (a, E (insert k S))) {n : ℕ} (e : Fin n → ι) (he : Injective e) (S : Set ι)
    (hS : ∀ k, e k ∉ S) : ∃ a, lawWith h (each n fun k => f (e k)) (E S) = PMF.pure (a, E (S ∪ Set.range e)) := by
  induction n generalizing S with
  | zero => exact ⟨Fin.elim0, by simp [each_zero, lawWith_pure, Set.range_eq_empty]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := hf (e 0) S (hS 0)
    obtain ⟨v, hv⟩ := ih (fun k => e k.succ) (he.comp (Fin.succ_injective n)) (insert (e 0) S) fun k m =>
      m.elim (fun m => Fin.succ_ne_zero k (he m)) (hS _)
    refine ⟨Fin.cons a v, ?_⟩
    rw [each_succ, lawWith_seq, ha, PMF.pure_bind, lawWith_seq, hv, PMF.pure_bind]
    have : insert (e 0) S ∪ Set.range (fun k : Fin n => e k.succ) = S ∪ Set.range e := by
      rw [Fin.range_fin_succ e, Set.insert_union, Set.union_insert]; rfl
    rw [this]; rfl

/-- Private oracles beside random oracles are random oracles. -/
theorem mean_aside {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z ⊕ Z') → PMF (Two V V' z)) (p : Prog (Z ⊕ Z') (Two V V') α)
    (φ : α → ℝ≥0∞) : mean ((Env.random fun z => ν (.inl z)).law (aside (fun z => ν (.inr z)) p)) φ =
    mean (lawWith (ro ν) p fun _ => none) fun r => φ r.1 := by
  let join (s : Tab V' × Tab V) : Tab (Two V V') := fun | .inl y => s.2 y | .inr y => s.1 y
  have e := lawWith_abs (h := Common.under (ro fun z => ν (.inl z)) (keeps fun z => ν (.inr z))) join (h' := ro ν) ?_ p (fun _ => none, fun _ => none)
  · have j : join (fun _ => none, fun _ => none) = fun _ => none := by funext y; cases y <;> rfl
    rw [← j, ← e, mean_map, Env.mean_law, aside]
    simp only [Env.random, mean_pure, mean_lawWith_map]
    exact mean_lawWith_serve _ _ _ _ _ _
  rintro (y | y) ⟨T', T⟩
  · refine ext_mean fun g => ?_
    simp only [Common.under, keeps, mean_map, mean_lawWith_map, lawWith_call]
    rcases h : T y with _ | v
    · rw [ro_none _ h, ro_none ν (z := .inl y) (T := join (T', T)) h, mean_map, mean_map]
      refine congrArg _ (funext fun v => congrArg g (Prod.ext rfl (funext fun x => ?_)))
      rcases x with x | x
      · by_cases q : x = y
        · subst q; simp [join]
        · simp [join, update_of_ne q, update_of_ne (Sum.inl_injective.ne q)]
      · simp [join]
    · rw [ro_some _ h, ro_some ν (z := .inl y) (T := join (T', T)) h, mean_pure, mean_pure]
  · refine ext_mean fun g => ?_
    simp only [Common.under, keeps, mean_map]
    rcases h : T' y with _ | v
    · rw [ro_none ν (z := .inr y) (T := join (T', T)) h, mean_map, mean_lawWith_map, mean_lawWith_sample]
      refine congrArg _ (funext fun v => congrArg g (Prod.ext rfl (funext fun x => ?_)))
      rcases x with x | x
      · simp [join]
      · by_cases q : x = y
        · subst q; simp [join]
        · simp [join, update_of_ne q, update_of_ne (Sum.inr_injective.ne q)]
    · rw [ro_some ν (z := .inr y) (T := join (T', T)) h, mean_pure, mean_lawWith_pure]

end Glaze.Game.Generated.Seal.Fold
