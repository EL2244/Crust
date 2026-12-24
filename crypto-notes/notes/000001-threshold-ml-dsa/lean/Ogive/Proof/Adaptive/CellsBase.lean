import Ogive.Proof.Adaptive.Tools
import Common.Tools.Product
/-! # Two hosts on tables that differ in unread cells, and the law of three parts with a given sum -/
noncomputable section
namespace Ogive.Adaptive
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {I Q Z α β γ σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {K : Set Z}

/-- Two hosts on one state have the same chance if their steps are coupled on the tables drawn so far. -/
theorem on_eq_tables {f : Prog Z V (I × σ)} {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} (Rel : σ → Tab V → Tab V → Prop)
    (first : ∀ r ∈ (lazyT ν f fun _ => none).support, Rel r.1.2 r.2 r.2)
    (step : ∀ x s T T', Rel s T T' → Both (fun r r' => r.1 = r'.1 ∧ Rel r.1.2 r.2 r'.2) (lazyT ν (h x s) T) (lazyT ν (h' x s) T'))
    (last : ∀ a s T T', Rel s T T' → lazy ν (l a s) T = lazy ν (l a s) T') (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (Game.on ν f h' l).chance A := by
  rw [chance_on, chance_on, play, play, lazy_bind, lazy_bind, bind_true, bind_true]
  simp only [lazy_run]
  refine congrArg _ (le_antisymm (avg_le_avg fun y hy => ?_) (avg_le_avg fun y hy => ?_))
  · refine val_le_rel (fun s t => s.1 = t.1 ∧ Rel s.1 s.2 t.2) ?_ ?_ _ _ _ ⟨rfl, first y hy⟩
    · rintro a ⟨s, T⟩ ⟨_, T'⟩ ⟨rfl, e⟩; exact (congrArg (· true) (last a s T T' e)).le
    · rintro x ⟨s, T⟩ ⟨_, T'⟩ F F' ⟨rfl, e⟩ k
      rw [avg_map, avg_map]
      refine (step x s T T' e).1 _ _ ?_
      rintro ⟨⟨r, s'⟩, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, e'⟩
      exact k r (s', T₁) (s', T₁') ⟨rfl, e'⟩
  · refine val_le_rel (fun t s => s.1 = t.1 ∧ Rel s.1 s.2 t.2) ?_ ?_ _ _ _ ⟨rfl, first y hy⟩
    · rintro a ⟨_, T'⟩ ⟨s, T⟩ ⟨rfl, e⟩; exact (congrArg (· true) (last a s T T' e)).ge
    · rintro x ⟨_, T'⟩ ⟨s, T⟩ F' F ⟨rfl, e⟩ k
      rw [avg_map, avg_map]
      refine (step x s T T' e).2 _ _ ?_
      rintro ⟨⟨r, s'⟩, T₁⟩ ⟨_, T₁'⟩ ⟨rfl, e'⟩
      exact k r (s', T₁') (s', T₁) ⟨rfl, e'⟩
theorem Both.of_map {Rel : α → β → Prop} (p : PMF α) (k : α → β) (h : ∀ a ∈ p.support, Rel a (k a)) : Both Rel p (p.map k) := by
  constructor <;> intro F F' e <;> rw [avg_map]
  exacts [avg_le_avg fun a ha => e _ _ (h a ha), avg_le_avg fun a ha => e _ _ (h a ha)]
theorem Both.of_maps {Rel : α → β → Prop} (p : PMF γ) (k : γ → α) (k' : γ → β) (h : ∀ c, Rel (k c) (k' c)) : Both Rel (p.map k) (p.map k') := by
  constructor <;> intro F F' e <;> rw [avg_map, avg_map]
  exacts [avg_le_avg fun a _ => e _ _ (h a), avg_le_avg fun a _ => e _ _ (h a)]
theorem patch_eq {T T' : Tab V} (h : ∀ z ∉ K, T' z = T z) : patch K T' T = T' := funext fun z => by
  unfold patch; split_ifs with c; exacts [rfl, (h z c).symm]
/-- A program that avoids K runs alike on two tables that agree off K, and leaves K as it was. -/
theorem Avoids.both {p : Prog Z V α} (h : Avoids K p) {T T' : Tab V} (e : ∀ z ∉ K, T' z = T z) {P : α → Prop} (l : Leaves P p) :
    Both (fun r r' => r.1 = r'.1 ∧ P r.1 ∧ (∀ z ∉ K, r'.2 z = r.2 z) ∧ ∀ z ∈ K, r'.2 z = T' z) (lazyT ν p T) (lazyT ν p T') := by
  have := h.law (ν := ν) T T'
  rw [patch_eq e] at this
  rw [this]
  exact Both.of_map _ _ fun r hr => ⟨rfl, leaves_of_path l r hr, fun z c => if_neg c, fun z c => if_pos c⟩
theorem Avoids.lazy_eq {p : Prog Z V α} (h : Avoids K p) {T T' : Tab V} (e : ∀ z ∉ K, T' z = T z) : lazy ν p T = lazy ν p T' := by
  have := h.law (ν := ν) T T'
  rw [patch_eq e] at this
  rw [lazy_eq_map, lazy_eq_map, this, PMF.map_comp]; rfl
theorem Avoids.keeps {p : Prog Z V α} (h : Avoids K p) (T : Tab V) : ∀ r ∈ (lazyT ν p T).support, ∀ z ∈ K, r.2 z = T z := by
  have := h.law (ν := ν) T T
  rw [patch_eq fun _ _ => rfl] at this
  intro r hr z c
  rw [this] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact if_pos c
/-- A draw against a program that reads new cells with the same law. -/
theorem Reads.both {δ : Type} {p : Prog Z V α} {q : PMF α} (h : Reads ν K p q) {T : Tab V} (hT : ∀ z ∈ K, T z = none) {Rel : β → δ → Prop}
    {A : α → PMF β} {B : α × Tab V → PMF δ} (k : ∀ r : α × Tab V, (∀ z ∉ K, r.2 z = T z) → Both Rel (A r.1) (B r)) :
    Both Rel (q.bind A) ((lazyT ν p T).bind B) := by
  obtain ⟨e, off⟩ := h T hT
  rw [← e, PMF.bind_map]
  constructor <;> intro F F' c <;> simp only [avg_eq_mean, mean_bind]
  exacts [mean_mono _ fun r hr => (k r (off r hr)).1 F F' c, mean_mono _ fun r hr => (k r (off r hr)).2 F F' c]
theorem Reads.sample (q : PMF α) : Reads ν K (sample q) q := fun T _ => by
  have e : lazyT ν (Common.sample q) T = q.map (·, T) := rfl
  rw [e, PMF.map_comp]
  refine ⟨PMF.map_id _, fun r hr y _ => ?_⟩
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rfl
theorem Reads.map {p : Prog Z V α} {q : PMF α} (h : Reads ν K p q) (k : α → β) : Reads ν K (k <$> p) (q.map k) :=
  (h.bind (K' := ∅) (fun a => Reads.pure (k a)) (by simp)).mono (by simp)
theorem Reads.next {K' K'' : Set Z} {p : Prog Z V α} {q : PMF α} {k : α → Prog Z V β} {q' : α → PMF β} (h : Reads ν K p q) (h' : ∀ a, Reads ν K' (k a) (q' a))
    (d : Disjoint K K') (i : K ⊆ K'') (i' : K' ⊆ K'') : Reads ν K'' (p >>= k) (q.bind q') := (h.bind h' d).mono (Set.union_subset i i')
theorem each_bind_each {n : ℕ} (P : Fin n → PMF α) (k : Fin n → α → PMF β) :
    ((each n P).bind fun y => each n fun i => k i (y i)) = each n fun i => (P i).bind (k i) := by
  simp only [← Subgaussian.pi_eq_each]; exact (Subgaussian.pi_bind P k).symm

/-! ## Three parts with a given sum -/
section Parts
variable {B : Type} [AddCommGroup B] (two : ∀ b : B, b + b = 0) (S : α → B)
/-- The part l completes the sum S. -/
def completed (l : Fin 3) (w : α × (Fin 3 → B)) : α × (Fin 3 → B) := (w.1, update w.2 l (S w.1 + w.2 (l + 1) + w.2 (l + 2)))
include two
theorem completed_eq (l : Fin 3) (w : α × (Fin 3 → B)) : completed S l w = (w.1, w.2 + Pi.single l (S w.1 + ∑ c, w.2 c)) := by
  have sum : ∑ c, w.2 c = w.2 l + w.2 (l + 1) + w.2 (l + 2) := by
    rw [Fin.sum_univ_three]
    fin_cases l
    · rfl
    · show _ = w.2 1 + w.2 2 + w.2 0; abel
    · show _ = w.2 2 + w.2 0 + w.2 1; abel
  refine Prod.ext rfl (funext fun c => ?_)
  by_cases e : c = l
  · subst e
    simp only [completed, update_self, Pi.add_apply, Pi.single_eq_same, sum]
    rw [← add_zero (S w.1 + _ + _), ← two (w.2 c)]; abel
  · simp only [completed, update_of_ne e, Pi.add_apply, Pi.single_eq_of_ne e, add_zero]
theorem law_completed [Fintype α] [Nonempty α] [Fintype B] (l : Fin 3) :
    (unif (α × (Fin 3 → B))).map (completed S l) = (unif (α × (Fin 3 → B))).map (completed S 0) := by
  have two' (b : Fin 3 → B) : b + b = 0 := funext fun c => two (b c)
  let e (w : α × (Fin 3 → B)) : α × (Fin 3 → B) := (w.1, w.2 + Pi.single 0 (S w.1 + ∑ c, w.2 c) + Pi.single l (S w.1 + ∑ c, w.2 c))
  have s (w) : S (e w).1 + ∑ c, (e w).2 c = S w.1 + ∑ c, w.2 c := by
    simp only [e, Pi.add_apply, sum_add_distrib, Finset.sum_pi_single', mem_univ, if_true]
    rw [add_assoc (∑ c, w.2 c), two, add_zero]
  have inv : Involutive e := fun w => by
    refine Prod.ext rfl ?_
    show (e w).2 + Pi.single 0 (S (e w).1 + ∑ c, (e w).2 c) + Pi.single l (S (e w).1 + ∑ c, (e w).2 c) = w.2
    rw [s]
    simp only [e]
    generalize S w.1 + ∑ c, w.2 c = t
    calc _ = w.2 + (Pi.single 0 t + Pi.single 0 t) + (Pi.single l t + Pi.single l t) := by abel
      _ = w.2 := by rw [two', two', add_zero, add_zero]
  rw [← unif_map_equiv inv.toPerm, PMF.map_comp, unif_map_equiv]
  congr 1; funext w
  show completed S l (e w) = _
  rw [completed_eq two, completed_eq two, s]
  refine Prod.ext rfl ?_
  show w.2 + Pi.single 0 _ + Pi.single l _ + Pi.single l _ = _
  rw [add_assoc, two', add_zero]
end Parts
/-- Values from the second at marked places, and from the first elsewhere. -/
def mix {ι A B : Type} (hid : ι → Prop) (x y : (ι → A) × (ι → B)) : (ι → A) × (ι → B) :=
  (fun g => if hid g then y.1 g else x.1 g, fun g => if hid g then y.2 g else x.2 g)
theorem law_mix {ι A B : Type} [Fintype ((ι → A) × (ι → B))] [Nonempty ((ι → A) × (ι → B))] (hid : ι → Prop) (k : (ι → A) × (ι → B) → PMF β) :
    ((unif _).bind fun x => (unif _).bind fun y => k (mix hid x y)) = (unif _).bind k := by
  let e (w : ((ι → A) × (ι → B)) × (ι → A) × (ι → B)) := (mix hid w.1 w.2, mix hid w.2 w.1)
  have inv : Involutive e := fun w => by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext g <;> simp only [e, mix] <;> split_ifs <;> rfl
  refine ext_mean fun φ => ?_
  simp only [mean_bind]
  rw [← mean_unif_prod (fun w => mean (k (mix hid w.1 w.2)) φ)]
  refine (mean_unif_equiv inv.toPerm fun w => mean (k w.1) φ).trans ?_
  rw [mean_unif_prod]; simp only [mean_const]
end Ogive.Adaptive
