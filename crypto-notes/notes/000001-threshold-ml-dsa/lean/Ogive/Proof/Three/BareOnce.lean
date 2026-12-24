import Ogive.Proof.Plan.ThreeTidy
import Common.Tools.Prog
/-! # Cells that a step reads once are new draws -/
noncomputable section
namespace Ogive.Three.Proof.BareStep
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (sp : Z → Prop) (g : (z : Z) → V z)

/-- The law of a program whose special cells are new draws, on the table g for the other cells. -/
def anew : Prog Z V α → PMF α
  | .ret a => .pure a
  | .draw p k => p.bind fun b => anew (k b)
  | .ask z k => if sp z then (ν z).bind fun v => anew (k v) else anew (k (g z))
/-- The program reads special cells of S alone, each at most once, and its result meets P. -/
def Once : Prog Z V α → Set Z → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw _ k, S, P => ∀ b, Once (k b) S P
  | .ask z k, S, P => if sp z then z ∈ S ∧ ∀ v, Once (k v) (S \ {z}) P else Once (k (g z)) S P
variable {ν sp g}
@[simp] theorem anew_pure (a : α) : anew ν sp g (pure a : Prog Z V α) = .pure a := rfl
@[simp] theorem anew_bind (p : Prog Z V α) (f : α → Prog Z V β) : anew ν sp g (p >>= f) = (anew ν sp g p).bind fun a => anew ν sp g (f a) := by
  show anew ν sp g (p.bind f) = _
  induction p with
  | ret a => simp only [Prog.bind, anew, PMF.pure_bind]
  | draw q k ih => simp only [Prog.bind, anew, ih, PMF.bind_bind]
  | ask z k ih => simp only [Prog.bind, anew, ih]; split_ifs <;> simp only [PMF.bind_bind]
@[simp] theorem anew_map (f : α → β) (p : Prog Z V α) : anew ν sp g (f <$> p) = (anew ν sp g p).map f := anew_bind p _
@[simp] theorem anew_sample (p : PMF α) : anew ν sp g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem anew_call (z : Z) : anew ν sp g (call z : Prog Z V (V z)) = if sp z then ν z else .pure (g z) := by
  simp only [call, anew]; split_ifs; exacts [PMF.bind_pure _, rfl]
theorem anew_each {n : ℕ} (f : Fin n → Prog Z V α) : anew ν sp g (each n f) = each n fun i => anew ν sp g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, anew_bind, ih, anew_pure]; rfl
namespace Once
variable {p : Prog Z V α} {S S' : Set Z} {P P' : α → Prop} {Q : β → Prop}
theorem mono (h : Once sp g p S P) (s : S ⊆ S') (i : ∀ a, P a → P' a) : Once sp g p S' P' := by
  induction p generalizing S S' with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b) s
  | ask z k ih =>
    simp only [Once] at h ⊢; split_ifs at h ⊢
    · exact ⟨s h.1, fun v => ih v (h.2 v) (Set.sdiff_subset_sdiff_left s)⟩
    · exact ih _ h s
theorem bind {f : α → Prog Z V β} (h : Once sp g p S P) (k : ∀ a, P a → Once sp g (f a) S' Q) (d : Disjoint S S') : Once sp g (p >>= f) (S ∪ S') Q := by
  show Once sp g (p.bind f) _ _
  induction p generalizing S with
  | ret a => exact (k a h).mono Set.subset_union_right fun _ => id
  | draw q c ih => exact fun b => ih b (h b) d
  | ask z c ih =>
    simp only [Once, Prog.bind] at h ⊢; split_ifs at h ⊢
    · refine ⟨.inl h.1, fun v => (ih v (h.2 v) (d.mono_left Set.sdiff_subset)).mono ?_ fun _ => id⟩
      rintro y (hy | hy)
      · exact ⟨.inl hy.1, hy.2⟩
      · exact ⟨.inr hy, fun e => Set.disjoint_left.1 d h.1 (by rw [← Set.mem_singleton_iff.1 e]; exact hy)⟩
    · exact ih _ h d
/-- A first part that reads no special cell, and a last one. -/
theorem after {f : α → Prog Z V β} (h : Once sp g p ∅ P) (k : ∀ a, P a → Once sp g (f a) S Q) : Once sp g (p >>= f) S Q :=
  (h.bind k (by simp)).mono (by simp) fun _ => id
theorem before {f : α → Prog Z V β} (h : Once sp g p S P) (k : ∀ a, P a → Once sp g (f a) ∅ Q) : Once sp g (p >>= f) S Q :=
  (h.bind k (by simp)).mono (by simp) fun _ => id
theorem pure' {a : α} (h : P a) : Once sp g (pure a : Prog Z V α) S P := h
theorem map {f : α → β} (h : Once sp g p S fun a => Q (f a)) : Once sp g (f <$> p) S Q := h.before fun _ => id
theorem sample' (q : PMF α) : Once sp g (sample q : Prog Z V α) S fun _ => True := fun _ => trivial
theorem special {z : Z} (h : sp z) : Once sp g (call z : Prog Z V (V z)) {z} fun _ => True := by simp [call, Once, h]
theorem each' {n : ℕ} {f : Fin n → Prog Z V α} {U : Fin n → Set Z} (h : ∀ i, Once sp g (f i) (U i) fun _ => True) (d : Pairwise (Disjoint on U)) :
    Once sp g (each n f) (⋃ i, U i) fun _ => True := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ((h 0).bind (fun _ _ => (ih (fun i => h i.succ) fun i j e => d (Fin.succ_injective _ |>.ne e)).before fun _ _ => pure' trivial) ?_).mono ?_ fun _ => id
    · exact Set.disjoint_iUnion_right.2 fun i => d (Fin.succ_ne_zero i).symm
    · exact Set.union_subset (Set.subset_iUnion U 0) (Set.iUnion_subset fun i => Set.subset_iUnion U i.succ)
theorem both (h : Once sp g p S P) (l : Leaves P' p) : Once sp g p S fun a => P a ∧ P' a := by
  induction p generalizing S with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b => ih b (h b) (l b)
  | ask z k ih =>
    simp only [Once] at h ⊢; split_ifs at h ⊢
    · exact ⟨h.1, fun v => ih v (h.2 v) (l v)⟩
    · exact ih _ h (l _)
theorem support (h : Once sp g p S P) : ∀ a ∈ (anew ν sp g p).support, P a := by
  induction p generalizing S with
  | ret a => intro b hb; rw [anew, PMF.mem_support_pure_iff] at hb; exact hb ▸ h
  | draw q k ih => intro b hb; rw [anew, PMF.mem_support_bind_iff] at hb; obtain ⟨c, -, hc⟩ := hb; exact ih c (h c) b hc
  | ask z k ih =>
    intro b hb; simp only [Once, anew] at h hb; split_ifs at h hb
    · rw [PMF.mem_support_bind_iff] at hb; obtain ⟨c, -, hc⟩ := hb; exact ih c (h.2 c) b hc
    · exact ih _ h b hb
end Once
/-- Code that reads no special cell has the law on the table. -/
theorem anew_none {p : Prog Z V α} {P : α → Prop} (h : Once sp g p ∅ P) : anew ν sp g p = fixed g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih =>
    simp only [Once, anew] at h ⊢; split_ifs at h ⊢
    · exact h.1.elim
    · exact ih _ h
/-- The table T leaves the cells of S unread among those that sp' marks, and else gives the values g'. -/
def Fits (sp : Z → Prop) (g : (z : Z) → V z) (sp' : Z → Prop) (g' : (z : Z) → V z) (S : Set Z) (T : Tab V) : Prop :=
  ∀ z, (sp' z → sp z ∧ (z ∈ S → T z = none)) ∧ (¬ sp' z → if sp z then T z = some (g' z) else g z = g' z)
/-- **Read once.** On a lazy table, the result has the law with new draws, and the table grows on S alone. -/
theorem lazy_once {sp' : Z → Prop} {g' : (z : Z) → V z} {p : Prog Z V α} {S : Set Z} {P : α → Prop} (h : Once sp' g' p S P) {T : Tab V} (f : Fits sp g sp' g' S T)
    (F : α × Tab V → ℝ≥0∞) (G : α → ℝ≥0∞) :
    ((∀ a T', P a → (∀ z ∉ S, T' z = T z) → F (a, T') ≤ G a) → avg (lazyT ν (p.via (fixOff sp g)) T) F ≤ avg (anew ν sp' g' p) G) ∧
    ((∀ a T', P a → (∀ z ∉ S, T' z = T z) → G a ≤ F (a, T')) → avg (anew ν sp' g' p) G ≤ avg (lazyT ν (p.via (fixOff sp g)) T) F) := by
  induction p generalizing S T with
  | ret a => exact ⟨fun k => by simpa [Prog.via, lazyT_ret, anew, avg_pure] using k a T h fun _ _ => rfl,
      fun k => by simpa [Prog.via, lazyT_ret, anew, avg_pure] using k a T h fun _ _ => rfl⟩
  | draw q c ih =>
    simp only [Prog.via, lazyT_draw, anew, avg_bind]
    exact ⟨fun k => avg_le_avg fun b _ => (ih b (h b) f).1 k, fun k => avg_le_avg fun b _ => (ih b (h b) f).2 k⟩
  | ask z c ih =>
    simp only [Once, anew] at h ⊢
    by_cases s : sp' z
    · rw [if_pos s] at h ⊢
      obtain ⟨s₁, s₂⟩ := (f z).1 s
      have e : (Prog.ask z c).via (fixOff sp g) = .ask z fun v => (c v).via (fixOff sp g) := by simp only [Prog.via, fixOff, if_pos s₁]; rfl
      have f' (v) : Fits sp g sp' g' (S \ {z}) (update T z (some v)) := fun y => ⟨fun hy => ⟨((f y).1 hy).1, fun m => by
        rw [update_of_ne m.2]; exact ((f y).1 hy).2 m.1⟩, fun hy => by rw [update_of_ne fun e : y = z => hy (e ▸ s)]; exact (f y).2 hy⟩
      have w (v) (T' : Tab V) (k : ∀ y ∉ S \ {z}, T' y = update T z (some v) y) : ∀ y ∉ S, T' y = T y := fun y hy =>
        (k y fun m => hy m.1).trans (update_of_ne (fun e : y = z => hy (e ▸ h.1)) ..)
      rw [e, lazyT_ask_none _ (s₂ h.1), avg_bind, avg_bind]
      exact ⟨fun k => avg_le_avg fun v _ => (ih v (h.2 v) (f' v)).1 fun a T' pa t => k a T' pa (w v T' t),
        fun k => avg_le_avg fun v _ => (ih v (h.2 v) (f' v)).2 fun a T' pa t => k a T' pa (w v T' t)⟩
    · rw [if_neg s] at h ⊢
      have e : lazyT ν ((Prog.ask z c).via (fixOff sp g)) T = lazyT ν ((c (g' z)).via (fixOff sp g)) T := by
        have := (f z).2 s
        by_cases s₁ : sp z
        · rw [if_pos s₁] at this
          rw [show (Prog.ask z c).via (fixOff sp g) = .ask z fun v => (c v).via (fixOff sp g) by simp only [Prog.via, fixOff, if_pos s₁]; rfl,
            lazyT_ask_some _ this]
        · rw [if_neg s₁] at this; simp only [Prog.via, fixOff, if_neg s₁, this]; rfl
      rw [e]; exact ih _ h f
end Ogive.Three.Proof.BareStep
