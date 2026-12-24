import MoulinCores.Proof.Engine.Keyed.Tools

/-! # Cells that are read ahead or ignored, tables under other names, and two tables that are joined cell by cell -/
noncomputable section
namespace MoulinCores.Tabled
open Common Common.Prog Classical Function
open scoped ENNReal
variable {Q Z α β σ : Type} {A : Q → Type} {V : Z → Type}

/-! ## Reads at states that hold some answers -/
section On
variable (H : (c : Q) → σ → PMF (A c × σ))
/-- The call has a fixed answer at this state. -/
def Has (s : σ) (c : Q) (a : A c) : Prop := H c s = .pure (a, s)
/-- The calls in `K` are idle, fix their answers and keep those of each other. -/
structure Cells (K : Q → Prop) : Prop where
  idle : ∀ c, K c → Idle H c
  sets : ∀ c s r, K c → r ∈ (H c s).support → Has H r.2 c r.1 ∧ ∀ c' a, K c' → Has H s c' a → Has H r.2 c' a
/-- From states that meet `P`, no code that follows tells the two programs apart. -/
def BlursOn (P : σ → Prop) (x x' : Prog Q A α) : Prop := ∀ (β : Type) (k : α → Prog Q A β) (s : σ), P s →
  (lawWith H (x >>= k) s).map Prod.fst = (lawWith H (x' >>= k) s).map Prod.fst
/-- The calls in `K` keep `P`. -/
def Lasts (K : Q → Prop) (P : σ → Prop) : Prop := ∀ c s r, K c → r ∈ (H c s).support → P s → P r.2
variable {H} {K : Q → Prop} {P : σ → Prop}
theorem cells_none : Cells H fun _ => False := ⟨nofun, nofun⟩
theorem Cells.below (h : Cells H K) (ν : (z : Z) → PMF (V z)) : Cells (under H (keeps ν)) (Sum.elim K fun _ => True) where
  idle := by rintro (c | z) k; exacts [(h.idle c k).below ν, idle_cell ν H z]
  sets := by
    have left {c : Q} {a T s} : Has (under H (keeps ν)) (T, s) (.inl c) a ↔ Has H s c a := by
      simp only [Has, under_inl]
      refine ⟨fun e => ?_, fun e => by rw [e, PMF.pure_map]⟩
      have := congrArg (PMF.map fun r => (r.1, r.2.2)) e
      rwa [PMF.map_comp, PMF.pure_map, show (_ ∘ _) = id from rfl, PMF.map_id] at this
    have right {z : Z} {a T s} : Has (under H (keeps ν)) (T, s) (.inr z) a ↔ T z = some a := by
      simp only [Has, under_inr]
      refine ⟨fun e => ?_, fun e => by rw [ro_some _ e, PMF.pure_map]⟩
      obtain ⟨r, hr⟩ := (ro ν z T).support_nonempty
      have m : (r.1, r.2, s) ∈ ((ro ν z T).map fun r => (r.1, r.2, s)).support := (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
      rw [e, PMF.mem_support_pure_iff] at m
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj m
      rw [← (Prod.mk.inj e₂).1, (mem_ro _ hr).1, update_self, e₁]
    rintro (c | z) ⟨T, s⟩ r k hr
    · rw [under_inl] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨left.2 (h.sets c s y k hy).1, ?_⟩
      rintro (c' | z') a k' e
      exacts [left.2 ((h.sets c s y k hy).2 c' a k' (left.1 e)), right.2 (right.1 e)]
    · rw [under_inr] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨right.2 (by rw [(mem_ro _ hy).1, update_self]), ?_⟩
      rintro (c' | z') a k' e
      · exact left.2 (left.1 e)
      · refine right.2 ?_
        rw [(mem_ro _ hy).1]
        by_cases w : z' = z
        · subst w; rw [update_self, (mem_ro _ hy).2 a (right.1 e)]
        · rw [update_of_ne w, right.1 e]
theorem lasts_true : Lasts H K fun _ => True := fun _ _ _ _ _ _ => trivial
theorem Lasts.has (h : Cells H K) (l : Lasts H K P) {c : Q} (k : K c) (a : A c) : Lasts H K fun s => P s ∧ Has H s c a :=
  fun c' s r k' hr e => ⟨l c' s r k' hr e.1, (h.sets c' s r k' hr).2 c a k e.2⟩
namespace BlursOn
theorem of_eq {x x' : Prog Q A α} (e : x = x') : BlursOn H P x x' := fun _ _ _ _ => by rw [e]
theorem all {x x' : Prog Q A α} (e : BlursOn H (fun _ => True) x x') : Blurs H x x' := fun β k s => e β k s trivial
/-- A cell is read ahead. -/
theorem pre (h : Cells H K) {c : Q} (k : K c) (l : Lasts H K P) {x : Prog Q A α} {f : A c → Prog Q A α}
    (e : ∀ a, Lasts H K (fun s => P s ∧ Has H s c a) → BlursOn H (fun s => P s ∧ Has H s c a) x (f a)) : BlursOn H P x (call c >>= f) := fun β g s hs => by
  rw [← h.idle c k β (x >>= g) s, LawfulMonad.bind_assoc, lawWith_call_seq, lawWith_call_seq, PMF.map_bind, PMF.map_bind]
  exact bind_congr_support _ fun r hr => e r.1 (l.has h k _) β g r.2 ⟨l c s r k hr hs, (h.sets c s r k hr).1⟩
/-- A cell is read and ignored. -/
theorem skip (h : Cells H K) {c : Q} (k : K c) (l : Lasts H K P) {y : Prog Q A α} {f : A c → Prog Q A α}
    (e : ∀ a, BlursOn H P (f a) y) : BlursOn H P (call c >>= f) y := fun β g s hs => by
  rw [← h.idle c k β (y >>= g) s, LawfulMonad.bind_assoc, lawWith_call_seq, lawWith_call_seq, PMF.map_bind, PMF.map_bind]
  exact bind_congr_support _ fun r hr => e r.1 β g r.2 (l c s r k hr hs)
/-- Code whose result is fixed. -/
theorem fixed {x : Prog Q A β} {f : β → Prog Q A α} {y : Prog Q A α} (a : β) (hx : ∀ s, P s → lawWith H x s = .pure (a, s)) (e : BlursOn H P (f a) y) :
    BlursOn H P (x >>= f) y := fun γ g s hs => by
  rw [LawfulMonad.bind_assoc, lawWith_seq, hx s hs, PMF.pure_bind]; exact e γ g s hs
end BlursOn
theorem Has.map {s : σ} {c : Q} {a : A c} (h : Has H s c a) (f : A c → α) : lawWith H (f <$> call c) s = .pure (f a, s) := by
  rw [lawWith_map, lawWith_call, h, PMF.pure_map]
theorem Has.call {s : σ} {c : Q} {a : A c} (h : Has H s c a) : lawWith H (call c) s = .pure (a, s) := (lawWith_call ..).trans h
end On

/-! ## A table under other names -/
section Names
variable {Z' : Type} {V' : Z' → Type} [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] [∀ z, Fintype (V' z)] [∀ z, Nonempty (V' z)]
/-- A cell is read under its new name. -/
def renamed (lab : Z → Z') (rd : ∀ z, V' (lab z) ≃ V z) : (c : Q ⊕ Z) → Prog (Q ⊕ Z') (Two A V') (Two A V c)
  | .inl c => call (R := Two A V') (.inl c)
  | .inr z => rd z <$> call (R := Two A V') (.inr (lab z))
theorem aside_renamed {lab : Z → Z'} (inj : Injective lab) (rd : ∀ z, V' (lab z) ≃ V z) (x : Prog (Q ⊕ Z) (Two A V) α) :
    (aside (fun z => unif (V z)) x).Same (aside (fun z => unif (V' z)) (x.via (renamed lab rd))) := by
  have main (T : Tab V) (T' : Tab V') (h : ∀ z, T z = (T' (lab z)).map (rd z)) :
      (from' (fun z => unif (V z)) x T).Same (from' (fun z => unif (V' z)) (x.via (renamed lab rd)) T') := by
    induction x generalizing T T' with
    | ret a => exact .refl _
    | draw l k ih => exact Same.right (sample l) fun b => ih b T T' h
    | ask c k ih =>
      rcases c with c | z
      · exact Same.right (call c) fun b => ih b T T' h
      have e : (Prog.ask (.inr z) k).via (renamed lab rd) = .ask (.inr (lab z)) fun v : V' (lab z) => (k (rd z v)).via (renamed lab rd) := rfl
      rw [e]
      rcases g : T' (lab z) with _ | v
      · rw [from_none _ g, from_none _ (by rw [h, g]; rfl)]
        refine (Same.sample_unif_equiv (rd z) _).symm.trans (Same.right _ fun v => ih _ _ _ fun y => ?_)
        by_cases w : y = z
        · subst w; simp
        · rw [update_of_ne w, update_of_ne (inj.ne w), h]
      · rw [from_some _ g, from_some _ (v := rd z v) (by rw [h, g]; rfl)]
        exact ih _ T T' h
  exact main _ _ fun _ => rfl
end Names
/-- Entries at distinct places of a uniform table are uniform. -/
theorem unif_comp {I J W : Type} [Fintype I] [Fintype J] [Fintype W] [Nonempty W] {f : J → I} (inj : Injective f) :
    (unif (I → W)).map (· ∘ f) = unif (J → W) := by
  let e : I ≃ J ⊕ {i // i ∉ Set.range f} := (Equiv.Set.sumCompl (Set.range f)).symm.trans ((Equiv.ofInjective f inj).symm.sumCongr (.refl _))
  have : (fun ρ : I → W => ρ ∘ f) = Prod.fst ∘ ((e.arrowCongr (.refl W)).trans (Equiv.sumArrowEquivProdArrow _ _ _)) := by
    funext ρ j; simp [e, Equiv.sumArrowEquivProdArrow]
  rw [this, ← PMF.map_comp, unif_map_equiv]
  exact ext_mean fun φ => by rw [mean_map, mean_unif_prod]; simp only [mean_const]

/-! ## Two tables, joined cell by cell -/
section Joined
variable {Z' : Type} {V' : Z' → Type} (dom : Z' → Prop) (Link : Z → Z' → Prop) (conv : (z : Z) → V z → (z' : Z') → Option (V' z'))
/-- Each cell that is set on one side is linked to a cell that is set on the other, within the part `dom` of the right table. -/
structure Joint (T : Tab V) (T' : Tab V') : Prop where
  left : ∀ z v, T z = some v → ∃ z', Link z z' ∧ T' z' = conv z v z'
  right : ∀ z', dom z' → T' z' ≠ none → ∃ z, Link z z' ∧ T z ≠ none
variable {dom Link conv} {T : Tab V} {T' T'' : Tab V'}
theorem Joint.mono (h : Joint dom Link conv T T') {Link' conv'} (m : ∀ z z', Link z z' → Link' z z' ∧ ∀ v, conv' z v z' = conv z v z') :
    Joint dom Link' conv' T T' :=
  ⟨fun z v e => let ⟨z', a, b⟩ := h.left z v e; ⟨z', (m _ _ a).1, b.trans ((m _ _ a).2 v).symm⟩,
    fun z' d e => let ⟨z, a, b⟩ := h.right z' d e; ⟨z, (m _ _ a).1, b⟩⟩
theorem Joint.other (h : Joint dom Link conv T T') (inside : ∀ z z', Link z z' → dom z') (e : ∀ y, dom y → T'' y = T' y) : Joint dom Link conv T T'' :=
  ⟨fun z v g => let ⟨z', a, b⟩ := h.left z v g; ⟨z', a, (e _ (inside _ _ a)).trans b⟩, fun z' d g => h.right z' d (e _ d ▸ g)⟩
/-- **Linked cells are read together.** -/
theorem Joint.read (h : Joint dom Link conv T T') (inside : ∀ z z', Link z z' → dom z') (one : ∀ z a b, Link z a → Link z b → a = b)
    (one' : ∀ a b z', Link a z' → Link b z' → a = b) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {z z'} (l : Link z z') (φ : V z → V' z')
    (hφ : ∀ v, conv z v z' = some (φ v)) (law : (ν z).map φ = ν' z') :
    Coupled (fun a b => b.1 = φ a.1 ∧ Joint dom Link conv a.2 b.2 ∧ ∀ y, y ≠ z' → b.2 y = T' y) 1 0 (ro ν z T) (ro ν' z' T') := by
  rcases e : T z with _ | v
  · have e' : T' z' = none := by
      by_contra g
      obtain ⟨y, a, b⟩ := h.right z' (inside _ _ l) g
      exact b (one' _ _ _ a l ▸ e)
    rw [ro_none _ e, ro_none _ e', ← law, PMF.map_comp]
    refine coupled_maps _ fun v _ => ⟨rfl, ⟨fun y u g => ?_, fun y d g => ?_⟩, fun y w => update_of_ne w ..⟩
    · by_cases w : y = z
      · subst w
        obtain rfl : v = u := by simpa using g
        exact ⟨z', l, by rw [hφ]; simp⟩
      · obtain ⟨y', a, b⟩ := h.left y u ((update_of_ne w ..).symm.trans g)
        exact ⟨y', a, (update_of_ne (by rintro rfl; exact w (one' _ _ _ a l)) ..).trans b⟩
    · by_cases w : y = z'
      · subst w; exact ⟨z, l, by simp⟩
      · obtain ⟨x, a, b⟩ := h.right y d (by simpa only [Function.comp, update_of_ne w] using g)
        refine ⟨x, a, ?_⟩
        by_cases w' : x = z
        · subst w'; simp
        · simpa only [update_of_ne w'] using b
  · obtain ⟨y, a, b⟩ := h.left z v e
    cases one _ _ _ a l
    rw [ro_some _ e, ro_some _ (b.trans (hφ v))]
    exact Coupled.pure ⟨rfl, h, fun _ _ => rfl⟩
end Joined

end MoulinCores.Tabled
