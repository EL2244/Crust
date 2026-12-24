import Common.Tools.Coupled
/-! # Couplings of uniform strings with uniform values

A value is read off a uniform string by a relation that looks at a set of places alone. Values read at disjoint sets of places
are independent, so their couplings join into one for the tuple of the values, and the errors add. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common
open scoped ENNReal

/-- The uniform distribution on a finite type, with no choice of an enumeration. -/
def U (α : Type) [Finite α] [Nonempty α] : PMF α := @unif α (Fintype.ofFinite α) _
theorem unif_eq_U (α : Type) [i : Fintype α] [Nonempty α] : unif α = U α := by
  unfold U; rw [Subsingleton.elim i (Fintype.ofFinite α)]
section Push
variable {α β γ : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] [Finite γ] [Nonempty γ]
theorem mean_U_congr (e : α ≃ β) (g : β → ℝ≥0∞) : mean (U α) (fun a => g (e a)) = mean (U β) g :=
  @mean_unif_congr α β (Fintype.ofFinite α) _ (Fintype.ofFinite β) _ e g
theorem mean_U_prod (g : α × β → ℝ≥0∞) : mean (U (α × β)) g = mean (U α) fun a => mean (U β) fun b => g (a, b) := by
  letI := Fintype.ofFinite α; letI := Fintype.ofFinite β
  rw [← unif_eq_U]; exact mean_unif_prod g
theorem U_prod : U (α × β) = (U α).bind fun a => (U β).map (a, ·) :=
  ext_mean fun g => by simp only [mean_U_prod, mean_bind, mean_map]
/-- A coupling of two uniform values. -/
abbrev Near (R : α → β → Prop) (δ : ℝ≥0∞) : Prop := Coupled R 1 δ (U α) (U β)
/-- The map takes a uniform value to a uniform value. -/
def Push (g : α → β) : Prop := (U α).map g = U β
theorem Push.near {g : α → β} (h : Push g) : Near (fun a b => b = g a) 0 := fun F F' _ hF => by
  rw [← h, mean_map, one_mul, add_zero]
  exact mean_mono _ fun a _ => hF a _ rfl
theorem push_equiv (e : α ≃ β) : Push e := ext_mean fun g => by rw [mean_map, mean_U_congr]
theorem push_bij {g : α → β} (hg : Bijective g) : Push g := push_equiv (Equiv.ofBijective g hg)
theorem push_fst : Push (Prod.fst : α × β → α) := ext_mean fun g => by rw [mean_map, mean_U_prod]; simp only [mean_const]
theorem Push.comp {g : α → β} {g' : β → γ} (h : Push g) (h' : Push g') : Push (g' ∘ g) := by
  unfold Push at *; rw [← PMF.map_comp, h, h']
/-- A map that a second map completes to a bijection. -/
theorem push_of_pair (t : α → β) (s : α → γ) (inj : ∀ a a', t a = t a' → s a = s a' → a = a')
    (card : Nat.card α = Nat.card β * Nat.card γ) : Push t := by
  have b : Bijective fun a => (t a, s a) := (Nat.bijective_iff_injective_and_card _).2
    ⟨fun a a' e => inj a a' (congrArg Prod.fst e) (congrArg Prod.snd e), by rw [card, Nat.card_prod]⟩
  exact (push_bij b).comp push_fst
theorem near_trans {R : α → β → Prop} {R' : β → γ → Prop} {δ δ' : ℝ≥0∞} (h : Near R δ) (h' : Near R' δ') :
    Near (fun a c => ∃ b, R a b ∧ R' b c) (δ + δ') := by simpa using Coupled.trans h h'
theorem near_free : Near (fun (_ : α) (_ : β) => True) 0 := Coupled.of_forall _ fun _ _ _ => trivial
theorem near_prod {α' β' : Type} [Finite α'] [Nonempty α'] [Finite β'] [Nonempty β'] {R : α → β → Prop} {R' : α' → β' → Prop}
    {δ δ' : ℝ≥0∞} (h : Near R δ) (h' : Near R' δ') :
    Near (fun (a : α × α') (b : β × β') => R a.1 b.1 ∧ R' a.2 b.2) (δ + δ') := by
  unfold Near
  rw [U_prod, U_prod]
  simpa using Coupled.bind h (Rel₂ := fun (a : α × α') (b : β × β') => R a.1 b.1 ∧ R' a.2 b.2) fun a b r =>
    Coupled.map (h'.mono (fun _ _ r' => ⟨r, r'⟩) le_rfl le_rfl)
end Push

section Pi
variable {ι : Type} [Fintype ι] {A B : ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] [∀ i, Finite (B i)]
  [∀ i, Nonempty (B i)]
/-- One entry of a uniform tuple may be drawn again. -/
theorem unif_again (i : ι) : U ((j : ι) → A j) = (U ((j : ι) → A j)).bind fun a => (U (A i)).map (update a i) := by
  refine ext_mean fun g => ?_
  let e : ((j : ι) → A j) × A i ≃ ((j : ι) → A j) × A i :=
    ⟨fun u => (update u.1 i u.2, u.1 i), fun u => (update u.1 i u.2, u.1 i), fun u => by simp, fun u => by simp⟩
  have h := mean_U_congr e fun u => g u.1
  simp only [mean_U_prod, mean_const] at h
  simp only [mean_bind, mean_map]
  exact h.symm
theorem near_pi {R : ∀ i, A i → B i → Prop} {δ : ι → ℝ≥0∞} (h : ∀ i, Near (R i) (δ i)) :
    Near (fun (a : (i : ι) → A i) (b : (i : ι) → B i) => ∀ i, R i (a i) (b i)) (∑ i, δ i) := by
  have key : ∀ s : Finset ι, Near (fun (a : (i : ι) → A i) (b : (i : ι) → B i) => ∀ i ∈ s, R i (a i) (b i)) (∑ i ∈ s, δ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact near_free.mono (fun _ _ _ i hi => absurd hi (by simp)) le_rfl (by simp)
    | insert i s hi ih =>
      unfold Near
      rw [unif_again (A := A) i, unif_again (A := B) i, sum_insert hi, add_comm]
      simpa using Coupled.bind ih (Rel₂ := fun (a : (i : ι) → A i) (b : (i : ι) → B i) => ∀ j ∈ insert i s, R j (a j) (b j))
        fun a b r => Coupled.map ((h i).mono (fun x y r' j hj => by
          by_cases e : j = i
          · subst e; simpa using r'
          · rw [update_of_ne e, update_of_ne e]; exact r j ((mem_insert.1 hj).resolve_left e)) le_rfl le_rfl)
  exact (key univ).mono (fun _ _ r i => r i (mem_univ i)) le_rfl le_rfl
end Pi

/-! ## Values read at sets of places -/
section Gets
variable {P V β β' : Type} [Finite P] [Finite V] [Nonempty V] [Finite β] [Nonempty β] [Finite β'] [Nonempty β']
/-- The relation reads the string at the places `S` alone, and couples a uniform string with a uniform value. -/
structure Gets (S : Set P) (R : (P → V) → β → Prop) (δ : ℝ≥0∞) : Prop where
  loc : ∀ x x' b, (∀ p ∈ S, x p = x' p) → R x b → R x' b
  near : Near R δ
/-- A uniform string may take its entries at a set of places from a second uniform string. -/
theorem unif_mix (S : Set P) : U (P → V) = (U (P → V)).bind fun x => (U (P → V)).map fun y => S.piecewise y x := by
  refine ext_mean fun g => ?_
  have inv : ∀ u : (P → V) × (P → V), (S.piecewise (S.piecewise u.1 u.2) (S.piecewise u.2 u.1),
      S.piecewise (S.piecewise u.2 u.1) (S.piecewise u.1 u.2)) = u := fun u => by
    ext p <;> by_cases hp : p ∈ S <;> simp [hp]
  let e : (P → V) × (P → V) ≃ (P → V) × (P → V) :=
    ⟨fun u => (S.piecewise u.2 u.1, S.piecewise u.1 u.2), fun u => (S.piecewise u.2 u.1, S.piecewise u.1 u.2), inv, inv⟩
  have h := mean_U_congr e fun u => g u.1
  simp only [mean_U_prod, mean_const] at h
  simp only [mean_bind, mean_map]
  exact h.symm
theorem near_join {S S' : Set P} {R : (P → V) → β → Prop} {R' : (P → V) → β' → Prop} {δ δ' : ℝ≥0∞} {γ : Type}
    {p : PMF γ} {T : (P → V) → γ → Prop} (hT : ∀ x x' c, (∀ q ∈ S', x q = x' q) → T x c → T x' c)
    (c : Coupled T 1 δ' (U (P → V)) p) (h : Gets S R δ) (d : Disjoint S S') :
    Coupled (fun x (u : γ × β) => T x u.1 ∧ R x u.2) 1 (δ' + δ) (U (P → V)) (p.bind fun a => (U β).map (a, ·)) := by
  rw [unif_mix S]
  simpa using Coupled.bind c (Rel₂ := fun x (u : γ × β) => T x u.1 ∧ R x u.2) fun x a r =>
    Coupled.map (h.near.mono (fun y b r' => ⟨hT x _ a (fun q hq => by
      rw [Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_right.1 d hq)]) r,
      h.loc y _ b (fun q hq => by rw [Set.piecewise_eq_of_mem _ _ _ hq]) r'⟩) le_rfl le_rfl)
theorem Gets.prod {S S' : Set P} {R : (P → V) → β → Prop} {R' : (P → V) → β' → Prop} {δ δ' : ℝ≥0∞} (h : Gets S R δ)
    (h' : Gets S' R' δ') (d : Disjoint S S') : Gets (S ∪ S') (fun x (u : β × β') => R x u.1 ∧ R' x u.2) (δ + δ') where
  loc x x' u e r := ⟨h.loc x x' _ (fun p hp => e p (.inl hp)) r.1, h'.loc x x' _ (fun p hp => e p (.inr hp)) r.2⟩
  near := by unfold Near; rw [U_prod (α := β)]; exact near_join (R' := R') h.loc h.near h' d.symm
theorem Gets.pi {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, Finite (B i)] [∀ i, Nonempty (B i)] {S : ι → Set P}
    {R : ∀ i, (P → V) → B i → Prop} {δ : ι → ℝ≥0∞} (h : ∀ i, Gets (S i) (R i) (δ i)) (d : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    Gets (⋃ i, S i) (fun x (b : (i : ι) → B i) => ∀ i, R i x (b i)) (∑ i, δ i) where
  loc x x' b e r i := (h i).loc x x' _ (fun p hp => e p (Set.mem_iUnion.2 ⟨i, hp⟩)) (r i)
  near := by
    have key : ∀ s : Finset ι, Near (fun x (b : (i : ι) → B i) => ∀ i ∈ s, R i x (b i)) (∑ i ∈ s, δ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact near_free.mono (fun _ _ _ i hi => absurd hi (by simp)) le_rfl (by simp)
      | insert i s hi ih =>
        have j := near_join (R' := R i) (S' := ⋃ j ∈ s, S j) (fun x x' c e r j hj => (h j).loc x x' _
          (fun p hp => e p (Set.mem_biUnion hj hp)) (r j hj)) ih (h i)
          (Set.disjoint_iUnion_right.2 fun j => Set.disjoint_iUnion_right.2 fun hj => d i j fun e => hi (e ▸ hj))
        unfold Near
        rw [unif_again (A := B) i, sum_insert hi, add_comm]
        have e : ((U ((j : ι) → B j)).bind fun a => (U (B i)).map (update a i)) =
            ((U ((j : ι) → B j)).bind fun a => (U (B i)).map (a, ·)).map fun u => update u.1 i u.2 := by
          simp only [PMF.map_bind, PMF.map_comp]; rfl
        rw [e, ← PMF.map_id (U (P → V))]
        refine Coupled.map (j.mono (fun x u r k hk => ?_) le_rfl le_rfl)
        by_cases c : k = i
        · subst c; simpa using r.2
        · rw [update_of_ne c]; exact r.1 k ((mem_insert.1 hk).resolve_left c)
    exact (key univ).mono (fun _ _ r i => r i (mem_univ i)) le_rfl le_rfl
/-- A uniform string read along an injective map of places is uniform. -/
theorem push_comp {T : Type} [Finite T] {u : T → P} (hu : Injective u) : Push fun x : P → V => x ∘ u := by
  let e : (P → V) ≃ (T → V) × ({p // p ∉ Set.range u} → V) := (Equiv.piEquivPiSubtypeProd (· ∈ Set.range u) fun _ => V).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective u hu).symm (Equiv.refl V)) (Equiv.refl _))
  exact (push_equiv e).comp push_fst
/-- A value read off a part of the string. -/
theorem gets_part {T : Type} [Finite T] {u : T → P} (hu : Injective u) {R : (T → V) → β → Prop} {δ : ℝ≥0∞} (h : Near R δ) :
    Gets (Set.range u) (fun x b => R (x ∘ u) b) δ where
  loc x x' b e r := by rwa [show x' ∘ u = x ∘ u from funext fun t => (e _ ⟨t, rfl⟩).symm]
  near := (near_trans (push_comp hu).near h).mono (fun _ _ ⟨_, e, r⟩ => e ▸ r) le_rfl (by simp)
end Gets

/-! ## Values read off the start of an unending string -/
section Seg
variable {V β β' : Type} [Finite V] [Zero V] [Finite β] [Nonempty β] [Finite β'] [Nonempty β'] {L : ℕ}
/-- A string that goes on with zeros. -/
def ext (x : Fin L → V) : ℕ → V := fun i => if h : i < L then x ⟨i, h⟩ else 0
/-- The relation reads the places `S` alone, and couples a string whose first `L` entries are uniform with a uniform value. -/
structure Seg (L : ℕ) (S : Set ℕ) (R : (ℕ → V) → β → Prop) (δ : ℝ≥0∞) : Prop where
  loc : ∀ f f' b, (∀ i ∈ S, f i = f' i) → R f b → R f' b
  near : Near (fun (x : Fin L → V) b => R (ext x) b) δ
theorem Seg.gets {S : Set ℕ} {R : (ℕ → V) → β → Prop} {δ : ℝ≥0∞} (h : Seg L S R δ) :
    Gets {j : Fin L | j.val ∈ S} (fun x b => R (ext x) b) δ where
  loc x x' b e := h.loc _ _ b fun i hi => by
    unfold ext; split_ifs with c
    · exact e ⟨i, c⟩ hi
    · rfl
  near := h.near
theorem Seg.mono {S S' : Set ℕ} {R : (ℕ → V) → β → Prop} {δ δ' : ℝ≥0∞} (h : Seg L S R δ) (hS : S ⊆ S') (hδ : δ ≤ δ') :
    Seg L S' R δ' := ⟨fun f f' b e => h.loc f f' b fun i hi => e i (hS hi), h.near.mono (fun _ _ r => r) le_rfl hδ⟩
theorem Seg.congr {S : Set ℕ} {R R' : (ℕ → V) → β → Prop} {δ : ℝ≥0∞} (h : Seg L S R δ) (e : ∀ f b, R f b ↔ R' f b) :
    Seg L S R' δ := by rwa [show R' = R from funext fun f => funext fun b => propext (e f b).symm]
theorem seg_free : Seg L ∅ (fun (_ : ℕ → V) (_ : β) => True) 0 := ⟨fun _ _ _ _ _ => trivial, near_free⟩
theorem seg_one {i : ℕ} (hi : i < L) : Seg L {i} (fun (f : ℕ → V) b => b = f i) 0 where
  loc f f' b e r := r.trans (e i rfl)
  near := by
    have p : Push fun x : Fin L → V => x ⟨i, hi⟩ :=
      (push_comp (V := V) (u := fun _ : Unit => (⟨i, hi⟩ : Fin L)) fun _ _ _ => rfl).comp (push_equiv (Equiv.funUnique Unit V))
    exact p.near.mono (fun x b r => by rw [r, ext, dif_pos hi]) le_rfl le_rfl
theorem Seg.prod {S S' : Set ℕ} {R : (ℕ → V) → β → Prop} {R' : (ℕ → V) → β' → Prop} {δ δ' : ℝ≥0∞} (h : Seg L S R δ)
    (h' : Seg L S' R' δ') (d : Disjoint S S') : Seg L (S ∪ S') (fun f (u : β × β') => R f u.1 ∧ R' f u.2) (δ + δ') where
  loc f f' u e r := ⟨h.loc f f' _ (fun p hp => e p (.inl hp)) r.1, h'.loc f f' _ (fun p hp => e p (.inr hp)) r.2⟩
  near := (h.gets.prod h'.gets (Set.disjoint_left.2 fun _ a b => Set.disjoint_left.1 d a b)).near
theorem Seg.pi {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, Finite (B i)] [∀ i, Nonempty (B i)] {S : ι → Set ℕ}
    {R : ∀ i, (ℕ → V) → B i → Prop} (h : ∀ i, Seg L (S i) (R i) 0) (d : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    Seg L (⋃ i, S i) (fun f (b : (i : ι) → B i) => ∀ i, R i f (b i)) 0 where
  loc f f' b e r i := (h i).loc f f' _ (fun p hp => e p (Set.mem_iUnion.2 ⟨i, hp⟩)) (r i)
  near := (Gets.pi (fun i => (h i).gets) fun i j c => Set.disjoint_left.2 fun _ a b => Set.disjoint_left.1 (d i j c) a b).near.mono
    (fun _ _ r => r) le_rfl (by simp)
/-- A value read as a function of the string, carried along a map that keeps the uniform distribution. -/
theorem Seg.push {S : Set ℕ} {t : (ℕ → V) → β} {δ : ℝ≥0∞} (h : Seg L S (fun f b => b = t f) δ) {g : β → β'} (hg : Push g) :
    Seg L S (fun f b => b = g (t f)) δ where
  loc f f' b e r := by rw [r, h.loc f f' _ e rfl]
  near := (near_trans h.near hg.near).mono (fun _ _ ⟨_, e, r⟩ => e ▸ r) le_rfl (by simp)
/-- A relation carried along a bijection of values. -/
theorem Seg.equiv {S : Set ℕ} {R : (ℕ → V) → β → Prop} {δ : ℝ≥0∞} (h : Seg L S R δ) (e : β' ≃ β) :
    Seg L S (fun f b => R f (e b)) δ where
  loc f f' b c r := h.loc f f' _ c r
  near := (near_trans h.near (push_equiv e.symm).near).mono (fun _ _ ⟨_, r, c⟩ => by simpa [c] using r) le_rfl (by simp)
/-- Values in order at a fixed step, each read as a function of the string within its step. -/
theorem Seg.vec {n a w : ℕ} {t : ℕ → (ℕ → V) → β} (h : ∀ j < n, Seg L (Set.Ico (a + w * j) (a + w * j + w)) (fun f b => b = t j f) 0) :
    Seg L (Set.Ico a (a + w * n)) (fun f (b : Fin n → β) => b = fun j => t j.val f) 0 := by
  refine ((Seg.pi (fun j : Fin n => h j j.isLt) fun i j c => ?_).mono ?_ le_rfl).congr fun f b => funext_iff.symm
  · rw [Set.Ico_disjoint_Ico]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne c) with l | l
    · have := Nat.mul_le_mul_left w (show i.val + 1 ≤ j.val from l)
      rw [Nat.mul_succ] at this; omega
    · have := Nat.mul_le_mul_left w (show j.val + 1 ≤ i.val from l)
      rw [Nat.mul_succ] at this; omega
  · intro p hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
    have := Nat.mul_le_mul_left w (show j.val + 1 ≤ n from j.isLt)
    rw [Nat.mul_succ] at this
    simp only [Set.mem_Ico] at hj ⊢; omega
/-- Two values read as functions of the string, at two ranges of places that follow each other. -/
theorem Seg.pair {a b c : ℕ} {t : (ℕ → V) → β} {t' : (ℕ → V) → β'} (h : Seg L (Set.Ico a b) (fun f v => v = t f) 0)
    (h' : Seg L (Set.Ico b c) (fun f v => v = t' f) 0) (hab : a ≤ b) (hbc : b ≤ c) :
    Seg L (Set.Ico a c) (fun f (v : β × β') => v = (t f, t' f)) 0 :=
  ((h.prod h' (by rw [Set.Ico_disjoint_Ico]; omega)).mono (by rw [Set.Ico_union_Ico_eq_Ico hab hbc]) (by simp)).congr
    fun _ _ => by rw [Prod.ext_iff]
end Seg
end Nunatak.Engine.Labels
