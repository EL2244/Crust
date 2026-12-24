import MoulinCores.Proof.Wire.FirstBoard.Algebra

/-! # Hand pads and deposits: two tables that differ in the cells of lots alone -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Hand
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) {α β : Type}
attribute [-instance] instDecidableEqSum

theorem ro_eq {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = ((T z).elim (ν z) .pure).map fun v => (v, update T z (some v)) := by
  rcases h : T z with _ | v
  · exact ro_none ν h
  · rw [ro_some ν h, Option.elim_some, PMF.pure_map, ← h, update_eq_self]
theorem look_drawn {z : Table R} {T : Tab (V R)} {v : z.Val} (h : T (.inr z) = some v) :
    lawWith (ro (ν R)) (look z : Run R z.Val) T = .pure (v, T) := (lawWith_call _ _ _).trans (ro_some _ h)
theorem law_hands (y : Lot) : ν R (.inr (.hands y)) = unif (p.Party → p.Party → y.Msg R) := by
  cases y <;> exact congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)

def Grows (T U : Tab (V R)) : Prop := ∀ z v, T z = some v → U z = some v
theorem Grows.trans {T U W : Tab (V R)} (a : Grows T U) (b : Grows U W) : Grows T W := fun z v e => b z v (a z v e)
theorem grows_update {T : Tab (V R)} {z v} (h : v ∈ ((T z).elim (ν R z) .pure).support) : Grows T (update T z (some v)) := fun y w e => by
  by_cases a : y = z
  · subst a
    rw [e] at h
    simpa using h
  · rwa [update_of_ne a]
/-- The table holds the hidden values of a kit and its pool. -/
def Has (T : Tab (V R)) (κ : Name) (s : Hidden R) : Prop :=
  T (.inr (.screens κ)) = some (s.screen, s.factor) ∧ T (.inr .tagKeys) = some s.tagKeys ∧ T (.inr (.blinds κ.1)) = some s.blind
theorem Has.grow {T U : Tab (V R)} {κ s} (h : Has T κ s) (g : Grows T U) : Has U κ s := ⟨g _ _ h.1, g _ _ h.2.1, g _ _ h.2.2⟩
theorem hidden_drawn {T : Tab (V R)} {κ s} (h : Has T κ s) : lawWith (ro (ν R)) (Mid.hidden κ) T = .pure (s, T) := by
  simp only [Mid.hidden, lawWith_seq, look_drawn h.1, look_drawn h.2.1, look_drawn h.2.2, PMF.pure_bind, lawWith_pure]
theorem has_hidden (κ : Name) (T : Tab (V R)) : ∀ r ∈ (lawWith (ro (ν R)) (Mid.hidden κ) T).support, Has r.2 κ r.1 := by
  intro r hr
  simp only [Mid.hidden, look, mem_lawWith_seq, lawWith_call, ro_eq, PMF.mem_support_map_iff, mem_lawWith_pure] at hr
  obtain ⟨_, ⟨s, -, rfl⟩, _, ⟨K, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩ := hr
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only
  · rw [update_of_ne (by simp), update_of_ne (by simp), update_self]
  · rw [update_of_ne (by simp), update_self]
  · rw [update_self]

/-! ## Jobs that serve a lot -/
def Names (J : Job R) : Lot → Prop | .pool n => J.kit.1 = n | .kit κ => J.kit = κ | .nonce ν => J.nonce = ν
def Serves (lots : Lot → Option (Job R)) (J : Job R) (y : Lot) : Prop :=
  (∀ J', lots y = some J' → J.Agree J' y) ∧ (∀ J', lots (.pool J.kit.1) = some J' → J.Agree J' (.pool J.kit.1)) ∧ Names J y
def Alike (J J' : Job R) (y : Lot) : Prop :=
  J.Agree J' y ∧ J.named.blind = J'.named.blind ∧ J.kit.1 = J'.kit.1 ∧ ∀ κ, y = .kit κ → J.kit = J'.kit
theorem agree_both {J J' J₀ : Job R} {y : Lot} (a : J.Agree J₀ y) (b : J'.Agree J₀ y) : J.Agree J' y := by
  cases y <;> simp only [Job.Agree] at a b ⊢ <;> simp only [a, b, and_self]
theorem alike {lots : Lot → Option (Job R)} {J J' : Job R} {y : Lot} (h : lots y ≠ none) (h' : lots (.pool J.kit.1) ≠ none)
    (a : Serves lots J y) (b : Serves lots J' y) : Alike J' J y := by
  obtain ⟨J₀, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨J₁, e'⟩ := Option.ne_none_iff_exists'.1 h'
  have c := agree_both (b.1 _ e) (a.1 _ e)
  have k : J'.kit.1 = J.kit.1 := by
    cases y with
    | pool n => exact b.2.2.trans a.2.2.symm
    | kit κ => exact congrArg _ (b.2.2.trans a.2.2.symm)
    | nonce ν => exact c.2.1
  refine ⟨c, (b.2.1 _ (k ▸ e')).2.1.trans (a.2.1 _ e').2.1.symm, k, ?_⟩
  rintro κ rfl
  exact b.2.2.trans a.2.2.symm
/-- What the helper `j` deposits, with no pad. -/
def part (J : Job R) (s : Hidden R) (j : p.Party) (y : Lot) : y.Msg R := (products C' (panel J.crew) J.named s J.base.values j).part y
/-- The deposits `d` are the products under the hand pads `h`. -/
def Link (J : Job R) (s : Hidden R) (y : Lot) (h d : p.Party → p.Party → y.Msg R) : Prop :=
  ∀ j ∈ (panel J.crew \ p.signers J.crew) \ C, d j j = part panel C' J s j y + ∑ l ∈ crowd C J, h j l
def Good (lots : Lot → Option (Job R)) (T : Tab (V R)) (y : Lot) (h d : p.Party → p.Party → y.Msg R) : Prop :=
  ∃ J s, Has T J.kit s ∧ (∀ J', Serves lots J' y → Alike J' J y) ∧ Link panel C C' J s y h d
def Rel (lots : Lot → Option (Job R)) (T T' : Tab (V R)) : Prop := (∀ z, (∀ y, z ≠ .inr (.hands y)) → T' z = T z) ∧
  ∀ y, T (.inr (.hands y)) = none ∧ T' (.inr (.hands y)) = none ∨
    ∃ h d, T (.inr (.hands y)) = some h ∧ T' (.inr (.hands y)) = some d ∧ Good panel C C' lots T y h d

variable {panel C C'} {lots lots' : Lot → Option (Job R)} {T T' U : Tab (V R)}
theorem Good.link {y h d J s} (g : Good panel C C' lots T y h d) (a : Serves lots J y) (b : Has T J.kit s) : Link panel C C' J s y h d := by
  obtain ⟨J', s', b', k, l⟩ := g
  obtain ⟨c, e₁, e₂, e₃⟩ := k J a
  have bl : s.blind = s'.blind := Option.some.inj (b.2.2.symm.trans (e₂ ▸ b'.2.2))
  have cr : J.crew = J'.crew := by cases y <;> exact c.1
  have (j : p.Party) : part panel C' J s j y = part panel C' J' s' j y := by
    cases y with
    | pool n => simp only [part, products, Products.part, Rings.Outputs.zip, Job.base, Wire.Job.values, cr, e₁, bl, c.2.2.1, c.2.2.2]
    | kit κ =>
      have sc := Option.some.inj (b.1.symm.trans (e₃ κ rfl ▸ b'.1))
      obtain ⟨-, c₁, c₂, c₃, c₄, c₅, c₆⟩ := c
      simp only [part, products, Products.part, Rings.Outputs.zip, Job.base, Wire.Job.values, cr, e₁, bl, c₁, c₂, c₃, c₄, c₅, c₆,
        (Prod.mk.inj sc).1, (Prod.mk.inj sc).2]
      rfl
    | nonce ν => simp only [part, products, Products.part, Rings.Outputs.zip, Job.base, Wire.Job.values, cr, e₁, bl, c.2.2.1, c.2.2.2]
  intro j hj
  rw [this, crowd, cr]
  exact l j (cr ▸ hj)
theorem Rel.mono (h : Rel panel C C' lots T T') (m : ∀ y J, lots y = some J → lots' y = some J) : Rel panel C C' lots' T T' :=
  ⟨h.1, fun y => (h.2 y).imp_right fun ⟨a, d, e₁, e₂, J, s, g₁, g₂, g₃⟩ => ⟨a, d, e₁, e₂, J, s, g₁,
    fun J' k => g₂ J' ⟨fun _ e => k.1 _ (m _ _ e), fun _ e => k.2.1 _ (m _ _ e), k.2.2⟩, g₃⟩⟩
theorem Rel.has {κ s} (h : Rel panel C C' lots T T') (a : Has T κ s) : Has T' κ s :=
  ⟨(h.1 _ (by simp)).trans a.1, (h.1 _ (by simp)).trans a.2.1, (h.1 _ (by simp)).trans a.2.2⟩
theorem Good.grow {y h d} (g : Good panel C C' lots T y h d) (k : Grows T U) : Good panel C C' lots U y h d :=
  let ⟨J, s, g₁, g₂⟩ := g; ⟨J, s, g₁.grow k, g₂⟩

/-! ## Code that reads no lot -/
def Quiet : Run R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Quiet (k b)
  | .ask z k => (∀ y, z ≠ .inr (.hands y)) ∧ ∀ v, Quiet (k v)
theorem Quiet.bind {q : Run R α} {f : α → Run R β} (a : Quiet q) (b : ∀ x, Quiet (f x)) : Quiet (q >>= f) := by
  induction q with
  | ret x => exact b x
  | draw l k ih => exact fun x => ih x (a x)
  | ask z k ih => exact ⟨a.1, fun v => ih v (a.2 v)⟩
theorem Quiet.map {q : Run R α} (f : α → β) (a : Quiet q) : Quiet (f <$> q) := a.bind fun _ => trivial
theorem Quiet.run {q : Run R α} (a : Quiet q) (h : Rel panel C C' lots T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel panel C C' lots r.2 r'.2 ∧ Grows T r.2) 1 0 (lawWith (ro (ν R)) q T) (lawWith (ro (ν R)) q T') := by
  induction q generalizing T T' with
  | ret x => exact Coupled.pure ⟨rfl, h, fun _ _ e => e⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (a b) h
  | ask z k ih =>
    show Coupled _ 1 0 ((ro (ν R) z T).bind _) ((ro (ν R) z T').bind _)
    rw [ro_eq, ro_eq, h.1 z a.1, PMF.bind_map, PMF.bind_map]
    refine coupled_binds _ fun v hv => (ih v (a.2 v) (T := update T z (some v)) (T' := update T' z (some v)) ⟨fun y hy => ?_, fun y => ?_⟩).mono
      (fun _ _ e => ⟨e.1, e.2.1, (grows_update hv).trans e.2.2⟩) le_rfl le_rfl
    · by_cases e : y = z
      · subst e; simp
      · rw [update_of_ne e, update_of_ne e, h.1 y hy]
    · rw [update_of_ne (a.1 y).symm, update_of_ne (a.1 y).symm]
      exact (h.2 y).imp_right fun ⟨x, d, e₁, e₂, g⟩ => ⟨x, d, e₁, e₂, g.grow (grows_update hv)⟩

/-! ## The cell of a lot -/
theorem exists_equiv {P M : Type} [Fintype P] [AddCommGroup M] [Fintype M] (A H : Finset P) (hd : Disjoint A H) {i : P} (hi : i ∈ H) (c : P → M) :
    ∃ e : (P → P → M) ≃ (P → P → M), ∀ h, ∀ j ∈ A, e h j j = c j + ∑ l ∈ H, h j l := by
  let f (h : P → P → M) (j l : P) : M := if j ∈ A then if l = j then c j + ∑ l ∈ H, h j l else if l = i then h j j else h j l else h j l
  refine ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun h h' e => funext fun j => ?_), fun h j hj => by simp [f, hj]⟩
  have at' (l) : f h j l = f h' j l := by rw [e]
  by_cases hj : j ∈ A
  · have ne : i ≠ j := fun k => disjoint_left.1 hd hj (k ▸ hi)
    have other (l) (k : l ≠ i) : h j l = h' j l := by
      by_cases k' : l = j
      · simpa [f, hj, ne, k'] using at' i
      · simpa [f, hj, k, k'] using at' l
    have s : ∑ l ∈ H, h j l = ∑ l ∈ H, h' j l := by simpa [f, hj] using at' j
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, sum_congr rfl fun l k => other l (ne_of_mem_erase k), add_left_inj] at s
    funext l
    by_cases k : l = i
    · rwa [k]
    · exact other l k
  · funext l; simpa [f, hj] using at' l
theorem lot_step (h : Rel panel C C' lots T T') {J : Job R} {s : Hidden R} {y : Lot} (a : Serves lots J y) (h₁ : lots y ≠ none)
    (h₂ : lots (.pool J.kit.1) ≠ none) (b : Has T J.kit s) (ne : (crowd C J).Nonempty) :
    Coupled (fun r r' => Link panel C C' J s y r.1 r'.1 ∧ r.2 (.inr (.hands y)) = some r.1 ∧ r'.2 (.inr (.hands y)) = some r'.1 ∧
        Rel panel C C' lots r.2 r'.2 ∧ Grows T r.2 ∧ Grows T' r'.2) 1 0
      (lawWith (ro (ν R)) (look (.hands y) : Run R _) T) (lawWith (ro (ν R)) (look (.hands y) : Run R _) T') := by
  rcases h.2 y with ⟨e₁, e₂⟩ | ⟨x, d, e₁, e₂, g⟩
  · obtain ⟨i, hi⟩ := ne
    obtain ⟨e, he⟩ := exists_equiv ((panel J.crew \ p.signers J.crew) \ C) (crowd C J)
      (disjoint_left.2 fun j k k' => (mem_sdiff.1 (mem_sdiff.1 k).1).2 (mem_sdiff.1 k').1) hi fun j => part panel C' J s j y
    have g (T : Tab (V R)) (k : T (.inr (.hands y)) = none) (v) : Grows T (update T (.inr (.hands y)) (some v)) := fun z w e => by
      rwa [update_of_ne (by rintro rfl; rw [k] at e; cases e)]
    rw [look, lawWith_call, lawWith_call, ro_none _ e₁, ro_none _ e₂, law_hands]
    refine Coupled.map ((coupled_unif e).mono ?_ le_rfl le_rfl)
    rintro x _ rfl
    refine ⟨he x, by simp, by simp, ⟨fun z k => ?_, fun y' => ?_⟩, g T e₁ _, g T' e₂ _⟩
    · dsimp only; rw [update_of_ne (k y), update_of_ne (k y), h.1 z k]
    · dsimp only
      by_cases k : y' = y
      · subst k
        exact .inr ⟨x, e x, update_self .., update_self .., J, s, b.grow (g T e₁ _), fun J' k => alike h₁ h₂ a k, he x⟩
      · rw [update_of_ne (by simpa using k), update_of_ne (by simpa using k)]
        exact (h.2 y').imp_right fun ⟨x, d, e₁', e₂', k⟩ => ⟨x, d, e₁', e₂', k.grow (g T e₁ _)⟩
  · rw [look_drawn e₁, look_drawn e₂]
    exact Coupled.pure ⟨g.link a b, e₁, e₂, h, fun _ _ e => e, fun _ _ e => e⟩

end MoulinCores.Wire.First.Mid.Hand
