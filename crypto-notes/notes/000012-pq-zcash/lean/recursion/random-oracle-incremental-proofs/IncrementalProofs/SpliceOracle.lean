import IncrementalProofs.SecondShearBound
/-! Push-forwards, local oracle computations, splicing a fresh oracle off the asked points. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law
section push
variable {A B C E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E]
/-- φ carries μ to ν -/
def Push (μ : Law A) (ν : Law B) (φ : A → B) : Prop := ∀ p : B → Prop, μ.pr (fun x => p (φ x)) = ν.pr p
theorem Push.refl (μ : Law A) : Push μ μ id := fun _ => rfl
theorem Push.trans {μ : Law A} {ν : Law B} {κ : Law C} {φ ψ} (h : Push μ ν φ) (h' : Push ν κ ψ) :
    Push μ κ (fun x => ψ (φ x)) := fun p => (h fun y => p (ψ y)).trans (h' p)
theorem Push.equiv {μ : Law A} {ν : Law B} (e : A ≃ B) (h : ∀ x, ν.w (e x) = μ.w x) : Push μ ν e :=
  μ.pr_equiv ν e h
theorem Push.swap (μ : Law A) (ν : Law B) : Push (μ.prod ν) (ν.prod μ) Prod.swap :=
  Push.equiv (Equiv.prodComm A B) fun _ => mul_comm _ _
theorem Push.assoc (μ : Law A) (ν : Law B) (κ : Law C) :
    Push ((μ.prod ν).prod κ) (μ.prod (ν.prod κ)) (fun x => (x.1.1, x.1.2, x.2)) :=
  Push.equiv (Equiv.prodAssoc A B C) fun _ => (mul_assoc _ _ _).symm
theorem Push.snd (μ : Law A) (ν : Law B) : Push (μ.prod ν) ν Prod.snd := fun p => by
  rw [pr_prod]; simp only [← Finset.sum_mul, μ.one, one_mul]
theorem Push.fst (μ : Law A) (ν : Law B) : Push (μ.prod ν) μ Prod.fst :=
  (Push.swap μ ν).trans (Push.snd ν μ)
theorem Push.right (μ : Law A) {ν : Law B} {κ : Law C} {φ : A → B → C} (h : ∀ x, Push ν κ (φ x)) :
    Push (μ.prod ν) (μ.prod κ) (fun z => (z.1, φ z.1 z.2)) := fun p => by
  rw [pr_prod, pr_prod]
  exact Finset.sum_congr rfl fun x _ => by rw [← h x fun y => p (x, y)]
theorem Push.left (μ : Law A) {ν : Law B} {κ : Law C} {φ : B → C} (h : Push ν κ φ) :
    Push (ν.prod μ) (κ.prod μ) (fun z => (φ z.1, z.2)) :=
  ((Push.swap ν μ).trans (Push.right μ fun _ => h)).trans (Push.swap μ κ)
theorem Push.both {μ : Law A} {ν : Law B} {κ : Law C} {τ : Law E} {φ ψ} (h : Push μ ν φ)
    (h' : Push κ τ ψ) : Push (μ.prod κ) (ν.prod τ) (fun z => (φ z.1, ψ z.2)) :=
  (Push.left κ h).trans (Push.right ν fun _ => h')
theorem Law.pr_prod_le' (μ : Law A) (ν : Law B) (p : A × B → Prop) {δ : ℝ}
    (h : ∀ y, μ.pr (fun x => p (x, y)) ≤ δ) : (μ.prod ν).pr p ≤ δ := by
  rw [← Push.swap ν μ p]; exact pr_prod_le _ _ _ h
end push

/-- an oracle computation: its result and the points it asks are fixed by the answers there -/
structure Loc (D Ω α : Type) where
  run : (D → Ω) → α
  pts : (D → Ω) → Finset D
  loc : ∀ O O', (∀ x ∈ pts O, O x = O' x) → run O' = run O ∧ pts O' = pts O

variable {D Ω α β : Type}
namespace Loc
def ret (a : α) : Loc D Ω α := ⟨fun _ => a, fun _ => ∅, fun _ _ _ => ⟨rfl, rfl⟩⟩
def ask (y : D) : Loc D Ω Ω := ⟨fun O => O y, fun _ => {y}, fun _ _ h => ⟨(h y (by simp)).symm, rfl⟩⟩
noncomputable def bind (A : Loc D Ω α) (g : α → Loc D Ω β) : Loc D Ω β where
  run O := (g (A.run O)).run O
  pts O := A.pts O ∪ (g (A.run O)).pts O
  loc O O' h := by
    have h1 := A.loc O O' fun x hx => h x (Finset.mem_union_left _ hx)
    have h2 := (g (A.run O)).loc O O' fun x hx => h x (Finset.mem_union_right _ hx)
    rw [h1.1, h1.2, h2.1, h2.2]; exact ⟨rfl, rfl⟩
/-- run all of a finite family, keep only the points -/
noncomputable def all {ι : Type} [Fintype ι] (A : ι → Loc D Ω α) : Loc D Ω Unit where
  run _ := ()
  pts O := Finset.univ.biUnion fun i => (A i).pts O
  loc O O' h := ⟨rfl, Finset.biUnion_congr rfl fun i _ =>
    ((A i).loc O O' fun x hx => h x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)).2⟩
end Loc

/-- (O|s) > G -/
noncomputable def ovr (s : Finset D) (O G : D → Ω) : D → Ω := fun x => if x ∈ s then O x else G x
theorem ovr_in {s : Finset D} {O G : D → Ω} {x} (h : x ∈ s) : ovr s O G x = O x := if_pos h
theorem ovr_out {s : Finset D} {O G : D → Ω} {x} (h : x ∉ s) : ovr s O G x = G x := if_neg h
theorem Loc.ovr_eq (A : Loc D Ω α) (O G : D → Ω) :
    A.run (ovr (A.pts O) O G) = A.run O ∧ A.pts (ovr (A.pts O) O G) = A.pts O :=
  A.loc _ _ fun _ hx => (ovr_in hx).symm

variable [Fintype D] [Fintype Ω] [Nonempty Ω]
noncomputable abbrev RO (D Ω : Type) [Fintype D] [Fintype Ω] [Nonempty Ω] := unif (D → Ω)

/-- tab > G is a uniform oracle -/
theorem splice (A : Loc D Ω α) :
    Push ((RO D Ω).prod (RO D Ω)) (RO D Ω) (fun z => ovr (A.pts z.1) z.1 z.2) := by
  let e : (D → Ω) × (D → Ω) ≃ (D → Ω) × (D → Ω) := Function.Involutive.toPerm
    (fun z => (ovr (A.pts z.1) z.1 z.2, ovr (A.pts z.1) z.2 z.1)) (by
      intro z
      simp only [(A.ovr_eq z.1 z.2).2]
      ext x <;> simp only [ovr] <;> split_ifs <;> rfl)
  exact (Push.equiv e fun _ => rfl).trans (Push.fst (RO D Ω) (RO D Ω))

theorem tw_unif (t : ℕ) : TW (RO D Ω) id t := by
  intro s _ f
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pr_unif, dens]
  have : ∀ i, (@Finset.filter _ (fun η : D → Ω => ∀ x ∈ s, id η x = f x) i Finset.univ)
      = Fintype.piFinset fun x => if x ∈ s then {f x} else Finset.univ := by
    intro i; ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, id]
    refine forall_congr' fun x => ?_
    split_ifs with h <;> simp [h]
  rw [div_eq_div_iff (by simp) (by positivity), one_mul]
  norm_cast
  rw [this, Fintype.card_piFinset, Fintype.card_fun, ← Finset.prod_mul_prod_compl s,
    Finset.prod_eq_one (s := s) (fun x hx => by simp [hx]),
    Finset.prod_congr rfl (g := fun _ => Fintype.card Ω) (fun x hx => by simp [Finset.mem_compl.1 hx])]
  rw [one_mul, Finset.prod_const, ← pow_add, Finset.card_compl_add_card]

/-- a computation of ≤ t points sees the same under any two t-wise independent families -/
theorem tw_transfer {H H' : Type} [Fintype H] [Fintype H'] {μ : Law H} {μ' : Law H'}
    {h : H → D → Ω} {h' : H' → D → Ω} {t : ℕ} (w : TW μ h t) (w' : TW μ' h' t) (A : Loc D Ω Prop)
    (ht : ∀ O, (A.pts O).card ≤ t) :
    μ.pr (fun η => A.run (h η)) = μ'.pr (fun η => A.run (h' η)) := by
  let o : D → Ω := Classical.arbitrary _
  let r : (D → Ω) → D → Ω := fun f => ovr (A.pts f) f o
  rw [μ.pr_part (fun η => r (h η)), μ'.pr_part (fun η => r (h' η))]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : r g = g ∧ A.run g
  · have : ∀ f, (r f = g ∧ A.run f) ↔ ∀ x ∈ A.pts g, f x = g x := by
      intro f
      constructor
      · rintro ⟨rfl, -⟩ x hx
        rw [(A.ovr_eq f o).2] at hx
        exact (ovr_in hx).symm
      · intro e
        have l := A.loc g f fun x hx => (e x hx).symm
        refine ⟨?_, l.1 ▸ hg.2⟩
        rw [← hg.1]; funext x
        simp only [r, ovr, l.2]; split_ifs with hx
        · exact e x hx
        · rfl
    simp only [this]
    rw [w _ (ht g), w' _ (ht g)]
  · have : ∀ f, ¬ (r f = g ∧ A.run f) := by
      rintro f ⟨rfl, e⟩
      refine hg ⟨?_, (A.ovr_eq f o).1 ▸ e⟩
      funext x
      simp only [r, (A.ovr_eq f o).2, ovr]; split_ifs <;> rfl
    rw [μ.pr_false fun η => this _, μ'.pr_false fun η => this _]

/-- O* = tab > f|(new points of A2) > G is uniform for a t-wise independent f -/
theorem splice2 {H : Type} [Fintype H] {μ : Law H} {h : H → D → Ω} {t : ℕ} (w : TW μ h t)
    (A1 : Loc D Ω α) (A2 : Loc D Ω β) (ht : ∀ O, (A2.pts O \ A1.pts O).card ≤ t) :
    Push (((RO D Ω).prod μ).prod (RO D Ω)) (RO D Ω) (fun z =>
      ovr (A2.pts (ovr (A1.pts z.1.1) z.1.1 (h z.1.2))) (ovr (A1.pts z.1.1) z.1.1 (h z.1.2)) z.2) := by
  intro p
  rw [← ((Push.left (RO D Ω) (splice A1)).trans (splice A2)) p, ← Push.swap _ _ _, pr_prod,
    ← Push.swap (RO D Ω) ((RO D Ω).prod (RO D Ω)), pr_prod]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [pr_prod, pr_prod]
  congr 1
  refine Finset.sum_congr rfl fun O _ => ?_
  congr 1
  refine tw_transfer w (tw_unif t)
    ⟨fun f => p (ovr (A2.pts (ovr (A1.pts O) O f)) (ovr (A1.pts O) O f) G),
      fun f => A2.pts (ovr (A1.pts O) O f) \ A1.pts O, fun f f' e => ?_⟩ fun f => ?_
  · have e' : ∀ x ∈ A2.pts (ovr (A1.pts O) O f), ovr (A1.pts O) O f x = ovr (A1.pts O) O f' x := by
      intro x hx
      unfold ovr; split_ifs with h1
      · rfl
      · exact e x (Finset.mem_sdiff.2 ⟨hx, h1⟩)
    rw [(A2.loc _ _ e').2]
    refine ⟨congrArg p (funext fun x => ?_), rfl⟩
    by_cases hx : x ∈ A2.pts (ovr (A1.pts O) O f)
    · rw [ovr_in hx, ovr_in hx, e' x hx]
    · rw [ovr_out hx, ovr_out hx]
  · have := ht (ovr (A1.pts O) O f)
    rwa [(A1.ovr_eq O f).2] at this

#print axioms splice
#print axioms tw_transfer
#print axioms splice2
end IncrementalProofs
