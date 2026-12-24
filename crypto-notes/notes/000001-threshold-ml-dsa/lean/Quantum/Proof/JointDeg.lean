import Quantum.Proof.Joint
import Common.Prog
import Common.Oracle
/-! # Degrees of functions of tables -/
noncomputable section
namespace Quantum.Joint
open Classical Common Finset
variable {C Y M N P Q β : Type} {R : Q → Type} {S : Regs}

theorem Junta.mono {A B : Finset C} {f : (C → Y) → M} (h : Junta A f) (s : A ⊆ B) : Junta B f :=
  fun a b e => h a b fun c hc => e c (s hc)
theorem Junta.const (m : M) : Junta (∅ : Finset C) fun _ : C → Y => m := fun _ _ _ => rfl
theorem Junta.pair {A B : Finset C} {f : (C → Y) → M} {g : (C → Y) → N} (hf : Junta A f) (hg : Junta B g) (m : M → N → P) :
    Junta (A ∪ B) fun h => m (f h) (g h) := fun a b e => by
  show m (f a) (g a) = m (f b) (g b)
  rw [hf a b fun c hc => e c (mem_union_left _ hc), hg a b fun c hc => e c (mem_union_right _ hc)]
namespace Deg
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] {s s' : ℕ}
theorem mono {f : (C → Y) → M} (h : Deg s f) (le : s ≤ s') : Deg s' f := by
  induction h with
  | junta A f hA hf => exact .junta A f (hA.trans le) hf
  | add _ _ a b => exact a.add b
theorem const (s : ℕ) (m : M) : Deg s fun _ : C → Y => m := .junta ∅ _ (by simp) (Junta.const m)
theorem zero (s : ℕ) : Deg s (0 : (C → Y) → M) := const s 0
theorem sum {ι : Type} (I : Finset ι) {f : ι → (C → Y) → M} (h : ∀ i ∈ I, Deg s (f i)) : Deg s fun t => ∑ i ∈ I, f i t := by
  induction I using Finset.induction_on with
  | empty => simpa using const s (0 : M)
  | insert i I hi ih =>
    have := (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]; exact this
/-- A map that reads the cells of A and is additive in the value adds the size of A. -/
theorem apply {f : (C → Y) → M} (h : Deg s f) {A : Finset C} {m : (C → Y) → M →+ N} (hm : Junta A m) :
    Deg (s + A.card) fun t => m t (f t) := by
  induction h with
  | junta B f hB hf =>
    exact .junta (B ∪ A) _ ((card_union_le _ _).trans (Nat.add_le_add_right hB _)) (hf.pair hm fun a b => b a)
  | add _ _ a b =>
    have := a.add b
    simp only [Pi.add_apply, map_add]; exact this
theorem map {f : (C → Y) → M} (h : Deg s f) (m : M →+ N) : Deg s fun t => m (f t) := by
  simpa using h.apply (A := ∅) (m := fun _ => m) (Junta.const m)
/-- Degrees add under a product. -/
theorem mul {f : (C → Y) → M} {g : (C → Y) → N} (hf : Deg s f) (hg : Deg s' g) (m : M →+ N →+ P) :
    Deg (s + s') fun t => m (f t) (g t) := by
  induction hf with
  | junta A f hA hf =>
    have := hg.apply (A := A) (m := fun t => m (f t)) fun a b e => by show m (f a) = m (f b); rw [hf a b e]
    exact this.mono (by omega)
  | add _ _ a b =>
    have := a.add b
    simp only [Pi.add_apply, map_add, AddMonoidHom.add_apply]; exact this
/-- A test that reads the cells of A adds the size of A. -/
theorem ite {f : (C → Y) → M} (h : Deg s f) {A : Finset C} {p : (C → Y) → Prop} (hp : Junta A p) :
    Deg (s + A.card) fun t => if p t then f t else 0 := by
  have := h.apply (A := A) (m := fun t => if p t then AddMonoidHom.id M else 0) fun a b e => by
    show (if p a then _ else _) = if p b then _ else _
    rw [hp a b e]
  refine (congrArg (Deg _) (funext fun t => ?_)).mp this
  split <;> rfl
/-- A choice by a value that reads the cells of A adds the size of A. -/
theorem cases [Fintype C] [Fintype Y] {ι : Type} {A : Finset C} {v : (C → Y) → ι} (hv : Junta A v) {G : ι → (C → Y) → M}
    (hG : ∀ i, Deg s (G i)) : Deg (s + A.card) fun t => G (v t) t := by
  have := sum (univ.image v) (f := fun i t => if v t = i then G i t else 0) fun i _ =>
    (hG i).ite (A := A) (p := fun t => v t = i) fun a b e => by show (v a = i) = (v b = i); rw [hv a b e]
  refine (congrArg (Deg _) (funext fun t => ?_)).mp this
  rw [sum_ite_eq]; simp
/-- A choice by the value of a routine with at most J calls adds n J. -/
theorem tree [Fintype C] [Fintype Y] [Zero β] {rd : (C → Y) → (x : Q) → Option (R x)} {n : ℕ} (hl : Local rd n) {o : Q → Bool}
    {G : β → (C → Y) → M} (hG : ∀ b, Deg s (G b)) (f : Prog Q R β) {J : ℕ} (hf : Law.Plain o f J) :
    Deg (s + n * J) fun t => G (value (rd t) f) t := by
  induction f generalizing J with
  | ret b => exact (hG b).mono (Nat.le_add_right _ _)
  | draw p k _ => exact hf.elim
  | ask x k ih =>
    obtain ⟨_, hJ, hk⟩ := hf
    obtain ⟨A, hA, hx⟩ := hl x
    have := cases (s := s + n * (J - 1)) hx (G := fun r t => G (r.elim 0 fun r => value (rd t) (k r)) t) fun r => by
      cases r with
      | none => exact (hG 0).mono (Nat.le_add_right _ _)
      | some r => exact ih r (hk r)
    refine this.mono ?_
    obtain ⟨J, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_succ]; omega
/-- The same for the values of the routines F i at the places of I. -/
theorem trees [Fintype C] [Fintype Y] [Zero β] {rd : (C → Y) → (x : Q) → Option (R x)} {n : ℕ} (hl : Local rd n) {o : Q → Bool}
    {ι : Type} {F : ι → Prog Q R β} {J : ℕ} (hF : ∀ i, Law.Plain o (F i) J) (I : Finset ι) {s : ℕ}
    {G : (ι → β) → (C → Y) → M} (hG : ∀ w, Deg s (G w)) :
    Deg (s + n * J * I.card) fun t => G (fun i => if i ∈ I then value (rd t) (F i) else 0) t := by
  induction I using Finset.induction_on generalizing G s with
  | empty => simpa using hG fun _ => 0
  | insert i I hi ih =>
    have := tree hl (s := s + n * J * I.card)
      (G := fun b t => G (Function.update (fun i => if i ∈ I then value (rd t) (F i) else 0) i b) t)
      (fun b => ih (G := fun w => G (Function.update w i b)) fun w => hG _) (F i) (hF i)
    rw [card_insert_of_notMem hi, Nat.mul_succ, ← Nat.add_assoc]
    refine (congrArg (Deg _) (funext fun t => ?_)).mp this
    congr 1
    funext j
    by_cases e : j = i
    · subst e; simp
    · simp [e]
end Deg

theorem deg_cut {s : ℕ} {Ψ : State C Y S} (h : Deg s Ψ) (c : C) (y : Y) : Deg (s + 1) (cut c y Ψ) :=
  h.ite (A := {c}) (p := fun t => t c = y) fun a b e => by show (a c = y) = (b c = y); rw [e c (mem_singleton_self c)]
theorem deg_act {s : ℕ} {Ψ : State C Y S} (h : Deg s Ψ) (A : Matrix S.Basis S.Basis ℂ) : Deg s fun t => A.mulVec (Ψ t) :=
  h.map A.mulVecLin.toAddMonoidHom
theorem deg_reset {s : ℕ} [AddCommMonoid M] {f : (C → Y) → M} (h : Deg s f) (L : Finset C) (u : C → Y) :
    Deg s fun t => f (reset L u t) := by
  induction h with
  | junta A f hA hf => exact .junta A _ hA fun a b e => hf _ _ fun c hc => by simp only [reset, e c hc]
  | add _ _ a b => exact a.add b
variable [Fintype C] [Fintype Y]
theorem deg_avg {s : ℕ} {Ψ : State C Y S} (h : Deg s Ψ) (L : Finset C) : Deg s (avg L Ψ) := by
  have := (Deg.sum univ fun u _ => deg_reset h L u).map
    (DistribSMul.toAddMonoidHom (S.Basis → ℂ) (Fintype.card (C → Y) : ℂ)⁻¹)
  refine (congrArg (Deg _) (funext fun t => funext fun z => ?_)).mp this
  simp [avg, div_eq_inv_mul, mul_sum]
theorem deg_lay {s : ℕ} {Ψ : State C Y S} (h : Deg s Ψ) {rd : (C → Y) → (x : Q) → Option (R x)} {n : ℕ} {o : Q → Bool} {J : ℕ}
    (l : Finset (Fin S.K)) {f : S.X → Prog Q R S.V} (hl : Local rd n) (hf : ∀ x, Law.Plain o (f x) J) :
    Deg (s + n * J * l.card) (lay rd l f Ψ) := by
  have one (z : S.Basis) := Deg.trees hl (F := fun i => f (z.1 i)) (fun i => hf _) l (s := s)
    (G := fun w t => Pi.single (M := fun _ => ℂ) z (Ψ t (z.1, fun i => z.2.1 i - w i, z.2.2))) fun w =>
      h.map ((AddMonoidHom.single (fun _ => ℂ) z).comp (Pi.evalAddMonoidHom (fun _ => ℂ) (z.1, fun i => z.2.1 i - w i, z.2.2)))
  refine (congrArg (Deg _) (funext fun t => ?_)).mp (Deg.sum univ fun z _ => one z)
  funext z
  rw [Finset.sum_apply, sum_eq_single z (fun b _ hb => Pi.single_eq_of_ne (Ne.symm hb) _) (by simp), Pi.single_eq_same]
  simp only [lay, shift]
  congr 3
  funext i
  split <;> simp
theorem degrees : Degrees := fun _ _ _ _ _ _ _ _ _ h =>
  ⟨fun _ => h.mono, deg_cut h, deg_act h, deg_avg h, fun _ _ _ _ l _ hl hf => deg_lay h l hl hf⟩
end Quantum.Joint
