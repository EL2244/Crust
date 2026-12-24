import Quantum.Proof.RangeAvg
/-! # The two worlds of SmallRange on uniform tables -/
noncomputable section
namespace Quantum.Range
open Classical Finset
variable {C W Y : Type}

/-- The mean of Q at the kernel of a uniform map to Y is near Q at equality. -/
theorem ker_near (hP : PolyBound) (hK : KernelPoly) [Fintype C] [Fintype Y] [Nonempty Y] {D : ℕ}
    {Q : (C → C → Prop) → ℝ} (hQ : RelDeg D Q) (h1 : ∀ E, Q E ∈ Set.Icc (0 : ℝ) 1) :
    |(avg fun b : C → Y => Q fun x y => b x = b y) - Q Eq| ≤ Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Y) := by
  obtain ⟨p, hd, h0, hr⟩ := hK C D Q hQ
  have := hP p D hd (h0 ▸ h1 _) (fun r hr0 => by
    rw [hr r hr0]; have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩; exact avg_mem fun _ => h1 _) _ (Fintype.card_pos (α := Y))
  rw [hr _ Fintype.card_pos, h0] at this
  rw [← avg_equiv ((Equiv.refl C).arrowCongr (Fintype.equivFin Y).symm)]
  simpa [Equiv.arrowCongr_apply] using this
/-- Step 1: a uniform function against a small range. -/
theorem small_range (hP : PolyBound) (hK : KernelPoly) [Fintype C] [Fintype Y] [Nonempty Y] [Fintype W] [Nonempty W]
    {D : ℕ} {P : (C → W) → ℝ} (h1 : ∀ H, P H ∈ Set.Icc (0 : ℝ) 1) (hD : Deg (V := fun _ => W) D P) :
    |(avg fun b : C → Y => avg fun H : Y → W => P (H ∘ b)) - avg P| ≤ Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Y) := by
  have := ker_near (Y := Y) hP hK (hD.rel (fun H : C → W => H) fun T a a' h g hg => avg_fun_ker T a a' h g hg)
    fun E => avg_mem fun _ => h1 _
  rw [rep_eq] at this
  have e (b : C → Y) := avg_fun_ker univ b (rep fun x y => b x = b y) (fun x _ y _ => (rep_eq_iff (ker_equiv b) x y).symm) P
    fun u u' e => congrArg P (funext fun c => e c (mem_univ c))
  simp only [e]
  exact this
/-- Step 2: a uniform function against a uniform permutation. -/
theorem fun_perm (hP : PolyBound) (hK : KernelPoly) [Fintype Y] [Nonempty Y] {D : ℕ} {P : (Y → Y) → ℝ}
    (h1 : ∀ H, P H ∈ Set.Icc (0 : ℝ) 1) (hD : Deg (V := fun _ => Y) D P) :
    |avg P - avg fun π : Equiv.Perm Y => P π| ≤ Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Y) := by
  have := ker_near (Y := Y) hP hK (hD.rel (fun π : Equiv.Perm Y => (π : Y → Y)) fun T a a' h g hg => avg_perm_ker T a a' h g hg)
    fun E => avg_mem fun _ => h1 _
  rw [rep_eq] at this
  have e : (avg fun b : Y → Y => avg fun π : Equiv.Perm Y => P (π ∘ rep fun x y => b x = b y)) = avg P := by
    have (b : Y → Y) := avg_perm_ker univ (rep fun x y => b x = b y) b (fun x _ y _ => rep_eq_iff (ker_equiv b) x y) P
      fun u u' e => congrArg P (funext fun c => e c (mem_univ c))
    simp only [this]
    rw [avg_comm]
    have (π : Equiv.Perm Y) : (avg fun b : Y → Y => P (π ∘ b)) = avg P := avg_equiv ((Equiv.refl Y).arrowCongr π) P
    simp only [this, avg_const]
  rw [e] at this
  exact this
theorem coreOne (hP : PolyBound) (hK : KernelPoly) : CoreOne := by
  intro C Y U _ _ _ _ _ D P h1 hD
  have s1 := small_range (Y := Y) hP hK h1 hD
  have e1 : (avg fun b : C → Y => avg fun H : Y → Y × U => P (H ∘ b)) =
      avg fun w : (C → Y) × (Y → U) => avg fun f : Y → Y => P fun x => (f (w.1 x), w.2 (w.1 x)) := by
    rw [avg_prod (A := C → Y)]
    congr 1; funext b
    rw [avg_comm, ← avg_prod (fun w : (Y → Y) × (Y → U) => P fun x => (w.1 (b x), w.2 (b x))),
      ← avg_equiv (Equiv.arrowProdEquivProdArrow Y (fun _ => Y) fun _ => U)]
    rfl
  have e2 : (avg fun w : (C → Y) × (Y → U) => P fun x => (w.1 x, w.2 (w.1 x))) =
      avg fun w : (C → Y) × (Y → U) => avg fun π : Equiv.Perm Y => P fun x => (π (w.1 x), w.2 (w.1 x)) := by
    rw [avg_comm, ← avg_const (A := Equiv.Perm Y) (avg fun w : (C → Y) × (Y → U) => P fun x => (w.1 x, w.2 (w.1 x)))]
    congr 1; funext π
    rw [← avg_equiv (((Equiv.refl C).arrowCongr π).prodCongr (π.arrowCongr (Equiv.refl U)))]
    simp [Equiv.arrowCongr_apply]
  have s2 := avg_near (A := (C → Y) × (Y → U)) fun w => fun_perm hP hK
    (P := fun f : Y → Y => P fun x => (f (w.1 x), w.2 (w.1 x))) (fun _ => h1 _)
    (hD.through (V' := fun _ => Y) (fun f x => (f (w.1 x), w.2 (w.1 x))) w.1 fun c u u' e => by rw [e])
  rw [e1] at s1; rw [e2]
  have : Real.pi ^ 2 * D ^ 3 / (3 * Fintype.card Y) =
      Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Y) + Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Y) := by ring
  rw [this]
  exact abs_le.2 ⟨by linarith [abs_le.1 s1, abs_le.1 s2], by linarith [abs_le.1 s1, abs_le.1 s2]⟩
theorem core (h : CoreOne) : Core := by
  intro C P Y Z _ _ _ _ _ _ s D F h1 hD
  have := h C Y ((p : P) → Z p) D (fun H => F fun x => ((H x).1, (H x).2 (s x))) (fun _ => h1 _)
    (hD.through (V' := fun _ => Y × ((p : P) → Z p)) (fun H x => ((H x).1, (H x).2 (s x))) id fun c u u' e => by
      simp only [id] at e; rw [e])
  let e0 : (C → Y × ((p : P) → Z p)) ≃ ((x : C) → Y × Z (s x)) × ((x : C) → (p : {p // p ≠ s x}) → Z p) :=
    (Equiv.piCongrRight fun x => ((Equiv.refl Y).prodCongr (Equiv.piSplitAt (s x) Z)).trans (Equiv.prodAssoc _ _ _).symm).trans
      (Equiv.arrowProdEquivProdArrow C _ _)
  let e1 : (Y → (p : P) → Z p) ≃ ((c : P × Y) → Z c.1) :=
    ⟨fun G c => G c.2 c.1, fun G y p => G (p, y), fun _ => rfl, fun _ => rfl⟩
  rw [← avg_fst e0 F, ← avg_equiv ((Equiv.refl (C → Y)).prodCongr e1)]
  exact this
end Quantum.Range
