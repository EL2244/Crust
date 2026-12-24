import Model.Lighter.GaDef
/-! Composition with a potential, and the steps of two games on records. -/
namespace Lighter
open Skel Skel.Dist Skel.Prog Sig E2E Classical
attribute [local irreducible] unifNat draws prodF sumTo

theorem renyi_bind_supp {α β : Type} {b : Nat} {P Q : Dist α} {k k' : α → Dist β} {r M : Rat} (h : RenyiLe b P Q r) (hM : 0 ≤ M)
    (hk : ∀ x, P.Supp x → RenyiLe b (k x) (k' x) M) : RenyiLe b (P.bind k) (Q.bind k') (r * M) := by
  have h' := h.bind (k := fun x => if P.Supp x then k x else Dist.zero) (k' := k') hM fun x => by
    by_cases hx : P.Supp x
    · simp only [hx, if_true]; exact hk x hx
    · simp only [hx, if_false]; exact (RenyiLe.zero_left b _).mono hM
  refine h'.congr (fun f => ?_) (Eqv.refl _)
  simp only [E_bind]; exact E_congr_supp fun x hx => by simp [hx]
theorem renyi_pot {Q A α σ : Type} {b : Nat} (c : Q → Nat) (Φ : σ → Nat → Rat) (hΦ : ∀ s n, 1 ≤ Φ s n) {stP stQ : Step σ Q A}
    (h : ∀ s q n, c q ≤ n → ∃ r M, 0 ≤ M ∧ RenyiLe b (stP s q) (stQ s q) r ∧ r * M ≤ Φ s n ∧
      ∀ x, (stP s q).Supp x → Φ x.2 (n - c q) ≤ M)
    (T : Prog Q A α) (n : Nat) (hT : Budget c T n) (s : σ) : RenyiLe b (T.run stP s) (T.run stQ s) (Φ s n) := by
  induction T generalizing n s with
  | ret x => exact (RenyiLe.refl b _).mono (hΦ s n)
  | ask q k ih =>
    obtain ⟨r, M, hM, hr, hle, hx⟩ := h s q n hT.1
    exact (renyi_bind_supp hr hM fun x hs => (ih x.1 _ (hT.2 x.1) x.2).mono (hx x hs)).mono hle
  | coin d k ih => exact RenyiLe.mix_supp d (Rat.le_trans (by decide) (hΦ s n)) fun x hx => ih x n (hT x hx) s

theorem term_bound {a x e : Int} (h1 : -8 ≤ a) (h2 : a ≤ 8) (h3 : -e ≤ x) (h4 : x ≤ e) : -(8 * e) ≤ a * x ∧ a * x ≤ 8 * e := by
  have p1 := Int.mul_nonneg (show 0 ≤ 8 - a by omega) (show 0 ≤ e + x by omega)
  have p2 := Int.mul_nonneg (show 0 ≤ 8 + a by omega) (show 0 ≤ e - x by omega)
  have p3 := Int.mul_nonneg (show 0 ≤ 8 - a by omega) (show 0 ≤ e - x by omega)
  have p4 := Int.mul_nonneg (show 0 ≤ 8 + a by omega) (show 0 ≤ e + x by omega)
  constructor <;> grind

namespace Layer
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int} {sd tt : Nat → Nat}
theorem blind_le (hs : K.Short s) (V : Nat → Nat → Fin 256) (r : Nat) :
    (K.blindOf s V r).natAbs ≤ 8 * K.eta * K.d := by
  unfold blindOf
  obtain ⟨m, hm⟩ : ∃ m, m = K.d := ⟨_, rfl⟩
  rw [← hm]
  have hmd : m ≤ K.toLevel.d := by
    have : K.toLevel.d = K.toLevel.d1 + K.toLevel.d2 := rfl
    omega
  have h := sumTo_abs_le (n := m) (f := fun n => ((((V r n).val % 16 : Nat) : Int) - 8) * s n) (b := 8 * (K.eta : Int)) fun i hi => by
    have := (V r i).isLt
    have := hs i (by omega)
    exact term_bound (by omega) (by omega) this.1 this.2
  generalize sumTo m _ = x at h
  have e : ((8 * K.eta * m : Nat) : Int) = (m : Int) * (8 * (K.eta : Int)) := by
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm]; rfl
  omega
def isKg : Call → Prop | .key => True | .convert _ => True | _ => False
theorem stage_same {D : Laws} {σ : Flat Rec} {q : Call} (hq : ¬ isKg q) {x : Ans × Flat Rec} (h : (K.stepR sb A sd tt D σ q).Supp x) :
    x.2.stage = σ.stage := by
  cases q with
  | key => exact absurd trivial hq
  | convert V => exact absurd trivial hq
  | hash y => obtain ⟨_, _, rfl⟩ := supp_map h; rfl
  | sample row f xa void =>
    simp only [stepR] at h
    split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := supp_map h; rfl
      · rw [supp_pure h]
    · rw [supp_pure h]
  | opn i a μ wa =>
    simp only [stepR] at h
    split at h
    · split at h
      · obtain ⟨w, hw, _⟩ := h; cases hw
      · rw [supp_pure h]; rfl
    · rw [supp_pure h]
  | test i a c =>
    simp only [stepR] at h
    split at h
    · rw [supp_pure h]; split <;> rfl
    · rw [supp_pure h]
  | release i a =>
    simp only [stepR] at h
    split at h
    · rw [supp_pure h]; split <;> rfl
    · rw [supp_pure h]
theorem close_step {D : Laws} {smp} {δ : Rat} (hδ : 0 ≤ δ)
    (h : ∀ R ∈ K.rows, ∀ f, 1 ≤ f → f ≤ 63 → ∀ xa void, Close δ (D.smp R f xa void) (smp R f xa void)) (σ : Flat Rec) (q : Call) :
    Close ((q.isSample : Rat) * δ) (K.stepR sb A sd tt D σ q) (K.stepR sb A sd tt ⟨D.key, D.conv, smp⟩ σ q) := by
  have z : ∀ P : Dist (Ans × Flat Rec), Close (((0 : Nat) : Rat) * δ) P P := fun P => (Close.refl P).mono (by simp)
  cases q with
  | sample row f xa void =>
    have e : ((Call.isSample (.sample row f xa void) : Nat) : Rat) * δ = δ := by simp [Call.isSample]
    rw [e]
    simp only [stepR]
    split
    · rename_i R hR
      split
      · rename_i hf
        exact (h R (List.mem_of_getElem? hR) f hf.1 hf.2 xa void).kernel _
      · exact (Close.refl _).mono hδ
    · exact (Close.refl _).mono hδ
  | hash x => exact z _
  | key => exact z _
  | convert V => exact z _
  | opn i a μ wa => exact z _
  | test i a c => exact z _
  | release i a => exact z _
theorem close_run {D : Laws} {smp} {δ : Rat} (hδ : 0 ≤ δ)
    (h : ∀ R ∈ K.rows, ∀ f, 1 ≤ f → f ≤ 63 → ∀ xa void, Close δ (D.smp R f xa void) (smp R f xa void))
    {T : Prog Call Ans Sol} {Q : Nat} (hT : Budget Call.isSample T Q) (σ : Flat Rec) :
    Close ((Q : Rat) * δ) (T.run (K.stepR sb A sd tt D) σ) (T.run (K.stepR sb A sd tt ⟨D.key, D.conv, smp⟩) σ) := by
  refine compose_close Call.isSample Call.isSample (fun _ n _ => (n : Rat) * δ) (fun _ n _ => Rat.mul_nonneg Rat.natCast_nonneg hδ)
    (fun σ q n m h1 _ => ⟨_, close_step hδ h σ q, Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h1) hδ, fun _ _ => ?_⟩) T Q Q hT hT σ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [Nat.add_sub_cancel_left, Rat.natCast_add, Rat.add_mul]
  exact Rat.le_refl
def pot (R₁ R₂ ρ : Rat) (σ : Flat Rec) (n : Nat) : Rat := (if σ.stage = 0 then R₁ else 1) * (if σ.stage ≤ 1 then R₂ else 1) * ρ ^ n
theorem one_le_mul' {a b : Rat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have := mul_le_mul' ha hb (by decide) (by decide)
  rwa [Rat.one_mul] at this
theorem one_le_pot {R₁ R₂ ρ : Rat} (h1 : 1 ≤ R₁) (h2 : 1 ≤ R₂) (h3 : 1 ≤ ρ) (σ : Flat Rec) (n : Nat) : 1 ≤ pot R₁ R₂ ρ σ n := by
  refine one_le_mul' (one_le_mul' ?_ ?_) (one_le_pow h3 n) <;> split <;> first | assumption | exact Rat.le_refl
theorem pot_congr {R₁ R₂ ρ : Rat} {σ σ' : Flat Rec} (h : σ'.stage = σ.stage) (n : Nat) : pot R₁ R₂ ρ σ' n = pot R₁ R₂ ρ σ n := by
  unfold pot; rw [h]
theorem sample_step {D D' : Laws} {b : Nat} {ρ : Rat} (h3 : 1 ≤ ρ)
    (h : ∀ R ∈ K.rows, ∀ f, 1 ≤ f → f ≤ 63 → ∀ xa void, RenyiLe b (D.smp R f xa void) (D'.smp R f xa void) ρ) (σ : Flat Rec) (row f xa void) :
    RenyiLe b (K.stepR sb A sd tt D σ (.sample row f xa void)) (K.stepR sb A sd tt D' σ (.sample row f xa void)) ρ := by
  simp only [stepR]
  split
  · rename_i R hR
    split
    · rename_i hf
      exact (h R (List.mem_of_getElem? hR) f hf.1 hf.2 xa void).map _
    · exact (RenyiLe.refl b _).mono h3
  · exact (RenyiLe.refl b _).mono h3
theorem renyi_run {D D' : Laws} {b : Nat} {R₁ R₂ ρ : Rat} (h1 : 1 ≤ R₁) (h2 : 1 ≤ R₂) (h3 : 1 ≤ ρ) (hk : RenyiLe b D.key D'.key R₁)
    (hc : ∀ V, RenyiLe b (D.conv V) (D'.conv V) R₂)
    (h : ∀ R ∈ K.rows, ∀ f, 1 ≤ f → f ≤ 63 → ∀ xa void, RenyiLe b (D.smp R f xa void) (D'.smp R f xa void) ρ)
    {T : Prog Call Ans Sol} {Q : Nat} (hT : Budget Call.isSample T Q) (σ : Flat Rec) :
    RenyiLe b (T.run (K.stepR sb A sd tt D) σ) (T.run (K.stepR sb A sd tt D') σ) (pot R₁ R₂ ρ σ Q) := by
  have p0 : ∀ σ n, 0 ≤ pot R₁ R₂ ρ σ n := fun σ n => Rat.le_trans (by decide) (one_le_pot h1 h2 h3 σ n)
  refine renyi_pot Call.isSample (pot R₁ R₂ ρ) (one_le_pot h1 h2 h3) (fun σ q n hn => ?_) T Q hT σ
  have plain : ∀ q, ¬ isKg q → q.isSample = 0 → K.stepR sb A sd tt D σ q = K.stepR sb A sd tt D' σ q →
      ∃ r M, 0 ≤ M ∧ RenyiLe b (K.stepR sb A sd tt D σ q) (K.stepR sb A sd tt D' σ q) r ∧ r * M ≤ pot R₁ R₂ ρ σ n ∧
        ∀ x, (K.stepR sb A sd tt D σ q).Supp x → pot R₁ R₂ ρ x.2 (n - q.isSample) ≤ M := fun q a c e =>
    ⟨1, _, p0 σ n, e ▸ RenyiLe.refl b _, le_of_eq' (Rat.one_mul _), fun x hx => by
      rw [c, Nat.sub_zero, pot_congr (stage_same a hx)]; exact Rat.le_refl⟩
  cases q with
  | hash x => exact plain _ id rfl rfl
  | opn i a μ wa => exact plain _ id rfl rfl
  | test i a c => exact plain _ id rfl rfl
  | release i a => exact plain _ id rfl rfl
  | sample row f xa void =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hn)
    refine ⟨ρ, _, p0 σ k, sample_step h3 h σ row f xa void, le_of_eq' ?_, fun x hx => ?_⟩
    · unfold pot; rw [Nat.add_comm, Rat.pow_succ]; grind
    · rw [pot_congr (stage_same (q := .sample row f xa void) id hx), show Call.isSample (.sample row f xa void) = 1 from rfl,
        Nat.add_sub_cancel_left]
      exact Rat.le_refl
  | key =>
    simp only [stepR]
    by_cases e : σ.stage = 0
    · simp only [e, if_true]
      refine ⟨R₁, _, p0 { σ with stage := 1 } n, hk.map _, le_of_eq' ?_, fun x hx => ?_⟩
      · simp only [pot, e]; grind
      · obtain ⟨_, _, rfl⟩ := supp_map hx; exact Rat.le_refl
    · simp only [e, if_false]
      exact ⟨1, _, p0 σ n, RenyiLe.refl b _, le_of_eq' (Rat.one_mul _), fun x hx => by rw [supp_pure hx]; exact Rat.le_refl⟩
  | convert V =>
    simp only [stepR]
    by_cases e : σ.stage = 1
    · simp only [e, if_true]
      refine ⟨R₂, _, p0 { σ with stage := 2 } n, (hc V).map _, le_of_eq' ?_, fun x hx => ?_⟩
      · simp only [pot, e]; grind
      · obtain ⟨_, _, rfl⟩ := supp_map hx; exact Rat.le_refl
    · simp only [e, if_false]
      exact ⟨1, _, p0 σ n, RenyiLe.refl b _, le_of_eq' (Rat.one_mul _), fun x hx => by rw [supp_pure hx]; exact Rat.le_refl⟩
end Layer
end Lighter
