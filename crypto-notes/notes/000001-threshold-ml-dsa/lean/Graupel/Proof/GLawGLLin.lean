import Graupel.Proof.Rejection.AdTameUpd
import Graupel.Proof.Rejection.LSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU Tame Unt RejC uD isRej isAcc)
open Mldsa.LawG.Ad.TameP Mldsa.LawG.Ad.MgP Mldsa.LawG.Ad.Upd

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {U : Type} {Y : Layout ι J}

namespace LinP

noncomputable def wf (W : J → U → (ι → ℝ) → ℝ) (y : ι → ℝ) (o : Option (U × Bool)) (j : J) : ℝ :=
  match o with
  | some (a, false) => W j a y
  | _ => 1

lemma WD_eq (W : J → U → (ι → ℝ) → ℝ) (d : Dst J U) (y : ι → ℝ) :
    WD W d y = ∏ j, wf W y (d j) j := rfl

lemma WD_rej (W : J → U → (ι → ℝ) → ℝ) (d : Dst J U) (j : J) (hd : d j = none) (a : U)
    (y : ι → ℝ) : WD W (Function.update d j (some (a, false))) y = WD W d y * W j a y := by
  rw [WD_eq, WD_eq, prod_upd (wf W y) d j hd rfl]; rfl

lemma WD_acc (W : J → U → (ι → ℝ) → ℝ) (d : Dst J U) (j : J) (hd : d j = none) (a : U)
    (y : ι → ℝ) : WD W (Function.update d j (some (a, true))) y = WD W d y := by
  rw [WD_eq, WD_eq, prod_upd (wf W y) d j hd rfl]; simp [wf]

lemma WD_init (W : J → U → (ι → ℝ) → ℝ) (y : ι → ℝ) : WD W (init ι J U).1 y = 1 := by
  rw [WD_eq]; simp [init, wf]

lemma tame_wf {W : J → U → (ι → ℝ) → ℝ} (hW : ∀ j b, Tame (W j b)) (o : Option (U × Bool)) (j : J) :
    Tame fun y => wf W y o j := by
  match o with
  | none => exact Tame.const 1
  | some (a, false) => exact hW j a
  | some (a, true) => exact Tame.const 1

lemma dep_wf {W : J → U → (ι → ℝ) → ℝ} (hW : ∀ j b, Reads (Y.I j) (W j b)) (o : Option (U × Bool))
    (j : J) : Reads (Y.I j) fun y => wf W y o j := by
  match o with
  | none => exact fun _ _ _ => rfl
  | some (a, false) => exact hW j a
  | some (a, true) => exact fun _ _ _ => rfl

lemma tame_WD {W : J → U → (ι → ℝ) → ℝ} (hW : ∀ j b, Tame (W j b)) (d : Dst J U) : Tame (WD W d) :=
  Tame.prod univ fun j _ => tame_wf hW (d j) j

lemma dep_WD {W : J → U → (ι → ℝ) → ℝ} (hW : ∀ j b, Reads (Y.I j) (W j b)) (d : Dst J U) :
    Reads (RejC Y d) (WD W d) := by
  intro y y' hy
  rw [WD_eq, WD_eq]
  refine prod_congr rfl fun j _ => ?_
  rcases h : d j with _ | ⟨a, _ | _⟩
  · rfl
  · simp only [wf]
    exact hW j a y y' fun i hi => hy i (by rw [mem_rejC]; exact ⟨j, by simp [h, isRej], hi⟩)
  · rfl

variable {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ}

lemma tame_TP (hF : Fam ρ B W) (d : Dst J U) {G : (ι → ℝ) → ℝ} (hG : Tame G) : Tame (TP ρ B W d G) :=
  ((tame_WD hF.tame d).mul (hG.comp_sub _)).mgT _

lemma tame_PP (hF : Fam ρ B W) (d : Dst J U) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    Tame fun y => PP ρ B W G (d, y) := (tame_TP hF d hG).mgT (Unt Y d)

lemma tame_NP (hF : Fam ρ B W) (q : ℕ) (d : Dst J U) {G : (ι → ℝ) → ℝ} (hG : Tame G) :
    Tame fun y => NP ρ B W q G (d, y) := ((tame_TP hF d hG).pow (2 * q)).mgT (Unt Y d)

lemma TP_acc (hF : Fam ρ B W) (d : Dst J U) (j : J) (hd : d j = none) (a : U) (G : (ι → ℝ) → ℝ)
    (w : ι → ℝ) : TP ρ B W (Function.update d j (some (a, true))) G w = TP ρ B W d G (w - B.vt ρ j a) := by
  unfold TP
  rw [rejC_acc d j hd a, uD_acc ρ B d j hd a]
  unfold LawG.mg
  congr 1; funext z
  beta_reduce
  have hv : ∀ i ∈ RejC Y d, B.vt ρ j a i = 0 := fun i hi =>
    vt_supp B ρ j a fun hij => not_mem_rejC hd hij hi
  rw [merge_sub_of_zero hv, WD_acc W d j hd a]
  have e : merge (RejC Y d) w z - B.vt ρ j a - uD ρ B d = merge (RejC Y d) w z - (uD ρ B d + B.vt ρ j a) := by
    abel
  rw [e, dep_WD hF.dep d (merge (RejC Y d) w z - B.vt ρ j a) (merge (RejC Y d) w z) fun i hi => by
    simp [hv i hi]]

lemma TP_rej (hF : Fam ρ B W) (d : Dst J U) (j : J) (hd : d j = none) (a : U) {G : (ι → ℝ) → ℝ}
    (hG : Tame G) : TP ρ B W (Function.update d j (some (a, false))) G =
      LawG.mg (Y.I j) (fun z => W j a z * TP ρ B W d G z) := by
  have hdep : Reads (RejC Y d)ᶜ (W j a) :=
    dep_mono (fun i hi => by simpa using fun h => not_mem_rejC hd hi h) (hF.dep j a)
  have e1 : (fun z => W j a z * TP ρ B W d G z) =
      LawG.mg (RejC Y d) (fun z => W j a z * (WD W d z * G (z - uD ρ B d))) := by
    funext z; unfold TP; rw [mg_mul_left hdep]
  rw [e1, mg_mg _ _ ((hF.tame j a).mul ((tame_WD hF.tame d).mul (hG.comp_sub _)))]
  unfold TP
  rw [rejC_rej d j hd a, uD_rej ρ B d j hd a]
  congr 1; funext z
  rw [WD_rej W d j hd a]; ring

lemma TP_init (G : (ι → ℝ) → ℝ) : TP ρ B W (init ι J U).1 G = G := by
  have h0 : RejC Y (init ι J U).1 = ∅ := by
    ext i; simp [mem_rejC, init, isRej_none]
  unfold TP; rw [h0, mg_empty, uD_init]
  funext z; rw [WD_init]; simp

lemma EWd_eq (hF : Fam ρ B W) (d : Dst J U) : EWd W d = ∏ j, ∫ y, wf W y (d j) j ∂(gaussian ι) := by
  unfold EWd
  exact (indep_prod Y.disj (fun j => (tame_wf hF.tame (d j) j).meas) (fun j => dep_wf hF.dep (d j) j)
    (fun j => (tame_wf hF.tame (d j) j).integrable) univ).2

lemma EWd_init (W : J → U → (ι → ℝ) → ℝ) : EWd W (init ι J U).1 = 1 := by
  unfold EWd; simp [WD_init]

lemma EWd_acc (W : J → U → (ι → ℝ) → ℝ) (s : St ι J U) (j : J) (hd : s.1 j = none) (a : U)
    (z : ι → ℝ) : EWd W (accU Y s j a z).1 = EWd W s.1 := by
  unfold EWd accU; simp only [WD_acc W s.1 j hd a]

lemma EWd_rej (hF : Fam ρ B W) (s : St ι J U) (j : J) (hd : s.1 j = none) (a : U) :
    EWd W (rejU s j a).1 = EWd W s.1 * ∫ y, W j a y ∂(gaussian ι) := by
  rw [EWd_eq hF, EWd_eq hF, rejU, prod_upd (fun o j => ∫ y, wf W y o j ∂(gaussian ι)) s.1 j hd (by simp [wf])]
  rfl

lemma abs_prod_sub_one (s : Finset J) (x : J → ℝ) :
    |∏ j ∈ s, x j - 1| ≤ ∏ j ∈ s, (1 + |x j - 1|) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    have hP : 0 ≤ ∏ j ∈ s, (1 + |x j - 1|) := prod_nonneg fun j _ => by positivity
    have e : x k * ∏ j ∈ s, x j - 1 = x k * (∏ j ∈ s, x j - 1) + (x k - 1) := by ring
    rw [e]
    have h1 : |x k| ≤ 1 + |x k - 1| := by
      have := abs_sub_abs_le_abs_sub (x k) 1; simp at this; linarith
    calc |x k * (∏ j ∈ s, x j - 1) + (x k - 1)| ≤ |x k| * |∏ j ∈ s, x j - 1| + |x k - 1| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 + |x k - 1|) * (∏ j ∈ s, (1 + |x j - 1|) - 1) + |x k - 1| := by
          gcongr
      _ = (1 + |x k - 1|) * ∏ j ∈ s, (1 + |x j - 1|) - 1 := by ring

lemma EWd_bound (hF : Fam ρ B W) {μ1 : ℝ} (hμ : 0 ≤ μ1) (hW : ∀ j b, |∫ y, W j b y ∂(gaussian ι) - 1| ≤ μ1)
    (d : Dst J U) : |EWd W d - 1| ≤ (1 + μ1) ^ Fintype.card J - 1 := by
  rw [EWd_eq hF]
  refine (abs_prod_sub_one univ _).trans ?_
  have hf : ∀ j, |∫ y, wf W y (d j) j ∂(gaussian ι) - 1| ≤ μ1 := fun j => by
    rcases h : d j with _ | ⟨b, _ | _⟩ <;> simp only [wf]
    · simpa using hμ
    · exact hW j b
    · simpa using hμ
  have : ∏ j, (1 + |∫ y, wf W y (d j) j ∂(gaussian ι) - 1|) ≤ ∏ _j : J, (1 + μ1) :=
    prod_le_prod₀ (fun j _ => by positivity) fun j _ => by linarith [hf j]
  simp only [prod_const, card_univ] at this
  linarith

lemma TP_one_add (hF : Fam ρ B W) (d : Dst J U) {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ)
    (hG : ∀ π ∈ T, Tame (G π)) (w : ι → ℝ) :
    TP ρ B W d (fun y => 1 + ∑ π ∈ T, G π y) w = EWd W d + ∑ π ∈ T, TP ρ B W d (G π) w := by
  unfold TP
  have hWD := tame_WD hF.tame d
  have e : (fun z => WD W d z * (1 + ∑ π ∈ T, G π (z - uD ρ B d))) =
      fun z => WD W d z + ∑ π ∈ T, WD W d z * G π (z - uD ρ B d) := by
    funext z; rw [mul_add, mul_one, mul_sum]
  rw [e, mg_add hWD (Tame.sum _ fun π hπ => hWD.mul ((hG π hπ).comp_sub _)),
    mg_sum _ (fun π hπ => hWD.mul ((hG π hπ).comp_sub _))]
  congr 1
  rw [mg_of_dep (dep_WD hF.dep d)]; rfl

lemma PP_one_add (hF : Fam ρ B W) {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ)
    (hG : ∀ π ∈ T, Tame (G π)) (s : St ι J U) :
    PP ρ B W (fun y => 1 + ∑ π ∈ T, G π y) s = EWd W s.1 + ∑ π ∈ T, PP ρ B W (G π) s := by
  unfold PP
  have e : TP ρ B W s.1 (fun y => 1 + ∑ π ∈ T, G π y) =
      fun w => EWd W s.1 + ∑ π ∈ T, TP ρ B W s.1 (G π) w := by
    funext w; exact TP_one_add hF s.1 T G hG w
  rw [e, mg_add (Tame.const _) (Tame.sum _ fun π hπ => tame_TP hF s.1 (hG π hπ)),
    mg_sum _ (fun π hπ => tame_TP hF s.1 (hG π hπ)), mg_const]

lemma pair_one_add (hF : Fam ρ B W) {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ)
    (hG : ∀ π ∈ T, Tame (G π)) (s : St ι J U) (j : J) (Φ : (ι → ℝ) → ℝ) (hs : s.1 j = none)
    (hΦ : Tame Φ) (hd : Reads (Y.I j) Φ) :
    LawG.mg (Unt Y s.1) (fun z => Φ z * TP ρ B W s.1 (fun y => 1 + ∑ π ∈ T, G π y) z) s.2 =
      EWd W s.1 * ∫ y, Φ y ∂(gaussian ι) +
        ∑ π ∈ T, LawG.mg (Unt Y s.1) (fun z => Φ z * TP ρ B W s.1 (G π) z) s.2 := by
  have e : (fun z => Φ z * TP ρ B W s.1 (fun y => 1 + ∑ π ∈ T, G π y) z) =
      fun z => EWd W s.1 * Φ z + ∑ π ∈ T, Φ z * TP ρ B W s.1 (G π) z := by
    funext z; rw [TP_one_add hF s.1 T G hG z, mul_add, mul_sum, mul_comm]
  rw [e, mg_add (hΦ.const_mul _) (Tame.sum _ fun π hπ => hΦ.mul (tame_TP hF s.1 (hG π hπ))),
    mg_sum _ (fun π hπ => hΦ.mul (tame_TP hF s.1 (hG π hπ))), mg_const_mul,
    mg_of_dep (dep_mono (I_sub_unt hs) hd)]

end LinP

open Mldsa.LawG.Lb.LinP in
theorem specLin (ι J U : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    SpecLin ι J U := by
  intro Y ρ B W hF
  refine ⟨fun T G hG s => ⟨PP_one_add hF T G hG s, fun j Φ hs hΦ hd => pair_one_add hF T G hG s j Φ hs hΦ hd⟩,
    fun G hG d => (tame_PP hF d hG).meas, EWd_init W,
    fun s j b hs => ⟨fun z => EWd_acc W s j hs b z, EWd_rej hF s j hs b⟩,
    fun μ1 hμ hW d => EWd_bound hF hμ hW d⟩

end Mldsa.LawG.Lb
