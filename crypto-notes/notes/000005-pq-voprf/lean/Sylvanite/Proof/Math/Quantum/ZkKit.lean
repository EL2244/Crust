import Sylvanite.Proof.Math.Quantum.Resample
import Sylvanite.Proof.Math.Quantum.O2h
import Sylvanite.Proof.Math.Quantum.ZkDefs
import Sylvanite.Proof.Math.Nizk.RomZkGeneric
/-! General facts for the zero-knowledge proof. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Nizk
namespace Quantum
variable {B : Type} [Fintype B] {α β C S : Type}

theorem le_add_of_rt' {p p' d N : ℝ≥0∞} (h : rt p ≤ rt p' + d * rt N) (hp : p ≤ N) :
    p ≤ p' + 2 * d * N := by
  rw [← rt_sq p, ← rt_sq p', ← rt_sq N]
  have hp := rt_mono hp
  generalize rt p = a at *
  generalize rt p' = b at *
  generalize rt N = n at *
  rcases le_total a b with hab | hab
  · exact le_add_right (by gcongr)
  · calc a ^ 2 = a * a := sq a
      _ ≤ (b + d * n) * a := by gcongr
      _ = b * a + d * n * a := by ring
      _ ≤ b * (b + d * n) + d * n * n := by gcongr
      _ = b ^ 2 + b * (d * n) + d * n * n := by ring
      _ ≤ b ^ 2 + n * (d * n) + d * n * n := by gcongr; exact hab.trans hp
      _ = _ := by ring

theorem wp_le_add_nsq {m : KProg B α} (hm : Sub m) {f g : α → Vec B → ℝ≥0∞} {e : ℝ≥0∞} {ψ}
    (h : Always m (fun a φ => f a φ ≤ g a φ + e * nsq φ) ψ) :
    wp m f ψ ≤ wp m g ψ + e * nsq ψ := by
  refine (wp_mono_always (g := fun a φ => g a φ + e * nsq φ) h).trans ?_
  rw [wp_add, wp_const_mul]
  gcongr
  exact wp_nsq_le hm ψ

open Classical in
theorem ex_le_of_bad (p : PMF C) (bad : C → Prop) {f g : C → ℝ≥0∞} {δ ε N : ℝ≥0∞}
    (hb : Pr p bad ≤ δ) (hf : ∀ c, f c ≤ N) (h : ∀ c, ¬ bad c → f c ≤ g c + ε * N) :
    Ex p f ≤ Ex p g + (δ + ε) * N := by
  have : Ex p f ≤ Ex p fun c => g c + ((if bad c then 1 else 0) * N + ε * N) :=
    ex_mono _ fun c _ => by
      by_cases hc : bad c
      · simp only [hc, if_true, one_mul]
        exact (hf c).trans (le_add_left le_self_add)
      · simpa [hc] using h c hc
  refine this.trans ?_
  rw [ex_add, ex_add, ex_mul_const, ex_const, ← pr_eq_ex, add_mul]
  gcongr

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q}

theorem eff_cval (c : Game R M α) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (L : Log Q R) :
    Eff (cval c g L) :=
  Eff.wp (Sub.sim co_sub c L) (Eff.out fun o => hg o.1)

theorem cval_bind' (m : Game R M α) (D : α → Game R M β) (g L ψ) :
    cval (m >>= D) g L ψ = wp (m.sim co L) (fun o => cval (D o.1) g o.2) ψ := by
  rw [cval, Comp.sim_bind, wp_bind]; rfl

theorem sim_progAll (E L : Log Q R) :
    (inGame (M := M) (progAll E)).sim co L = pure ((), E ++ L) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [inGame, progAll, Comp.subst_bind, Comp.sim_bind] at ih ⊢
    rw [ih]; rfl

theorem sim_progAll_map (a : α) (E L : Log Q R) :
    (inGame (M := M) ((fun _ => a) <$> progAll E)).sim co L = pure (a, E ++ L) := by
  have := sim_progAll (M := M) E L
  simp only [inGame, Comp.subst_map, Comp.sim_map] at this ⊢
  rw [this]; rfl

theorem run_progAll (E L : Log Q R) : (progAll E).run roP L = PMF.pure ((), E ++ L) := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [progAll, ih, progP, roP]

theorem cost_progAll (E : Log Q R) : (progAll E).QBound E.length := by
  induction E with
  | nil => exact .pure _ _
  | cons e E ih => exact ih.bind fun _ => Comp.Cost.ask _

/-- Fresh answers in distinct slots are a tape. -/
theorem fresh_tape {slot : Q → S} {A A' : Set S} {T : Type} [Fintype T] [Nonempty T]
    (tl : TapeLaw R slot A T) {c : Comp Q R α} (hc : Comp.Slots slot c A') (hA : A' ⊆ A) :
    fresh c = (U T).map fun t => c.trace (tl.ans t) := by
  induction hc with
  | pure a B => exact (PMF.map_const _ _).symm
  | query q k B hq hk ih =>
    have h := hA hq
    have key : ∀ t r, (Comp.query q k).trace (tl.ans (tl.upd t q r)) =
        (((k r).trace (tl.ans t)).1, ((k r).trace (tl.ans t)).2 ++ [⟨q, r⟩]) := fun t r => by
      simp only [Comp.trace, tl.ans_same t q r h]
      rw [(hk r).trace_congr fun q' hq' => tl.ans_other t q r q' hq'.2]
    rw [← tl.resample q h, fresh]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, key]
    refine congrArg _ (funext fun r => ?_)
    rw [ih r fun s hs => hA hs.1, PMF.map_comp]; rfl

/-- Resampling for a program that first draws its coins, in probability. -/
theorem resample_slots (μ : PMF C) (p : C → Comp Q R α) {slot : Q → S} {A : Set S}
    (hs : ∀ c, Comp.Slots slot (p c) A) {n t : ℕ} (hn : ∀ c, (p c).QBound n) {pr : ℝ≥0∞}
    (hpr : ∀ x, Pr (μ.bind fun c => fresh (p c)) (fun o => o.2.get x ≠ none) ≤ pr)
    {L : Log Q R} {ψ : Vec (Bas R M)} (hψ : Supp all t L ψ)
    {f : α × Log Q R → Vec (Bas R M) → ℝ≥0∞} (hf : ∀ o, Eff (f o)) :
    let a := Ex μ fun c => wp (readK (p c) L) f ψ
    let b := Ex μ fun c => Ex (fresh (p c)) fun o => f (o.1, o.2 ++ L) ψ
    a ≤ b + 4 * rt (n * pr * t) * nsq ψ ∧ b ≤ a + 4 * rt (n * pr * t) * nsq ψ := by
  intro a b
  have hw : Within (.sample μ p) Set.univ :=
    .sample _ _ _ fun c _ => (within_of_slots (hs c)).mono (Set.subset_univ _)
  have h := dev_resample (M := M) (p := .sample μ p) (.sample _ _ _ hn) (rel := all) (pr := pr)
    (ρ := 0) (fun x => (hw.hits_eq x).trans_le (hpr x)) (fun x hx => absurd trivial hx)
    (hw.reps_eq_zero (Set.disjoint_empty _)).le L ψ
  have ea : wp (readK (.sample μ p) L) f ψ = a := rfl
  have eb : wp (progK (fresh (.sample μ p)) L) f ψ = b := by
    rw [progK, wp_map, wp_coin, fresh, ex_bind]
  have hd : 2 * rt (n * (pr * pot all L ψ + 0 * nsq ψ)) ≤ 2 * rt (n * pr * t) * rt (nsq ψ) := by
    rw [mul_assoc 2, ← rt_mul, zero_mul, add_zero, mul_assoc, mul_assoc]
    gcongr
    exact rt_mono (by gcongr; exact pot_le_of_supp hψ)
  have h1 := (h.1.mono hd) f hf
  have h2 := (h.2.mono hd) f hf
  rw [ea, eb] at h1 h2
  have ha : a ≤ nsq ψ := ex_le_of_le _ fun c _ =>
    (Eff.wp (Sub.sim (fun q L => co_sub (.inr (.ask q)) L) _ _) hf).le ψ
  have hb : b ≤ nsq ψ := ex_le_of_le _ fun c _ => ex_le_of_le _ fun o _ => (hf _).le ψ
  have e : (4 : ℝ≥0∞) * rt (n * pr * t) = 2 * (2 * rt (n * pr * t)) := by ring
  rw [e]
  exact ⟨le_add_of_rt' h1 ha, le_add_of_rt' h2 hb⟩

/-- One-way to hiding for a table that is hidden given the view `V c`. -/
theorem hide_view (μ : PMF C) (V : C → β) (Lh : C → Log Q R) {p : ℝ≥0∞}
    (hp : ∀ v x, Pr μ (fun c => V c = v ∧ (Lh c).get x ≠ none) ≤ p * Pr μ (fun c => V c = v))
    (D : β → Game R M α) {T : ℕ} (hD : ∀ v, (D v).Cost (wq all) T) (Lv : β → Log Q R)
    (g : α → ℝ≥0∞) (hg : ∀ a, g a ≤ 1) (ψ : Vec (Bas R M)) :
    rt (Ex μ fun c => cval (D (V c)) g (Lh c ++ Lv (V c)) ψ) ≤
      rt (Ex μ fun c => cval (D (V c)) g (Lv (V c)) ψ) + 2 * T * rt p * rt (nsq ψ) ∧
    rt (Ex μ fun c => cval (D (V c)) g (Lv (V c)) ψ) ≤
      rt (Ex μ fun c => cval (D (V c)) g (Lh c ++ Lv (V c)) ψ) + 2 * T * rt p * rt (nsq ψ) := by
  have H := hide_local_co (ν := μ.map fun c => (V c, Lh c)) (p := p) (rel := all)
    (fun x v => by simpa only [Privacy.Pr_map] using hp v x) (fun _ _ _ _ => trivial) hD
    (g := fun _ => g) (fun _ => hg) Lv ψ
  simpa only [ex_map] using H

end Quantum
end Sylvanite
