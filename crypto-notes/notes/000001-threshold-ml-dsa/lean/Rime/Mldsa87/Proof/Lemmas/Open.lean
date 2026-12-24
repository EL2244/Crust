import Rime.Mldsa87.Proof.Commitments.Base
import Rime.Mldsa87.Proof.Lemmas.Spec
import Rime.Mldsa87.Proof.ToolTv
import Rime.Proof.Figures.Bridge
open Common Rime.Lemmas.Hybrids
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Function
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply cellLaw mass openW)
open Rime.Lemmas.Hybrids (cond)
open Rime.Lemmas.GaussianHints (Within Flat)
open Rime.Lemmas.OneRound.Tok (unif mix mix_apply)
open Rime.Constants (bind_pair_apply map_inj_apply wP_apply eq_wP)
variable {α β Ω U D K : Type}

theorem mix_map (r : ℝ) (μ ν : PMF α) (f : α → β) : (mix r μ ν).map f = mix r (μ.map f) (ν.map f) := by
  simp only [mix, PMF.map_bind]; congr 1; funext b; cases b <;> rfl
def share (p : PMF α) (E : α → Prop) : ℝ≥0∞ := ∑' a, if E a then p a else 0
theorem share_le_one (p : PMF α) (E : α → Prop) : share p E ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => by split_ifs <;> simp).trans_eq p.tsum_coe
theorem le_share (p : PMF α) (E : α → Prop) (a : α) : (if E a then p a else 0) ≤ share p E :=
  ENNReal.le_tsum (f := fun a => if E a then p a else 0) a
theorem cond_apply [Inhabited α] {p : PMF α} {E : α → Prop} (h : share p E ≠ 0) (a : α) :
    Hybrids.cond p E a = (if E a then p a else 0) * (share p E)⁻¹ :=
  wP_apply h (ne_top_of_le_ne_top ENNReal.one_ne_top (share_le_one p E)) a
theorem option_ext {p q : PMF (Option α)} (h : ∀ a, p (some a) = q (some a)) : p = q := by
  have hp := (ENNReal.tsum_eq_add_tsum_ite (f := p) none).symm.trans p.tsum_coe
  have hq := (ENNReal.tsum_eq_add_tsum_ite (f := q) none).symm.trans q.tsum_coe
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hq.le)
  refine PMF.ext fun x => ?_
  cases x with
  | some a => exact h a
  | none =>
    refine (ENNReal.add_left_inj ht).1 (Eq.trans (congrArg _ ?_) (hp.trans hq.symm))
    exact tsum_congr fun x => by cases x <;> simp [h]
def fails (φ : ℝ) (c : PMF α) : PMF (Option α) := mix φ (PMF.pure none) (c.map some)
theorem fails_some {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (c : PMF α) (a : α) :
    fails φ c (some a) = ENNReal.ofReal (1 - φ) * c a := by
  rw [fails, mix_apply h0 h1, map_inj_apply (Option.some_injective _)]; simp
theorem fails_none {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (c : PMF α) : fails φ c none = ENNReal.ofReal φ := by
  rw [fails, mix_apply h0 h1, PMF.map_apply]; simp

theorem late_eq [Inhabited Ω] [Fintype U] [Nonempty U] (P : PMF Ω) (cell : Ω → U → D) (φ : ℝ) (d : D) :
    late P cell φ d = (Tok.unif U).bind fun u => (fails φ (Hybrids.cond P fun r => cell r u = d)).map (u, ·) := by
  unfold late fails
  refine congrArg _ (funext fun u => ?_)
  rw [mix_map, PMF.pure_map, PMF.map_comp]; rfl
theorem late_apply [Inhabited Ω] [Fintype U] [Nonempty U] (P : PMF Ω) (cell : Ω → U → D) (φ : ℝ) (d : D) (u : U)
    (o : Option Ω) : late P cell φ d (u, o) = Tok.unif U u * fails φ (Hybrids.cond P fun r => cell r u = d) o := by
  rw [late_eq, bind_pair_apply]

section many
variable [Fintype K]
theorem pi_pairs (p : K → PMF α) (q : K → α → PMF β) : (piPMF fun k => (p k).bind fun a => (q k a).map (a, ·)) =
    (piPMF p).bind fun a => (piPMF fun k => q k (a k)).map fun b k => (a k, b k) := by
  have z : Injective fun (w : (K → α) × (K → β)) k => (w.1 k, w.2 k) := fun w w' h =>
    Prod.ext (funext fun k => congrArg Prod.fst (congrFun h k)) (funext fun k => congrArg Prod.snd (congrFun h k))
  have e : ((piPMF p).bind fun a => (piPMF fun k => q k (a k)).map fun b k => (a k, b k)) =
      ((piPMF p).bind fun a => (piPMF fun k => q k (a k)).map (a, ·)).map fun w k => (w.1 k, w.2 k) := by
    rw [PMF.map_bind]; simp only [PMF.map_comp]; rfl
  refine PMF.ext fun f => ?_
  rw [e, show f = (fun (w : (K → α) × (K → β)) k => (w.1 k, w.2 k)) (fun k => (f k).1, fun k => (f k).2) from rfl,
    map_inj_apply z, bind_pair_apply]
  simp only [piPMF_apply, bind_pair_apply, Finset.prod_mul_distrib]
theorem pi_unif [DecidableEq K] [Fintype U] [Nonempty U] : (piPMF fun _ : K => Tok.unif U) = Tok.unif (K → U) := by
  refine PMF.ext fun f => ?_
  simp [piPMF_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]
theorem cond_pi [Inhabited Ω] (P : PMF Ω) (E : K → Ω → Prop) (h : ∀ k, share P (E k) ≠ 0) (F : (K → Ω) → Prop)
    (hF : ∀ r, F r ↔ ∀ k, E k (r k)) : Hybrids.cond (piPMF fun _ => P) F = piPMF fun k => Hybrids.cond P (E k) := by
  refine ((eq_wP (c := ∏ k, (share P (E k))⁻¹) fun r => ?_).1).symm
  simp only [piPMF_apply, cond_apply (h _), Finset.prod_mul_distrib]
  rw [mul_comm]
  refine congrArg _ ?_
  by_cases hr : F r
  · rw [if_pos hr]; exact Finset.prod_congr rfl fun k _ => if_pos ((hF r).1 hr k)
  · obtain ⟨k, hk⟩ := not_forall.1 ((hF r).not.1 hr)
    rw [if_neg hr]; exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
theorem pi_fails [Inhabited Ω] {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (c : K → PMF Ω) :
    ((piPMF fun k => fails φ (c k)).map fun b => if ∀ k, (b k).isSome then some fun k => (b k).getD default else none) =
      fails (1 - (1 - φ) ^ Fintype.card K) (piPMF c) := by
  have p0 : 0 ≤ (1 - φ) ^ Fintype.card K := pow_nonneg (by linarith) _
  have p1 : (1 - φ) ^ Fintype.card K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  refine option_ext fun r => ?_
  rw [fails_some (by linarith) (by linarith), PMF.map_apply, tsum_eq_single (fun k => some (r k))]
  · simp only [piPMF_apply, fails_some h0 h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      sub_sub_cancel, ENNReal.ofReal_pow (sub_nonneg.2 h1)]
    simp
  · intro b hb
    refine if_neg fun e => hb ?_
    split_ifs at e with hs
    funext k
    have := congrFun (Option.some.inj e) k
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hs k)
    rw [hx] at this ⊢
    exact congrArg some this.symm
theorem tv_pi (p q : K → PMF α) : Rime.tv (piPMF p) (piPMF q) ≤ ∑ k, Rime.tv (p k) (q k) := by
  let e := Fintype.equivFin K
  have z : Injective fun (f : Fin (Fintype.card K) → α) k => f (e k) := fun f g h =>
    funext fun i => by simpa using congrFun h (e.symm i)
  have h (p : K → PMF α) : piPMF p = (each _ fun i => p (e.symm i)).map fun f k => f (e k) := by
    refine PMF.ext fun f => ?_
    have hm := map_inj_apply z (each _ fun i => p (e.symm i)) fun i => f (e.symm i)
    simp only [Equiv.symm_apply_apply] at hm
    rw [hm, each_apply, piPMF_apply]
    exact (e.symm.prod_comp fun k => p k (f k)).symm
  rw [h p, h q]
  exact (Rime.tv_map _ _ _).trans ((Rime.tv_each _ _ _).trans_eq (e.symm.sum_comp fun k => Rime.tv (p k) (q k)))
end many

theorem stacked : Stacks := by
  intro Ω U D K _ _ _ _ _
  refine ⟨fun P cell φ d h0 h1 hpos => ?_, fun p q => (Rime.tv_map _ _ _).trans (tv_pi p q)⟩
  simp only [late_eq]
  rw [pi_pairs, pi_unif, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  have hs (k : K) : share P (fun r => cell r (u k) = d k) ≠ 0 := fun e => by
    obtain ⟨r, hr, hc⟩ := hpos k (u k)
    have := (le_share P (fun r => cell r (u k) = d k) r).trans e.le
    rw [if_pos hc] at this
    exact hr (le_antisymm this zero_le)
  rw [cond_pi P (fun k r => cell r (u k) = d k) hs _ fun r => funext_iff, ← pi_fails h0 h1, PMF.map_comp, PMF.map_comp]
  rfl
end Rime.Lemmas.OneRound.Lat
