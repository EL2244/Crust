import Model.QL.Defs
import Model.PF2.LowC
/-! The functionality served on a table of its own, beside H. -/
namespace E2E.QM.Lq
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog E2E.PF2 E2E.PF2.Lw
open Lighter (CallS AnsS)
attribute [local irreducible] unifT draws tab iid stS

abbrev Tb := Table Bytes Y
section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y)
noncomputable def stP (t : List Fq) : Step (S2 × Tb) (Bytes ⊕ CallS) (Y ⊕ AnsS) := wrap (privS H E ρ sd m y t) (lazy (univ Y))
noncomputable def stO (t : List Fq) : Step (WO × S2 × Tb) CallS AnsS := wrap (wrapO (cutA (E.xa ρ))) (stP H E ρ sd m y t)
theorem stP_inl (t : List Fq) (s : S2) (τ : Tb) (x : Bytes) (g) :
    (stP H E ρ sd m y t (s, τ) (.inl x)).E g = (lazy (univ Y) τ x).E fun r => g (.inl r.1, s, r.2) := by
  simp only [stP, wrap, privS, run, E_map, E_bind, E_pure]
theorem stP_inr (t : List Fq) (s : S2) (τ : Tb) (q : CallS) (g) :
    (stP H E ρ sd m y t (s, τ) (.inr q)).E g = (stS H E (E.xa ρ) sd m y t s q).E fun r => g (.inr r.1, r.2, τ) := by
  simp only [stP, wrap, privS, run, E_map, E_bind, E_pure]
theorem own_inl (t : List Fq) (s : S2) (τ : Tb) (x : Bytes) (g) :
    (wrap own (stS H E (E.xa ρ) sd m y t) (τ, s) (.inl x)).E g = (lazy (univ Y) τ x).E fun r => g (.inl r.1, r.2, s) := by
  simp only [wrap, own, run, E_map, E_bind, E_pure]
theorem own_inr (t : List Fq) (s : S2) (τ : Tb) (q : CallS) (g) :
    (wrap own (stS H E (E.xa ρ) sd m y t) (τ, s) (.inr q)).E g = (stS H E (E.xa ρ) sd m y t s q).E fun r => g (.inr r.1, τ, r.2) := by
  simp only [wrap, own, run, E_map, E_bind, E_pure]
/-- The two tables change their roles. -/
theorem swap {α : Type} (t : List Fq) (P : OP α) (τ : Tb) (s : S2) (G : α × Tb × S2 → Rat) :
    (P.run (wrap own (stS H E (E.xa ρ) sd m y t)) (τ, s)).E G = (P.run (stP H E ρ sd m y t) (s, τ)).E fun r => G (r.1, r.2.2, r.2.1) := by
  induction P generalizing τ s with
  | ret x => simp only [run, E_pure]
  | ask q k ih =>
    simp only [run, E_bind]
    cases q with
    | inl x => rw [own_inl, stP_inl]; exact E_congr _ fun r => ih _ _ _
    | inr q => rw [own_inr, stP_inr]; exact E_congr _ fun r => ih _ _ _
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ fun b => ih b τ s
theorem E_servedQ {α : Type} (t : List Fq) (s : WO × S2) (T : FS α) (τ : Tb) (G : (α × WO × S2) × Tb → Rat) :
    ((servedQ H E ρ sd m y t s T).run (lazy (univ Y)) τ).E G =
      (T.run (stO H E ρ sd m y t) (s.1, s.2, τ)).E fun r => G ((r.1, r.2.1, r.2.2.1), r.2.2.2) := by
  unfold servedQ
  rw [E_run_map]
  exact (E_run_via (privS H E ρ sd m y t) (lazy (univ Y)) (T.via (wrapO (cutA (E.xa ρ))) s.1) s.2 τ
    fun r => G ((r.1.1, r.1.2, r.2.1), r.2.2)).trans
    (E_run_via (wrapO (cutA (E.xa ρ))) (stP H E ρ sd m y t) T s.1 (s.2, τ) fun r => G ((r.1, r.2.1, r.2.2.1), r.2.2.2))
def earlyO : Bytes ⊕ CallS → Nat | .inl _ => 0 | .inr q => earlyS q
theorem stP_early (t t' : List Fq) (s : S2 × Tb) (q : Bytes ⊕ CallS) (h : earlyO q = 0) (g) :
    (stP H E ρ sd m y t s q).E g = (stP H E ρ sd m y t' s q).E g := by
  obtain ⟨s, τ⟩ := s
  cases q with
  | inl x => rw [stP_inl, stP_inl]
  | inr q => rw [stP_inr, stP_inr]; exact stS_early H E (E.xa ρ) sd m y t t' s q h _
theorem askF_early {α : Type} (q : CallS) (h : earlyS q = 0) (f : AnsS → α) : Budget earlyO (askF q fun a => .ret (f a)) 0 :=
  ⟨Nat.le_of_eq h, fun a => by cases a with | inl _ => exact budget_fail _ _ | inr _ => exact True.intro⟩
theorem stO_early (t t' : List Fq) (s : WO × S2 × Tb) (q : CallS) (h : earlyS q = 0) (g) :
    (stO H E ρ sd m y t s q).E g = (stO H E ρ sd m y t' s q).E g := by
  unfold stO wrap
  rw [E_map, E_map]
  refine same_run (c := earlyO) (stP_early H E ρ sd m y t t') ?_ _ _
  cases q with
  | base c =>
    cases c with
    | hash x =>
      simp only [wrapO]
      split
      · exact True.intro
      · exact ⟨Nat.le_refl _, fun a => by cases a with | inl _ => exact True.intro | inr _ => exact budget_fail _ _⟩
    | key => exact askF_early _ rfl fun a => (a, s.1)
    | convert V => exact askF_early _ rfl fun a => (a, s.1)
    | _ => cases h
  | _ => cases h
end

/-- The check of the functionality on the table τ. -/
noncomputable def chk (sb : Lighter.Ball) (A : Mat) (t : Lighter.Vq) (x : Lighter.Sol) (τ : Tb) : Rat :=
  ((KL.check 769537 sb A (fun i => t i + x.sh i) x).run (lazy (univ Y)) τ).E fun u => ind u.1
theorem chk_eq (sb : Lighter.Ball) (A : Mat) (t : Lighter.Vq) (x : Lighter.Sol) (τ : Tb) : chk sb A t x τ =
    (lazy (univ Y) τ (bytesOf x.μ ++ KL.enc x.w1)).E fun r => ind (decide (KL.Solves 769537 A (fun i => t i + x.sh i) (KL.chal sb r.1) x)) := by
  unfold chk Lighter.Level.check
  rw [E_run_map, PF.E_askH]
theorem chk_nonneg (sb A t x τ) : 0 ≤ chk sb A t x τ := E_nonneg _ fun _ => ind_nonneg _
theorem chk_le_one (sb A t x τ) : chk sb A t x τ ≤ 1 := E_le_const _ zero_le_one' fun _ _ => ind_le_one _
theorem chk_no (sb A t τ) (x : Lighter.Sol) (h : x.w1 0 = 16) : chk sb A t x τ ≤ 0 := by
  rw [chk_eq]
  refine E_le_const _ Rat.le_refl fun r _ => le_of_eq' ?_
  have s : ¬ Lighter.level87.Solves 769537 A (fun i => t i + x.sh i) (KL.chal sb r.1) x := fun s => by
    have := (s.1 0 (show 0 < 2048 by omega)).1
    rw [LF.m65, h] at this; omega
  exact (congrArg ind (decide_eq_false s)).trans ind_false

section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (y : Y) (n : Nat) (t : List Fq)
theorem fin_le (v : Lighter.Vq) (x : Lighter.Sol) (w : WO) (s : S2) (τ : Tb) :
    ((finO E.sib (cutA (E.xa ρ)) v x w).run (stP H E ρ sd m y t) (s, τ)).E (fun r => chk E.sib (cutA (E.xa ρ)) v r.1 r.2.1.2.2) ≤
      chk E.sib (cutA (E.xa ρ)) v x τ := by
  unfold finO
  dsimp only
  split
  · simp only [run, E_pure]
    exact Rat.le_trans (chk_no _ _ _ _ _ rfl) (chk_nonneg ..)
  · simp only [askO, run, E_bind]
    rw [stP_inl, chk_eq E.sib _ v x]
    refine E_mono _ fun r => ?_
    simp only [run, E_pure]
    by_cases c : KL.Solves 769537 (cutA (E.xa ρ)) (fun i => v i + x.sh i) (KL.chal E.sib r.1) x
    · rw [decide_eq_true c, ind_true]; exact chk_le_one ..
    · rw [if_neg c]; exact Rat.le_trans (chk_no _ _ _ _ _ rfl) (ind_nonneg _)
attribute [local irreducible] chk finO stP advW wrapO
/-- A win of outer is a solution on its own table. -/
theorem outer_le (A : Adv2) (s : S2) :
    ((outer E ρ t n A).run (stS H E (E.xa ρ) sd m y t) s).E (fun r => chk E.sib (cutA (E.xa ρ)) (vq (t.getD · 0)) r.1 r.2.2.2) ≤
      ((advW E ρ t n A).run (stO H E ρ sd m y t) ({}, s, [])).E fun r => chk E.sib (cutA (E.xa ρ)) (vq (t.getD · 0)) r.1 r.2.2.2 := by
  unfold outer
  rw [E_run_map]
  refine Rat.le_trans (le_of_eq' (E_run_via own (stS H E (E.xa ρ) sd m y t) _ [] s
    fun r => chk E.sib (cutA (E.xa ρ)) (vq (t.getD · 0)) r.1 r.2.2.2.2)) ?_
  rw [swap, E_run_bind]
  dsimp only
  refine Rat.le_trans (E_mono _ (g := fun r => chk E.sib (cutA (E.xa ρ)) (vq (t.getD · 0)) r.1.1 r.2.2) fun r =>
    fin_le H E ρ sd m y t _ r.1.1 r.1.2 r.2.1 r.2.2) (le_of_eq' ?_)
  exact E_run_via (wrapO (cutA (E.xa ρ))) (stP H E ρ sd m y t) (advW E ρ t n A) {} (s, [])
    fun r => chk E.sib (cutA (E.xa ρ)) (vq (t.getD · 0)) r.1 r.2.2.2
end
end E2E.QM.Lq
