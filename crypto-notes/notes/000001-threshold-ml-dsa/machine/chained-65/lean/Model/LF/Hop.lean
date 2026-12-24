import Model.LF.Ko
import Model.PF.Prod
import Model.Skel.FSMain
/-! The success against t + δ is at most the advantage against MLWE plus the success against SelfTargetMSIS. -/
namespace E2E.LF
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] unifT unifNat keyLaw matLaw xaLaw draws prodF

theorem getD_tab {α : Type} (n : Nat) (f : Nat → α) (z : α) {e : Nat} (h : e < n) : (tab n f).getD e z = f e := by
  simp [tab, List.getD, h]
theorem tab_ext {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) : tab n f = tab n g := by
  unfold tab; exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem tab_self {t : List Fq} {n : Nat} (h : t.length = n) : tab n (fun i => t.getD i 0) = t := by
  subst h
  refine List.ext_getElem (by simp [tab]) fun i h1 h2 => ?_
  simp [tab, List.getD, h2]
theorem flat_len {t : List Fq} (h : flatT.Supp t) : t.length = 1536 := by
  unfold flatT at h
  obtain ⟨v, _, e⟩ := supp_map h
  rw [e]; unfold tab; rw [List.length_map, List.length_range]
theorem nat_val (a : Fq) : (nat a.val : Fq) = a := Sig.ZP.ofNat_val a
theorem unif_shift (c : Fq) : Eqv (unifNat 8380417) ((unifNat 8380417).map fun x : Nat => ((nat x : Fq) + c).val) := fun g => by
  have a := PF.unifNat_Zp q fun y => g (y + c).val
  have b := PF.unifT_shift q c fun y => g y.val
  have d := PF.unifNat_Zp q fun y => g y.val
  rw [E_map]
  refine Eq.trans (E_congr_supp fun x hx => ?_) (d.trans (b.symm.trans a.symm))
  have := PF.unifNat_supp hx
  show g x = g (x % 8380417)
  rw [Nat.mod_eq_of_lt this]
theorem prodF_shift {J Ev : Type} [DecidableEq J] (k : J → Dist Ev) (e₀ : J → Ev) (u : List J) (f : J → Ev → Ev)
    (h : ∀ j ∈ u, Eqv (k j) ((k j).map (f j))) (G : (J → Ev) → Rat) :
    (prodF k e₀ u).E G = (prodF k e₀ u).E fun e => G fun j => if j ∈ u then f j (e j) else e₀ j := by
  rw [prodF_congr e₀ h G, prodF_base _ e₀ (fun j => f j (e₀ j)), prodF_map k f e₀ u]
/-- A uniform vector moves to a uniform vector. -/
theorem flat_shift (δ : List Fq) (G : List Fq → Rat) : flatT.E (fun t => G (addL t δ)) = flatT.E G := by
  unfold flatT draws
  rw [E_map, E_map]
  refine Eq.trans ?_ (prodF_shift _ _ _ (fun j (x : Nat) => ((nat x : Fq) + δ.getD j 0).val) (fun j _ => unif_shift (δ.getD j 0)) _).symm
  refine E_congr _ fun x => congrArg G (tab_ext fun e he => ?_)
  dsimp only
  rw [getD_tab _ _ _ he, if_pos (List.mem_range.2 he), nat_val]
theorem sub_add {t : List Fq} (h : t.length = 1536) (δ : List Fq) : subL (addL t δ) δ = t := by
  refine Eq.trans (tab_ext fun e he => ?_) (tab_self h)
  unfold addL
  rw [getD_tab _ _ _ he]; grind
theorem add_nil {t : List Fq} (h : t.length = 1536) : addL t [] = t := by
  refine Eq.trans (tab_ext fun e _ => ?_) (tab_self h)
  show t.getD e 0 + 0 = _
  grind
theorem E_fail {Q A α σ : Type} (st : Step σ Q A) (s : σ) (g : α × σ → Rat) : ((Prog.fail : Prog Q A α).run st s).E g = 0 := by
  simp [Prog.fail, run]
/-- After the call, g is not read, and δ stays. -/
theorem feed_some {α : Type} (g g' : List Fq → List Fq) (δ : List Fq) (T : Prog (Bytes ⊕ List Fq) (Y ⊕ List Fq) α) (τ : Table Bytes Y)
    (G : Option (List Fq) → α → Table Bytes Y → Rat) :
    ((T.via (feed g) (some δ)).run (lazy (univ Y)) τ).E (fun r => G r.1.2 r.1.1 r.2) =
      ((T.via (feed g') (some δ)).run (lazy (univ Y)) τ).E fun r => G (some δ) r.1.1 r.2 := by
  induction T generalizing τ with
  | ret x => simp only [via, run, E_pure]
  | ask x k ih =>
    cases x with
    | inl x => simp only [via, feed, Prog.bind, run, E_bind]; exact E_congr _ fun r => ih _ _
    | inr d => simp only [via, feed, Option.isSome_some, if_true, E_run_bind, E_fail]
  | coin d k ih => simp only [via, run, E_bind]; exact E_congr _ fun b => ih b τ
theorem flat_eq {α : Type} (T : Prog (Bytes ⊕ List Fq) (Y ⊕ List Fq) α) (τ : Table Bytes Y) (G : List Fq → α → Table Bytes Y → Rat) :
    flatT.E (fun t => ((T.via (feed fun _ => t) none).run (lazy (univ Y)) τ).E fun r => G (addL t (r.1.2.getD [])) r.1.1 r.2) =
    flatT.E fun t => ((T.via (feed (subL t)) none).run (lazy (univ Y)) τ).E fun r => G t r.1.1 r.2 := by
  induction T generalizing τ with
  | ret x =>
    simp only [via, run, E_pure]
    exact E_congr_supp fun t ht => by rw [Option.getD_none, add_nil (flat_len ht)]
  | ask x k ih =>
    cases x with
    | inl x =>
      simp only [via, feed, Prog.bind, run, E_bind]
      rw [E_comm, E_comm flatT]
      exact E_congr _ fun r => ih _ _
    | inr d =>
      simp only [via, feed, Option.isSome_none, Bool.false_eq_true, if_false, Prog.bind]
      refine Eq.trans ?_ (flat_shift d _)
      refine E_congr_supp fun t ht => ?_
      rw [sub_add (flat_len ht)]
      exact feed_some _ _ d (k (.inr t)) τ fun o x τ' => G (addL t (o.getD [])) x τ'
  | coin d k ih =>
    simp only [via, run, E_bind]
    rw [E_comm, E_comm flatT]
    exact E_congr _ fun b => ih b τ
theorem out_sys {α : Type} (T : Prog Bytes Y α) (p : α → Bool) :
    (T.out sysH).Pr p = (T.run (lazy (univ Y)) []).E fun r => ind (p r.1) := by
  simp only [Dist.Pr, Prog.out, sysH, E_map, E_bind, E_pure]
theorem dist_pr (B : Forger) (A : Mat) (t : List Fq) :
    (distOf B A t).Pr id = (unifT Sb).E fun sb => ((shifted B sb A t).out sysH).Pr id := by
  unfold distOf Dist.Pr; exact E_bind ..
theorem feed_bud (g : List Fq → List Fq) (s : Option (List Fq)) (x : Bytes ⊕ List Fq) : Budget (fun _ => 1) (feed g s x) (isH x) := by
  cases x with
  | inl x => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | inr d =>
    simp only [feed]; split
    · exact budget_fail _ _
    · trivial
theorem ar {a b : Rat} : a ≤ a - b + b := by grind
end E2E.LF
namespace E2E
open MM Fields Skel Skel.Dist Skel.Prog LF
attribute [local irreducible] unifT unifNat keyLaw matLaw xaLaw flatT
theorem hopKL (B : Forger) : succKL B ≤ hard B := by
  have a : succKL B = matLaw.E fun A => keyLaw.E fun s => (distOf B A (tOf A s)).Pr id := by
    unfold succKL
    rw [E_comm]
    refine E_congr _ fun A => ?_
    rw [E_comm]
    exact E_congr _ fun s => (dist_pr ..).symm
  have b : succSTM (solveOf B) = matLaw.E fun A => flatT.E fun t => (distOf B A t).Pr id := by
    unfold succSTM
    rw [E_comm]
    refine E_congr _ fun A => ?_
    refine Eq.trans ?_ ((E_comm ..).trans (E_congr _ fun t => (dist_pr ..).symm))
    refine E_congr _ fun sb => ?_
    have h := flat_eq (B sb A) [] fun t x τ => ((solCheck sb A t x).run (lazy (univ Y)) τ).E fun u => ind (id u.1)
    refine Eq.trans (E_congr _ fun t => ?_) (h.symm.trans (E_congr _ fun t => ?_))
    · rw [out_sys, E_run_bind]; unfold solveOf; rw [E_run_map]; rfl
    · rw [out_sys]; unfold shifted; rw [E_run_bind]
  unfold hard advMLWE
  rw [b, ← a]
  exact ar
theorem solveOf_budget (B : Forger) {n : Nat} (h : ∀ sb A, Prog.Budget isH (B sb A) n) (sb : Sb) (A : Mat) (t : List Fq) :
    Prog.Budget (fun _ => 1) (solveOf B sb A t) n := (Budget.via (feed_bud _) (h sb A) _).bind (m := 0) fun _ => trivial
theorem shifted_budget (B : Forger) {n : Nat} (h : ∀ sb A, Prog.Budget isH (B sb A) n) (sb : Sb) (A : Mat) (t : List Fq) :
    Prog.Budget (fun _ => 1) (shifted B sb A t) (n + 1) :=
  (Budget.via (feed_bud _) (h sb A) _).bind (m := 1) fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩
end E2E
