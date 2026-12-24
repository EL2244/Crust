import MoulinUnaided.Carries.Proof.Honest.CtlCoreLane
import MoulinUnaided.Carries.Proof.Honest.CtlNeed
import MoulinUnaided.Carries.Proof.Honest.CtlShapeLost
import MoulinUnaided.Carries.Proof.Honest.CtlView
import MoulinUnaided.Proof.EngineWitness.CtlJoin
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal

section
variable {G : Setup} {B D : Scene G}
theorem Plot.total_ofC (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) {κ δ : Fin 192 → O}
    (hc : let B := X.s8C j τ k D; ∀ p ∈ B.pairs, ∀ x, τ.slots B j p x =
      B.L.exact (fun y => cell (B.phase τ.x y.1) y.2) (.inr (p, x)) + cell (κ p) x)
    (hmove : X.move = Sum.elim (fun _ => 0) fun y => cell (δ y.1) y.2 - cell (κ y.1) y.2) (v : Var) (hv : InRun D.L v) :
    X.totalC j τ k D v = D.L.exact (fun y => cell (D.phase τ.x y.1) y.2) v +
      Sum.elim (fun _ => 0) (fun y => cell (δ y.1) y.2) v := by
  have h := (X.staticC j τ k D).2.2.2.2.2
  unfold Plot.totalC
  rw [hmove]
  rcases v with y | ⟨p, x⟩
  · rw [exact_inl, Pi.add_apply, Sum.elim_inl, Sum.elim_inl, Sum.elim_inl]
  · have hc := hc p (h.pairs ▸ mem_filter.2 ⟨mem_univ _, hv⟩) x
    rw [← X.cells_eqC j τ k D, phase_congr h.1, h.2.2] at hc
    rw [Pi.add_apply, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, hc, add_assoc, add_sub_cancel]
attribute [local irreducible] laneOf forged Form.on in
theorem Plot.lanesC (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) (hH : Lone D)
    (hL : D.L.Fits D.t) (l8 : B.lane = laneOf D k.2.1 (X.ranC j τ k D).2.2) (L8 : B.L = D.L) (l : Fin 3) :
    (B.lane l).2 - (B.lane l).1.2 = (B.lane l).1.on (X.totalC j τ k D) + k.2.1.2 l (.inr 0) * X.ε ∧
      ∀ v, (B.lane l).1.1 v ≠ 0 → InRun B.L v := by
  have e : X.ranC j τ k D = forged (fun f => f.on (X.totalC j τ k D) + f.2) X.ε (prog D) ⟨0, 0, []⟩ := rfl
  rw [e] at l8
  rw [L8]
  exact lane_eq_forged hH hL (X.totalC j τ k D) k.2.1 l (congrFun l8 l)
end
structure GivenC : Prop where
  (own : OwnRC) (nulls : Nulls) (ranged : RangedOf)
variable (hG : GivenC) {X : Plot four} (hX : X.Mild) {s : Crs four} (hs : s.Rings) {τ : Tape four}
  {k : Coins four} (hτ : τ.Ranged 0) (hgo : τ.GoesC (X.s6C 0 τ k (first s)) 0 (challenge k.2.2))
abbrev Plot.endC (X : Plot four) (τ : Tape four) (k : Coins four) (s : Crs four) : Scene four :=
  X.s8C 0 τ k (first s)
abbrev Plot.diffC (X : Plot four) (τ : Tape four) (k : Coins four) (s : Crs four) : Moulin.Engine.Field four → O :=
  X.changeC 0 τ k (first s)
section
include hG hX hs hτ hgo
theorem Plot.lastC : LastC (X.endC τ k s) 0 τ k.2.2 (X.diffC τ k s) :=
  ⟨four_ok, task_ok, (start_ok hs).2.2.1, hs, start_T s, by rw [show (X.endC τ k s).t.old = _ from first_old s]; simp,
    start_least s, hτ, (X.goes_iffC 0 τ k _).1 hgo, X.V_eqC 0 τ k _, fun i => (hX.zero _ _ _).2.2.1 i,
    fun r => (hX.zero _ _ _).2.1 r, fun p => (hX.zero _ _ _).2.2.2 p, fun r => hX.ka _ _ _ r⟩
theorem Plot.total_eqC {ω : Fin 1 → O} {κ δ : Fin 192 → O} (hΩ : ∀ r, (X.endC τ k s).Ω r = τ.os r + τ.w (.lk r) + ω r)
    (hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p ω) (κ p) ∧ size (κ p) ≤ 2 ^ 90)
    (hmove : X.move = Sum.elim (fun _ => 0) fun y => cell (δ y.1) y.2 - cell (κ y.1) y.2) (v : Var)
    (hv : InRun (lay (G := four)) v) :
    X.totalC 0 τ k (first s) v = truth s τ v + Sum.elim (fun _ => 0) (fun y => cell (δ y.1) y.2) v := by
  have h := (X.staticC 0 τ k (first s)).2.2.2.2.2
  refine X.total_ofC 0 τ k (fun p hp x => (Plot.lastC hG hX hs hτ hgo).cells hG.own hΩ (fun p hp => ?_) hp x) hmove v hv
  rw [h.quad]; exact hκ p (h.pairs ▸ hp)
theorem Plot.t20C {ω μ : Fin 1 → O} {κ δ : Fin 192 → O} (hΩ : ∀ r, (X.endC τ k s).Ω r = τ.os r + τ.w (.lk r) + ω r)
    (hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p ω) (κ p) ∧ size (κ p) ≤ 2 ^ 90)
    (hδ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p (ω - μ)) (δ p) ∧ size (δ p) ≤ 2 ^ 10)
    (hmove : X.move = Sum.elim (fun _ => 0) fun y => cell (δ y.1) y.2 - cell (κ y.1) y.2)
    (hcl : ∀ e : Fin 36, 12 ≤ e.val → co (X.diffC τ k s (.line (.cl e))) 0 ≡ co ((X.endC τ k s).Ξ e 0 0 0 μ) 0 +
      if (e.val - 12) % 8 = 0 then ((nth (fun l => k.2.1.2 l (.inr 0) * X.ε) ((e.val - 12) / 8)).val : ℤ) else 0 [ZMOD Q]) :
    (X.endC τ k s).E7 := by
  have h := (X.staticC 0 τ k (first s)).2.2.2.2.2
  refine (Plot.lastC hG hX hs hτ hgo).t20 hG.own (δ := δ) (tot := X.totalC 0 τ k (first s)) hΩ (fun p hp => ?_) hcl
    (fun v hv => ?_) (X.lanesC 0 τ k (first_lone s) (start_ok hs).2.2.1
      (X.fixedC 0 τ k (first s)).2.2.2.2.2 h.2.2)
  · rw [h.quad]; exact hδ p (h.pairs ▸ hp)
  · rw [h.truth, ← truth_eq]; exact Plot.total_eqC hG hX hs hτ hgo hΩ hκ hmove v (h.2.2 ▸ hv :)
theorem Plot.fineC {n : Test} (t14 : n = .e1 ∨ (X.endC τ k s).E1)
    (t16 : n = .e2 ∨ E2 2 (τ.pr (X.endC τ k s) + X.pr (X.s2C 0 τ k (first s))))
    (t18 : let D := X.endC τ k s; let γ := challenge k.2.2; (n = .binds ∨ D.Binds D.t.old D.T γ D.V (D.answer γ)) ∧
      (n = .claims ∨ ∀ c, D.err γ D.V (D.answer γ) (.cl c) = 0) ∧ (n = .ko ∨ ∀ r, size (D.answer γ (.lk r)) ≤
        27 * 2 ^ 45 * D.T ∧ size (D.err γ D.V (D.answer γ) (.ko r)) ≤ 27 * 2 ^ 45 * D.T))
    (t19 : n = .e6 ∨ (X.endC τ k s).E6 (τ.pr (X.endC τ k s) + X.pr (X.s2C 0 τ k (first s))))
    (t20 : n = .e7 ∨ (X.endC τ k s).E7) : X.FineC 0 τ k (first s) {n} := by
  obtain ⟨k1, k2, k3, k6, k8⟩ := X.shapesC 0 τ k (first s) ((Plot.lastC hG hX hs hτ hgo).shaped hG.own) fun f =>
    ⟨(hX.ring _ _ _ f).1, (hX.ring _ _ _ f).2 0⟩
  rw [← X.pr_eqC 0 τ k (first s)] at t16 t19
  rw [← start_T s] at t16
  exact ⟨k1, k2, k3, k6, k8, hgo, forged_some (first_lone s) _, t14.imp_left Eq.symm, t16.imp_left Eq.symm,
    t18.1.imp_left Eq.symm, t18.2.1.imp_left Eq.symm, t18.2.2.imp_left Eq.symm, t19.imp_left Eq.symm, t20.imp_left Eq.symm⟩
end
def Plot.LostC (X : Plot four) (τ : Tape four) (k : Coins four) (s : Crs four) : Prop :=
  let y := X.logC 0 τ (first s); ¬ (first s).Sound y.1 y.2.1 y.2.2 (X.keptC 0 τ k (first s))
include hX in
theorem Plot.lost_movedC {δ : Fin 192 → O} (h : ∀ v, InRun (lay (G := four)) v →
    X.totalC 0 τ k (first s) v = truth s τ v + Sum.elim (fun _ => 0) (fun y => cell (δ y.1) y.2) v)
    (ha : cell (δ 0) 0 + X.ε ≠ 0) : X.LostC τ k s :=
  not_sound_movedC X τ k (first_lone s) (fun B γ m => (hX.zero B γ m).2.2.1) (g := cell (δ 0) 0) (by
    rw [h (.inr (0, 0)) Nat.one_pos, truth_eq, Sum.elim_inr]) ha
theorem Plot.lost_longC (h : ∀ B m, X.ring B 0 m (.ka 0) = (2 ^ 27 : ℤ)) : X.LostC τ k s := not_sound_longC X τ k h
include hG hX hs in
theorem needed_atC {n : Test} {p : ℝ≥0∞} {A : Coins four → Prop} (hB : s.Binding)
    (hA : (p = 1 / 2 ∧ (∀ c, A c) ∧ long false s ≤ 1 / 8) ∨
      p = 1 / 2 ^ 33 ∧ (A = fun c => c.2.2.2 = fun _ => false) ∧ long false s ≤ 1 / 2 ^ 40)
    (h : ∀ τ k, τ.Ranged 0 → A k → τ.GoesC (X.s6C 0 τ k (first s)) 0 (challenge k.2.2) →
      X.FineC 0 τ k (first s) {n} ∧ X.LostC τ k s) : NeededC n p := by
  have fine τ c (hτ : τ.Ranged 0) (ha : A c) (hgo : τ.GoesC (X.s6C 0 τ c (first s)) 0 (challenge c.2.2)) :
      X.FineC 0 τ c (first s) {n} ∧ let kept := X.keptC 0 τ c (first s); let y := X.logC 0 τ (first s)
        ∃ r ∈ y.2.2, (first s).Reads 0 y.1 y.2.1 r ∧ ¬ (first s).Sound y.1 y.2.1 y.2.2 kept := by
    refine ⟨(h τ c hτ ha hgo).1, (0, 0), rfl, reads hG.nulls s (fun g => ?_) fun e => ?_, (h τ c hτ ha hgo).2⟩
    · exact sub_eq_zero.1 ((log_subC X τ _).trans ((hX.zero _ _ _).1 g))
    · have hl := X.log_eqC 0 τ c (first s) (.line (.ua 1 e)) rfl
      have hm := (((Plot.lastC hG hX hs hτ hgo).shaped hG.own) (.line (.ua 1 e))).2 1 (by decide) rfl
      rw [hl.1, X.V_eqC, hm, zero_add]
      exact (hX.ring _ _ _ _).2 1 rfl
  have lane τ c := X.lane_apartC 0 τ c (first s) hX.apart
  refine ⟨four, first s, 0, Mind four, X.hubC 0, X.start (first s), start_ok hs, hB, ?_⟩
  obtain ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ := hA
  · exact Plot.needsC hG.ranged (start_ok hs) (start_least s) (notMem_empty _) lane fine h1 h2
  · exact Plot.needs_plusC hG.ranged (start_ok hs) (start_least s) (notMem_empty _) lane fine h1 h2
include hG hX hs in
theorem needed_ofC {n : Test} (hB : s.Binding) (hl : long false s ≤ 1 / 8) (h : ∀ τ k, τ.Ranged 0 →
    τ.GoesC (X.s6C 0 τ k (first s)) 0 (challenge k.2.2) → X.FineC 0 τ k (first s) {n} ∧ X.LostC τ k s) : NeededC n (1 / 2) :=
  needed_atC hG hX hs (A := fun _ => True) hB (.inl ⟨rfl, fun _ => trivial, hl⟩) fun τ k hτ _ => h τ k hτ
end MoulinUnaided.Engine.Witness.Ctl
