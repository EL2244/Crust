import MoulinUnaided.Proof.EngineWitness.CtlCoreLane
import MoulinUnaided.Proof.EngineWitness.CtlNeed
import MoulinUnaided.Proof.EngineWitness.CtlSet
import MoulinUnaided.Proof.EngineWitness.CtlShapeLost
import MoulinUnaided.Proof.EngineWitness.CtlView
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal

section
variable {G : Setup} {B D : Scene G}
theorem Static.pairs (h : Static B D) : B.pairs = D.pairs := by unfold Scene.pairs; rw [h.2.2]
theorem Static.quad (h : Static B D) : B.quad = D.quad := by unfold Scene.quad Scene.pair; rw [h.1, h.2.2]
theorem Plot.total_of (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) {κ δ : Fin 192 → O}
    (hc : let B := X.s8 j τ k D; ∀ p ∈ B.pairs, ∀ x, cellsOf B p x - cell (τ.hm B p) x =
      B.L.exact (fun y => cell (B.phase τ.x y.1) y.2) (.inr (p, x)) + cell (κ p) x)
    (hmove : X.move = Sum.elim (fun _ => 0) fun y => cell (δ y.1) y.2 - cell (κ y.1) y.2) (v : Var) (hv : InRun D.L v) :
    X.total j τ k D v = D.L.exact (fun y => cell (D.phase τ.x y.1) y.2) v +
      Sum.elim (fun _ => 0) (fun y => cell (δ y.1) y.2) v := by
  have h := (X.static j τ k D).2.2.2.2.2
  unfold Plot.total
  rw [hmove]
  rcases v with y | ⟨p, x⟩
  · rw [exact_inl, Pi.add_apply, Sum.elim_inl, Sum.elim_inl, Sum.elim_inl]
  · have hc := hc p (h.pairs ▸ mem_filter.2 ⟨mem_univ _, hv⟩) x
    rw [← X.cells_eq j τ k D, hm_congr τ h.2.1 h.2.2, phase_congr h.1, h.2.2] at hc
    rw [Pi.add_apply, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr, hc, add_assoc, add_sub_cancel]
theorem lane_move {y y' : Form × Fq} {L L' : Layout G} {tot : Var → Fq} {η : Fq} (e : y = y') (eL : L = L')
    (h : y'.2 - y'.1.2 = y'.1.on tot + η) (h' : ∀ v, y'.1.1 v ≠ 0 → InRun L' v) :
    y.2 - y.1.2 = y.1.on tot + η ∧ ∀ v, y.1.1 v ≠ 0 → InRun L v := by subst e eL; exact ⟨h, h'⟩
theorem gap_unfold (tot : Var → Fq) (y : Form × Fq) : Sound.gapOn tot y = y.2 - (y.1.on tot + y.1.2) := rfl
theorem ev_unfold (v : Var) (y : Form × Fq) : Sound.evAt v y = y.1.1 v := rfl
theorem lane_eq_forged {ε : Fq} (h : Lone D) (hL : D.L.Fits D.t) (tot : Var → Fq) (c : Coin2) (l : Fin 3) {y : Form × Fq}
    (hy : y = laneOf D c (forged (fun f => f.on tot + f.2) ε (prog D) ⟨0, 0, []⟩).2.2 l) :
    y.2 - y.1.2 = y.1.on tot + c.2 l (.inr 0) * ε ∧ ∀ v, y.1.1 v ≠ 0 → InRun D.L v := by
  have hin := forged_within (sh := fun f => f.on tot + f.2) (ε := ε) (p := prog D) (hL.within _ _) ⟨0, 0, []⟩
  have e := forged_seen (sh := fun f => f.on tot + f.2) (ε := ε) h ⟨0, 0, []⟩
  generalize one (.inr (0, 0)) = f at e
  refine ⟨?_, fun v hv => by_contra fun hn => hv ?_⟩
  · have := map_laneOf h (Sound.gapOn tot) c (forged (fun f => f.on tot + f.2) ε (prog D) ⟨0, 0, []⟩).2.2 l
    rw [← hy, sum_first _ (fun i => Sound.gapOn tot (List.getD _ i 0)) fun i => by
      rw [e, List.getD_cons_succ, List.getD_nil, map_zero]] at this
    rw [e, List.getD_cons_zero, gap_unfold, gap_unfold] at this
    have h1 : y.2 - (y.1.on tot + y.1.2) = c.2 l (.inr 0) * (f.on tot + f.2 + ε - (f.on tot + f.2)) := this
    linear_combination h1
  · rw [← ev_unfold, hy]
    refine (map_laneOf h (Sound.evAt v) c _ l).trans (sum_eq_zero fun i _ => ?_)
    rw [getD_prop (p := fun y => Sound.evAt v y = 0) (map_zero _) (fun y hy => by_contra fun h0 => hn (hin y hy v h0)) i,
      smul_zero]
attribute [local irreducible] laneOf forged Form.on in
theorem Plot.lanes (X : Plot G) (j : Party G) (τ : Tape G) (k : Coins G) (hH : Lone D)
    (hL : D.L.Fits D.t) (l8 : B.lane = laneOf D k.2.1 (X.ran j τ k D).2.2) (L8 : B.L = D.L) (l : Fin 3) :
    (B.lane l).2 - (B.lane l).1.2 = (B.lane l).1.on (X.total j τ k D) + k.2.1.2 l (.inr 0) * X.ε ∧
      ∀ v, (B.lane l).1.1 v ≠ 0 → InRun B.L v := by
  have e : X.ran j τ k D = forged (fun f => f.on (X.total j τ k D) + f.2) X.ε (prog D) ⟨0, 0, []⟩ := rfl
  rw [e] at l8
  rw [L8]
  exact lane_eq_forged hH hL (X.total j τ k D) k.2.1 l (congrFun l8 l)
theorem Static.truth (h : Static B D) (τ : Tape G) : B.L.exact (fun y => cell (B.phase τ.x y.1) y.2) =
    D.L.exact fun y => cell (D.phase τ.x y.1) y.2 := by rw [phase_congr h.1, h.2.2]
end
structure Given : Prop where
  (own : OwnR) (nulls : Nulls) (ranged : RangedOf)
structure Plot.Mild (X : Plot four) : Prop where
  ring : ∀ B γ m f, In f.stride (X.ring B γ m f) ∧ ∀ i, f.Of i → X.ring B γ m f = 0
  zero : ∀ B γ m, (∀ g, X.ring B γ m (.line (.ub g)) = 0) ∧ (∀ r, X.ring B γ m (.kb r) = 0) ∧
    (∀ i, X.ring B γ m (.ct i) = 0) ∧ ∀ p, X.ring B γ m (.x p) = 0
  ka : ∀ B γ m r, len1 (X.ring B γ m (.ka r)) ≤ 2 ^ 27
  apart : ∀ B B' m m' f, f.step ≤ 3 → (∀ g, f ≠ .cm g) → B.s = B'.s → B.t = B'.t → B.L = B'.L →
    (∀ f, (∀ g, f ≠ .cm g) → m f = m' f) → X.ring B 0 m f = X.ring B' 0 m' f
variable (hG : Given) {X : Plot four} (hX : X.Mild) {s : Crs four} (hs : s.Rings) {τ : Tape four}
  {k : Coins four} (hτ : τ.Ranged 0) (hgo : τ.Goes (X.s6 0 τ k (first s)) 0 (challenge k.2.2))
abbrev Plot.end (X : Plot four) (τ : Tape four) (k : Coins four) (s : Crs four) : Scene four :=
  X.s8 0 τ k (first s)
abbrev Plot.diff (X : Plot four) (τ : Tape four) (k : Coins four) (s : Crs four) : Moulin.Engine.Field four → O :=
  X.change 0 τ k (first s)
theorem first_lone (s : Crs four) : Lone (first s) := rfl
def truth (s : Crs four) (τ : Tape four) : Var → Fq := (lay (G := four)).exact fun y => cell ((first s).phase τ.x y.1) y.2
theorem truth_eq (s : Crs four) (τ : Tape four) :
    truth s τ = (first s).L.exact fun y => cell ((first s).phase τ.x y.1) y.2 := rfl
section
include hG hX hs hτ hgo
theorem Plot.last : Last (X.end τ k s) 0 τ k.2.2 (X.diff τ k s) :=
  ⟨four_ok, task_ok, (start_ok hs).2.2.1, hs, start_T s, by rw [show (X.end τ k s).t.old = _ from first_old s]; simp,
    start_least s, hτ, (X.goes_iff 0 τ k _).1 hgo, X.V_eq 0 τ k _, fun i => (hX.zero _ _ _).2.2.1 i,
    fun r => (hX.zero _ _ _).2.1 r, fun p => (hX.zero _ _ _).2.2.2 p, fun r => hX.ka _ _ _ r⟩
theorem Plot.total_eq {ω : Fin 1 → O} {κ δ : Fin 192 → O} (hΩ : ∀ r, (X.end τ k s).Ω r = τ.os r + τ.w (.lk r) + ω r)
    (hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p ω) (κ p) ∧ size (κ p) ≤ 2 ^ 90)
    (hmove : X.move = Sum.elim (fun _ => 0) fun y => cell (δ y.1) y.2 - cell (κ y.1) y.2) (v : Var)
    (hv : InRun (lay (G := four)) v) :
    X.total 0 τ k (first s) v = truth s τ v + Sum.elim (fun _ => 0) (fun y => cell (δ y.1) y.2) v := by
  have h := (X.static 0 τ k (first s)).2.2.2.2.2
  refine X.total_of 0 τ k (fun p hp x => (Plot.last hG hX hs hτ hgo).cells hG.own hΩ (fun p hp => ?_) hp x) hmove v hv
  rw [h.quad]; exact hκ p (h.pairs ▸ hp)
theorem Plot.t20 {ω μ : Fin 1 → O} {κ δ : Fin 192 → O} (hΩ : ∀ r, (X.end τ k s).Ω r = τ.os r + τ.w (.lk r) + ω r)
    (hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p ω) (κ p) ∧ size (κ p) ≤ 2 ^ 90)
    (hδ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p (ω - μ)) (δ p) ∧ size (δ p) ≤ 2 ^ 10)
    (hmove : X.move = Sum.elim (fun _ => 0) fun y => cell (δ y.1) y.2 - cell (κ y.1) y.2)
    (hcl : ∀ e : Fin 36, 12 ≤ e.val → co (X.diff τ k s (.line (.cl e))) 0 ≡ co ((X.end τ k s).Ξ e 0 0 0 μ) 0 +
      if (e.val - 12) % 8 = 0 then ((nth (fun l => k.2.1.2 l (.inr 0) * X.ε) ((e.val - 12) / 8)).val : ℤ) else 0 [ZMOD Q]) :
    (X.end τ k s).E7 := by
  have h := (X.static 0 τ k (first s)).2.2.2.2.2
  refine (Plot.last hG hX hs hτ hgo).t20 hG.own (δ := δ) (tot := X.total 0 τ k (first s)) hΩ (fun p hp => ?_) hcl
    (fun v hv => ?_) (X.lanes 0 τ k (first_lone s) (start_ok hs).2.2.1
      (X.fixed 0 τ k (first s)).2.2.2.2.2 h.2.2)
  · rw [h.quad]; exact hδ p (h.pairs ▸ hp)
  · rw [h.truth, ← truth_eq]; exact Plot.total_eq hG hX hs hτ hgo hΩ hκ hmove v (h.2.2 ▸ hv :)
theorem Plot.fine {n : Test} (t14 : n = .e1 ∨ (X.end τ k s).E1)
    (t16 : n = .e2 ∨ E2 2 (τ.pr (X.end τ k s) + X.pr (X.s2 0 τ k (first s))))
    (t18 : let D := X.end τ k s; let γ := challenge k.2.2; (n = .binds ∨ D.Binds D.t.old D.T γ D.V (D.answer γ)) ∧
      (n = .claims ∨ ∀ c, D.err γ D.V (D.answer γ) (.cl c) = 0) ∧ (n = .ko ∨ ∀ r, size (D.answer γ (.lk r)) ≤
        27 * 2 ^ 45 * D.T ∧ size (D.err γ D.V (D.answer γ) (.ko r)) ≤ 27 * 2 ^ 45 * D.T))
    (t19 : n = .e6 ∨ (X.end τ k s).E6 (τ.pr (X.end τ k s) + X.pr (X.s2 0 τ k (first s))))
    (t20 : n = .e7 ∨ (X.end τ k s).E7) : X.Fine 0 τ k (first s) {n} := by
  obtain ⟨k1, k2, k3, k6, k8⟩ := X.shapes 0 τ k (first s) ((Plot.last hG hX hs hτ hgo).shaped hG.own) fun f =>
    ⟨(hX.ring _ _ _ f).1, (hX.ring _ _ _ f).2 0⟩
  rw [← X.pr_eq 0 τ k (first s)] at t16 t19
  rw [← start_T s] at t16
  exact ⟨k1, k2, k3, k6, k8, hgo, forged_some (first_lone s) _, t14.imp_left Eq.symm, t16.imp_left Eq.symm,
    t18.1.imp_left Eq.symm, t18.2.1.imp_left Eq.symm, t18.2.2.imp_left Eq.symm, t19.imp_left Eq.symm, t20.imp_left Eq.symm⟩
end
def Plot.Lost (X : Plot four) (τ : Tape four) (k : Coins four) (s : Crs four) : Prop :=
  let y := X.log 0 τ (first s); ¬ (first s).Sound y.1 y.2.1 y.2.2 (X.kept 0 τ k (first s))
include hX in
theorem Plot.lost_moved {δ : Fin 192 → O} (h : ∀ v, InRun (lay (G := four)) v →
    X.total 0 τ k (first s) v = truth s τ v + Sum.elim (fun _ => 0) (fun y => cell (δ y.1) y.2) v)
    (ha : cell (δ 0) 0 + X.ε ≠ 0) : X.Lost τ k s :=
  not_sound_moved X τ k (first_lone s) (fun B γ m => (hX.zero B γ m).2.2.1) (g := cell (δ 0) 0) (by
    rw [h (.inr (0, 0)) Nat.one_pos, truth_eq, Sum.elim_inr]) ha
theorem Plot.lost_long (h : ∀ B m, X.ring B 0 m (.ka 0) = (2 ^ 27 : ℤ)) : X.Lost τ k s := not_sound_long X τ k h
include hG hX hs in
theorem needed_at {n : Test} {p : ℝ≥0∞} {A : Coins four → Prop} (hB : s.Binding)
    (hA : (p = 1 / 2 ∧ (∀ c, A c) ∧ long false s ≤ 1 / 8) ∨
      p = 1 / 2 ^ 33 ∧ (A = fun c => c.2.2.2 = fun _ => false) ∧ long false s ≤ 1 / 2 ^ 40)
    (h : ∀ τ k, τ.Ranged 0 → A k → τ.Goes (X.s6 0 τ k (first s)) 0 (challenge k.2.2) →
      X.Fine 0 τ k (first s) {n} ∧ X.Lost τ k s) : Needed n p := by
  have fine τ c (hτ : τ.Ranged 0) (ha : A c) (hgo : τ.Goes (X.s6 0 τ c (first s)) 0 (challenge c.2.2)) :
      X.Fine 0 τ c (first s) {n} ∧ let kept := X.kept 0 τ c (first s); let y := X.log 0 τ (first s)
        ∃ r ∈ y.2.2, (first s).Reads 0 y.1 y.2.1 r ∧ ¬ (first s).Sound y.1 y.2.1 y.2.2 kept := by
    refine ⟨(h τ c hτ ha hgo).1, (0, 0), rfl, reads hG.nulls s (fun g => ?_) fun e => ?_, (h τ c hτ ha hgo).2⟩
    · exact sub_eq_zero.1 ((log_sub X τ _).trans ((hX.zero _ _ _).1 g))
    · have hl := X.log_eq 0 τ c (first s) (.line (.ua 1 e)) rfl
      have hm := (((Plot.last hG hX hs hτ hgo).shaped hG.own) (.line (.ua 1 e))).2 1 (by decide) rfl
      rw [hl.1, X.V_eq, hm, zero_add]
      exact (hX.ring _ _ _ _).2 1 rfl
  have lane τ c := X.lane_apart 0 τ c (first s) hX.apart
  refine ⟨four, first s, 0, Mind four, X.hub 0, X.start (first s), start_ok hs, hB, ?_⟩
  obtain ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ := hA
  · exact Plot.needs hG.ranged (start_ok hs) (start_least s) (notMem_empty _) lane fine h1 h2
  · exact Plot.needs_plus hG.ranged (start_ok hs) (start_least s) (notMem_empty _) lane fine h1 h2
include hG hX hs in
theorem needed_of {n : Test} (hB : s.Binding) (hl : long false s ≤ 1 / 8) (h : ∀ τ k, τ.Ranged 0 →
    τ.Goes (X.s6 0 τ k (first s)) 0 (challenge k.2.2) → X.Fine 0 τ k (first s) {n} ∧ X.Lost τ k s) : Needed n (1 / 2) :=
  needed_at hG hX hs (A := fun _ => True) hB (.inl ⟨rfl, fun _ => trivial, hl⟩) fun τ k hτ _ => h τ k hτ
end MoulinUnaided.Engine.Witness.Ctl
