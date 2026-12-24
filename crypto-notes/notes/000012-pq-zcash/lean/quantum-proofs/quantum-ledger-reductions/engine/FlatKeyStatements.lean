import QuantumEngine.SeekAsDecider
/-! The flat key and its engine, and the theorems for any bound on the mean of Γ. -/
open Finset hiding dens
open QuantumRewinding hiding Flags
open QueryEngine Classical
noncomputable section
namespace EngineResults
set_option synthInstance.maxSize 1024
variable {σ : Sig} {Key G An : Type} [Fintype Key] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [Fintype An] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1)
section two
variable {W X Y Pt K Rs Pl Msg Dg : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] {pl : X → Pl} {Γ : ℕ} {β : Bg}
/-- Non-vacuity of flat_key_bound: any keyed hashes with h_* uncut, any programs, any n ≥ 4. -/
theorem flat_instance [Fintype Msg] [DecidableEq Msg] [Fintype Dg] [DecidableEq Dg] (out : W → Msg × Msg)
    (π : Key → ℝ) (S : Key → AnyHashToy.Sys K Rs Msg Dg k) (cw : ∀ κ d, (S κ).cw d = d) {𝒯 : Key → Two W X Y Dg (Vl K k Rs)}
    (f : ∀ κ, (𝒯 κ).Fl β.d) (B : ∀ κ, (f κ).Bud univ β.q β.qc β.Q) (rb : 1 ≤ β.rb) (st : ∀ κ, (𝒯 κ).q ≤ β.Qn)
    (hp : ∀ κ, ((S κ).ok.card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)) {n : ℕ} (hn : 4 ≤ n) :
    ∃ ν : NumU, ν.n = n ∧ ν.Q.e = 1 / 2 ∧ FlatD π ν n (fun κ => AnyHashToy.If out (S κ) (f κ)) (fun κ => AnyHashToy.Df out (S κ)) ∧ ∀ κ,
      (AnyHashToy.Uf out (S κ) (f κ)).Pay (AnyHashToy.If out (S κ) (f κ)).α (1.001 * β.p) (2 ^ 20 + 1) ∧
      (𝒯 κ).Pr ((S κ).acc out) ≤ (AnyHashToy.If out (S κ) (f κ)).inst.p (AnyHashToy.Df out (S κ)).sure :=
  AnyHashToy.flat out π S cw f B rb st hp hn
end two
/-- Seek and Seek' make a decider: sure on Θ, and possible only on Θ or with two keys. -/
theorem seek_decider {M : QueryEngine.Data σ} {Ky : Type} [Fintype Ky] [Nonempty Ky] (D : KeyD M Ky) {j m : ℕ} (hj : tq Ky j ^ 2 ≤ 1)
    (hm : 0 < m) (bk : M.U → M.Wit → M.Msg × M.Msg) (call : M.U → Ky → M.Msg)
    (P : Ops M) (φ : σ.Hs) : (∀ u, Inst.ΘK ⟨M, P, φ⟩ D u → (D.seek hj hm bk call).sure u) ∧
    (∀ u, (Inst.dc ⟨M, P, φ⟩ (D.seek hj hm bk call)).can u →
      Inst.ΘK ⟨M, P, φ⟩ D u ∨ D.sound u ∧ ∃ k k', D.key u k ∧ D.key u k' ∧ k ≠ k') ∧
    ((Fintype.card Ky : ℝ) ≤ 2 * m ^ 2 → (∀ u k k', D.key u k → D.key u k' → k ≠ k' → M.Coll M.h (call u k, call u k')) →
      (∀ u w, pj (M.occ u) φ ≠ 0 → D.sound u → M.Rel u.2.2 u.2.1 w → ¬ D.valid u (D.ky w) → M.Coll M.h (bk u w)) →
      Inst.WD ⟨M, P, φ⟩ (D.seek hj hm bk call)) :=
  D.seek_spec hj hm bk call P φ
include π0 π1
/-- The main bound (also with e_Θ cut at e₁), charged_bound, decider_bound, and nest_theorem with nest_reuse_bound, for any bound Ψ on the mean of Γ. -/
theorem main_bound_any {ν : QueryEngine.Num} {y T Ψ x : ℝ} {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop}
    (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (h : SecondL π ν y I bad) (t : ν.Tail Key y T)
    (a : ∑ κ, π κ * (I κ).P.Gam (I κ).φ ≤ Ψ) (he : ∑ κ, π κ * min ν.P.e1 ((I κ).P.eT (I κ).φ (Θ κ)) ≤ x) :
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ (Ψ + x) / ν.P.e1 + T :=
  key_mean_bound_any π0 π1 o h t a he
theorem charged_bound_any {ν ν' : QueryEngine.Num} {y y' : ℝ} {M : Key → QueryEngine.Data σ} (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop)
    (hw : ∀ κ, (M κ).Msg → (M κ).Dg) (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg)
    {Θ bad bad' : ∀ κ, (M κ).U → Prop} {e Ψ T T' : ℝ} (s : ∀ κ, (S κ).Hyp e ν.cm)
    (o : ∀ κ, Inst.Ok ⟨M κ, (S κ).ops, φ κ⟩ ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η)
    (h : SecondL π ν y (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) bad)
    (g : ∑ κ, π κ * ((S κ).ops.Gam (φ κ) + (S κ).ops.eT (φ κ) (Θ κ)) ≤ Ψ)
    (o' : ∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η)
    (h' : SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad')
    (t : ν.Tail Key y T) (t' : ν'.Tail Key y' T') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2
      + ∑ κ, π κ * ‖pj (fun b => ∃ u, ¬ Θ κ u ∧ ((M κ).charge (N κ) (hw κ) (Brk κ)).occ u b) (φ κ)‖ ^ 2
      ≤ Ψ / ν.P.e1 + T + T' :=
  once_any π0 π1 S φ N hw Brk s o h g o' h' t t' he
theorem decider_bound_any_form {I : Key → Inst σ} {D : ∀ k, Decider G (I k).M An} {Φ : FPar} {n lb m r t : ℕ} {cm : ℕ → ℝ}
    (o : ∀ k, (I k).Ok cm Φ r n t lb 0) (n0 : 0 < n) {Ψ Cf X : ℝ} (a : ∑ κ, π κ * (I κ).P.Gam (I κ).φ ≤ Ψ)
    (nv : ∀ k u, (I k).M.valid u = ∅) (w : ∀ k, (I k).WD (D k)) (hm : 0 < m) (c : AdvD π I D Φ n lb m Cf X) :
    (∀ α : ℝ, α = (4 * m ^ 2 - 1) / (3 * n) → α ≤ 1 / 4 → (1 - Φ.ζ) * (1 - 1.1 * α) * ∑ k, π k * (I k).p (D k).sure
      ≤ Ψ + (Φ.J / 2 * (lb * Cf) + 4 * X) / α) ∧ ∀ [Unique Key] (ω0 : ℝ), n ≤ 2 * ω0 * m ^ 2 →
      0 < 1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X) →
      (I default).b (D default).sure ≤ max ω0 (Ψ / (1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X))) :=
  ⟨fun _ => decider_bound_any π0 π1 o n0 a nv w hm c, fun _ => decider_bound_any' π0 π1 o n0 a nv w hm c⟩
/-- charged_bound beside decider_bound, paid once. -/
theorem decider_bound_once {M : Key → QueryEngine.Data σ} (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop)
    (hw : ∀ κ, (M κ).Msg → (M κ).Dg) (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg)
    {D : ∀ κ, Decider G (M κ) An} {Φ : FPar} {n lb m r t : ℕ} {cm : ℕ → ℝ} {e Ψ Cf X α e1 y' T' : ℝ} (s : ∀ κ, (S κ).Hyp e cm)
    (o : ∀ κ, Inst.Ok ⟨M κ, (S κ).ops, φ κ⟩ cm Φ r n t lb 0) (n0 : 0 < n) (g : ∑ κ, π κ * (S κ).ops.Gam (φ κ) ≤ Ψ)
    (nv : ∀ κ u, (M κ).valid u = ∅) (w : ∀ κ, Inst.WD ⟨M κ, (S κ).ops, φ κ⟩ (D κ)) (hm : 0 < m)
    (c : AdvD π (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) D Φ n lb m Cf X) (hα : α = (4 * m ^ 2 - 1) / (3 * n)) (a1 : α ≤ 1 / 4)
    (e0 : 0 < e1) (he : e1 ≤ (1 - Φ.ζ) * (1 - 1.1 * α)) {ν' : QueryEngine.Num} {bad' : ∀ κ, (M κ).U → Prop}
    (o' : ∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η)
    (h' : SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad') (t' : ν'.Tail Key y' T')
    (he' : 1.03 * e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * Inst.p ⟨M κ, (S κ).ops, φ κ⟩ (D κ).sure + ∑ κ, π κ * Inst.p ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩
      (fun u => ¬ (Inst.dc ⟨M κ, (S κ).ops, φ κ⟩ (D κ)).can u)
      ≤ Ψ / e1 + (Φ.J / 2 * (lb * Cf) + 4 * X) / (α * ((1 - Φ.ζ) * (1 - 1.1 * α))) + T' :=
  onceD π0 π1 S φ N hw Brk s o n0 g nv w hm c hα a1 e0 he o' h' t' he'
variable {ν ν' : NumU} {I : Key → QueryEngine.One σ} {y y' T T' Ψ : ℝ}
theorem nest_theorem_any {Θ bad : ∀ κ, (I κ).M.U → Prop} (h : SecondU π ν I bad) (t : ν.Tail Key y T)
    (a : ∑ κ, π κ * (I κ).Gam (Θ κ) ≤ Ψ) : ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ Ψ / ν.Q.e + T :=
  nest_any π0 π1 h t a
theorem nest_charged_bound_any {Θ bad bad' : ∀ κ, (I κ).M.U → Prop} (a : ∑ κ, π κ * (I κ).Gam (Θ κ) ≤ Ψ)
    (h : SecondU π ν I bad) (t : ν.Tail Key y T) {C : ∀ κ, ChargeU (I κ)}
    (h' : SecondU π ν' (fun κ => (C κ).one) bad') (t' : ν'.Tail Key y' T') (he : ν.Q.e ≤ ν'.Q.e) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ Θ κ u) ≤ Ψ / ν.Q.e + T + T' :=
  nest_once_any π0 π1 a h t h' t' he
variable {D : ∀ κ, Decider G (I κ).M An} (h : FlatD π ν y I D)
include h
/-- The flat key: programs; keys; no key. -/
theorem flat_key_bound : (∀ κ, (grid ν.P.J ν.lb (((I κ).engK ν.r).gameV ν.P (((I κ).engK ν.r).priorF ((I κ).inst.dc (D κ))
      ν.P ν.Q ν.n))).Valid (I κ).M.h ∧ ∀ c, (((I κ).engK ν.r).findF ((I κ).inst.dc (D κ)) ν.P ν.Q ν.n).wt c ≤ ‖c‖ ^ 2) ∧
    ∑ κ, π κ * (I κ).inst.p (D κ).sure ≤ (∑ κ, π κ * (I κ).part ((I κ).inst.dc (D κ)).can) / ν.Q.e + ν.pk y ∧
    ∀ [Unique Key], ν.pk y < 1 → (I default).inst.b (D default).sure
      ≤ (I default).part ((I default).inst.dc (D default)).can / (ν.Q.e * (1 - ν.pk y)) + ν.n * ν.pk y / y :=
  ⟨fun κ => have a := Eng.priorF_le (M := (I κ).engK ν.r) ((I κ).inst.dc (D κ)) (Nat.cast_pos.2 h.n0) (h.ok κ).wt (h.ok κ).engK h.par
    ⟨grid_valid ((h.ok κ).engK.valid fun c => (a c).1), fun c => (a c).2⟩, h.bound π0 π1, h.fixed π0 π1⟩
/-- On the flat energy: charged_bound beside flat_key_bound. -/
theorem flat_key_once
    (g : ∑ κ, π κ * (I κ).inst.P.Gam (I κ).φ ≤ Ψ) {C : ∀ κ, ChargeU (I κ)} {bad' : ∀ κ, (I κ).M.U → Prop}
    (h' : SecondU π ν' (fun κ => (C κ).one) bad') (t' : ν'.Tail Key y' T') (he : ν.Q.e ≤ ν'.Q.e) :
    ∑ κ, π κ * (I κ).inst.p (D κ).sure + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ ((I κ).inst.dc (D κ)).can u)
      ≤ 1.002 * Ψ / ν.Q.e + ν.pk y + T' := h.once π0 π1 g h' t' he

end EngineResults
