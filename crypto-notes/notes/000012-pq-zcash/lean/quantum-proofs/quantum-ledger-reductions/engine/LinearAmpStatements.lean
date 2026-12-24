import QuantumEngine.RealisationIndependence
import QuantumEngine.NameLayerStatement
import QuantumEngine.PeekUnderAmp
import QuantumEngine.LinearChargedSum
/-! main_bound and charged_bound with a linear Amp and no δ₀.
Definitions used: Num.a, ph, main, Psi, SecondL, RestL, FullL, Num, Seal, kap, Charge, Tail, pkV, pkY, peekA. -/
open Finset hiding dens
open QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
variable {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν ν' : QueryEngine.Num} {y y' : ℝ}
/-- Cut exists for any δ, beside any m and C. -/
theorem lin_parameters {ν e1 e2 δ : ℝ} (e0 : 0 < e1) (e12 : e1 < e2) (eν : e2 ≤ ν) (δ0 : 0 < δ) (δ1 : δ ≤ 1) {m : ℕ} (m0 : 0 < m)
    (C : ℕ) : ∃ P : EP, P.Hyp ∧ P.ν = ν ∧ P.e1 = e1 ∧ P.e2 = e2 ∧ P.δ = δ ∧ P.m = m ∧ P.C = C ∧ P.n = P.N + 1 ∧
      P.N ≤ 1 + √ν * Real.log (4 * P.N / P.δ) / (√e2 - √e1) := ep_lin e0 e12 eν δ0 δ1 m0 C
include π0 π1
/-- main_bound for any filters and reads with the term of f1_bound_free at most B (Test, layers, clock); with keys, and with no key. -/
theorem main_bound_lin {σ : Sig} {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop}
    (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B) (h : RestL π ν y I Θ bad) :
    ∑ κ, π κ * (I κ).p (Θ κ) ≤ ν.main B + ν.ph y / (1 - ν.P.δ) ^ 2 ∧
    ∀ [Unique Key], ν.ph y < 1 → (I default).b (Θ default) ≤ ν.main B + ν.n * ν.ph y / y / (1 - ν.P.δ) ^ 2 :=
  ⟨h.bound π0 π1 o f1, h.fixed π0 π1 o f1⟩
/-- charged_bound as the sum p + p', on any frames (Use, UseW), each use with or without the no-key clause. -/
theorem charged_bound_sum {σ : Sig} {M : Key → QueryEngine.Data σ} (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop)
    (hw : ∀ κ, (M κ).Msg → (M κ).Dg) (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg)
    {Θ bad bad' : ∀ κ, (M κ).U → Prop} {e B T T' : ℝ} (s : ∀ κ, (S κ).Hyp e ν.cm)
    (o : ∀ κ, Inst.Ok ⟨M κ, (S κ).ops, φ κ⟩ ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (f1 : ∀ κ, (S κ).ops.F1 (φ κ) ≤ B)
    (h : RestL π ν y (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) Θ bad)
    (o' : ∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η)
    (h' : SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad')
    (t : ν.Tail Key y T) (t' : ν'.Tail Key y' T') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2
      + ∑ κ, π κ * ‖pj (fun b => ∃ u, ¬ Θ κ u ∧ ((M κ).charge (N κ) (hw κ) (Brk κ)).occ u b) (φ κ)‖ ^ 2
      ≤ ν.main B + T + T' := once_std π0 π1 S φ N hw Brk s o f1 h o' h' t t' he
omit π0 π1 in
/-- The second use meets the model and the interface. -/
theorem charge_ok {σ : Sig} {M : QueryEngine.Data σ} {S : Std M} {e : ℝ} {cm cm' : ℕ → ℝ} (s : S.Hyp e cm) {r n n' t lb : ℕ}
    (h : M.Hyp r n t lb) (N : σ.Pt → M.Lab → σ.Bs → Prop) (hw : M.Msg → M.Dg) (Brk : M.U → σ.Bs → M.Wit → M.Msg × M.Msg)
    (c : ∀ b, (univ.filter fun z => M.Sel z (M.lab z b) b ∧ N z (M.lab z b) b).card ≤ n') (c0 : ∀ i, 0 < cm' i)
    (c1 : ∀ Z i, 1 + M.eps Z i / S.τ Z i ≤ cm' i) : (M.charge N hw Brk).Hyp r n' t lb ∧ (S.once N hw Brk).Ok cm' :=
  ⟨h.charge c, s.once_ok h c0 c1⟩
variable {W X Y Pt K Rs Pl : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] {pl : X → Pl}
section two
variable {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad bad' : ∀ κ, (U κ).M.U → Prop}
  (h : FullL π ν y U Θ bad)
include h
/-- main_bound in the two-oracle model. -/
theorem main_bound_lin_two : ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  h.bound π0 π1
variable {C : ∀ κ, Charge (U κ)} (c : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r) (ht : ν'.t = ν.t) (hl : ν'.lb = ν.lb)
  (h' : SecondL π ν' y' (fun κ => (C κ).inst) bad') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1)
include c hr ht hl h' he
/-- The linear form of charged_bound. -/
theorem charged_bound_lin : (∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 := onceL π0 π1 h c hr ht hl h' he
/-- From the real run: an event that on Π, off Short, forces a label in Θ or a charged form. -/
theorem whole_lin {Γ : ℕ} {β : Bg} {ϵ Sh : ℝ} (S : ∀ κ, Seal (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ϵ)
    (win : Key → W → (Pt → Vl K k Rs) → Prop) (wa : ∀ κ w g, win κ w g → (S κ).acc w g)
    (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop) (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b →
      ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kap β Γ (Fintype.card Y) ϵ
      + (ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 + ν'.ph y' / (1 - ν'.P.δ) ^ 2) := by
  simpa only [sum_singleton] using top0 π0 π1 S hS {()} _ _ (fun _ _ => (onceL π0 π1 h c hr ht hl h' he).2) win wa short hs
    fun κ b a p s => ⟨(), mem_singleton_self _, force κ b a p s⟩
end two
theorem main_bound_hits {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad : ∀ κ, (U κ).M.U → Prop}
    (o : ∀ κ, (U κ).Ok ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) (h : SecondL π ν y (fun κ => (U κ).inst) bad)
    (a : AdvIn π (fun κ => (U κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch) (c : ∀ κ, (U κ).o) {τ1 b Xh : ℝ} (t0 : 0 < τ1)
    (t1 : ∀ κ Z, τ1 ≤ (U κ).τ Z 0) (hit : ∀ κ, (U κ).M.U × (Fin k → K) → Prop)
    (hh : ∀ κ u, Θ κ u → ∀ Ω ∈ (U κ).M.valid u, hit κ (u, Ω)) {m : ℕ} (hm : 0 < m)
    (e : b = (4 * m ^ 2 - 1) / (3 * (ν.n / (τ1 * ν.P.e1)))) (b1 : b ≤ 1 / 4)
    (hX : ∑ κ, π κ * ((U κ).std.peekA ν.n (𝒯 κ).comp.φ (hit κ) m).pr (hit κ) 1 ≤ Xh)
    (eT : ν.eT = ν.P.e1 * (Xh / (b * (1 - 1.1 * b)))) :
    (∀ κ c, ((U κ).std.peekA ν.n (𝒯 κ).comp.φ (hit κ) m).wt c ≤ ‖c‖ ^ 2) ∧
    ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  ⟨fun κ => (Std.peekA_spec (hit κ) (o κ).std.diag ((o κ).read (c κ)).1 (o κ).hyp (𝒯 κ).comp.φ_norm hm).1,
    hits π0 π1 o h a c t0 t1 hit hh hm e b1 hX eT⟩
/-- With name layers: any bounds on any events join κ. -/
theorem events_layers {𝒯 : Key → Wide W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} {ρ s' ϵ Sh : ℝ} (S : ∀ κ, SealW (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ρ s' ϵ)
    {ι : Type} (s : Finset ι) (e : ι → Key → B2 W X Y Pt (Vl K k Rs) → Prop) (p : ι → ℝ)
    (h : ∀ i ∈ s, ∑ κ, π κ * ‖pj (e i κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ p i) (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, e i κ b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kapW β ρ s' (Fintype.card Y) ϵ + ∑ i ∈ s, p i :=
  top0W π0 π1 S hS s e p h win wa short hs force
omit π0 π1
/-- With name layers: a use gives an instance and the bound B on the term of f1_bound_free. -/
theorem use_layers {𝒯 : Wide W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} {U : UseW 𝒯 pl Γ β} {ρ e cb η : ℝ} {cm : ℕ → ℝ}
    {Φ : FPar} {r n t lb : ℕ} (o : U.Ok ρ e cb η cm Φ r n t lb) : U.inst.Ok cm Φ r n t lb η ∧
      U.inst.P.F1 U.inst.φ ≤ 1.03 * (β.Lam ^ 2 * e + cb * β.resW ρ (Fintype.card Y)) := ⟨o.inst, o.F1⟩
/-- Non-vacuity (the run of main_instance_named): both uses, any Θ; p is at least the density of S (some x) less 31/N
and the bound is 103ε + 528/N + 300δ². -/
theorem instance_lin (x : X) {S : Option X → Finset (Vl K k Rs)} {ε : ℝ} (ε0 : 0 < ε)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 2) : ∃ (ν ν' : QueryEngine.Num)
    (U : Unit → Use (toy (Y := Y) (Val := Vl K k Rs) x) (fun _ => ()) ν.Γ ν.β) (C : ∀ κ, Charge (U κ)),
    (∀ Θ, FullL (𝒯 := fun _ => toy x) (fun _ => 1) ν 4 U Θ fun _ _ => False) ∧ (∀ κ, (C κ).Ok ν') ∧
    (ν'.r = ν.r ∧ ν'.t = ν.t ∧ ν'.lb = ν.lb ∧ 1.03 * ν.P.e1 ≤ ν'.P.e1 ∧ ∀ z Z b, (C ()).N z Z b) ∧
    SecondL (fun _ => 1) ν' 4 (fun κ => (C κ).inst) (fun _ _ => False) ∧
    ((S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ (U ()).inst.p fun _ => True) ∧
    ν.Psi (Fintype.card Y) + ν.ph 4 / (1 - ν.P.δ) ^ 2 + ν'.ph 4 / (1 - ν'.P.δ) ^ 2
      ≤ 103 * ε + 528 / Fintype.card Y + 300 * δ ^ 2 := NamedToy.worksL x ε0 hS δ0 δ1

end EngineResults
