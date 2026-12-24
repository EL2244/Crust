import QuantumEngine.OneEnergyCorollary
import QuantumEngine.ClockPayment
import QuantumEngine.LinearChargedSum
/-! charged_bound for the one energy and on the clock, as sums with the no-key clause; instances of nest_theorem. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
open QueryEngine Classical
noncomputable section
namespace EngineResults
set_option synthInstance.maxSize 1024

/-- charged_bound for the one energy: the second use pays no main term and no entry games; e ≤ e'. -/
theorem nest_reuse_bound {σ : Sig} {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1)
    {ν ν' : NumU} {I : Key → QueryEngine.One σ} {y y' T T' : ℝ} {Θ bad bad' : ∀ κ, (I κ).M.U → Prop} {B : ℝ} (f1 : ∀ κ, (I κ).inst.P.F1 (I κ).φ ≤ B)
    (h : RestU π ν I Θ bad fun κ => ((I κ).eng ν.r).priorV ν.P ν.Q ν.n) (t : ν.Tail Key y T) {C : ∀ κ, ChargeU (I κ)}
    (h' : SecondU π ν' (fun κ => (C κ).one) bad') (t' : ν'.Tail Key y' T') (he : ν.Q.e ≤ ν'.Q.e) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ Θ κ u) ≤ ν.main B + T + T' :=
  onceU π0 π1 f1 h t h' t' he
/-- charged_bound on the clock. -/
theorem clock_reuse_bound_sum {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype Pt] [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs]
    [DecidableEq Y] [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ)
    (π1 : ∑ κ, π κ = 1) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl} {ν ν' : QueryEngine.Num} {U : ∀ κ, UseC (𝒯 κ) pl ν.Γ ν.β}
    {c : CNum} (o : ∀ κ, (U κ).Ok c ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) {Θ bad bad' : ∀ κ, (U κ).M.U → Prop}
    {y y' : ℝ} (h : RestL π ν y (fun κ => (U κ).inst) Θ bad) {C : ∀ κ, ChargeC (U κ)} (hC : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r)
    (ht : ν'.t = ν.t) (hl : ν'.lb = ν.lb) (h' : SecondL π ν' y' (fun κ => (C κ).inst) bad') {a σ' : ℝ} (a0 : 0 < a)
    (hσ : ∀ κ, 4.05 * (U κ).S.τ * c.Wv ^ 2 * (1 / 3 + 1 / c.Wv) ≤ σ') (he : c.ca * (1 + a) * ν.P.e1 ≤ ν'.P.e1)
    {T T' : ℝ} (t : ν.Tail Key y T) (t' : ν'.Tail Key y' T') :
    ∑ κ, π κ * (U κ).inst.p (Θ κ) + ∑ κ, π κ * (C κ).inst.p (fun u => ¬ Θ κ u) ≤ ν.main (c.F1 ν.β ν.Γ (Fintype.card Y)) + T
      + c.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n / ν'.P.e1 + T' :=
  once_tail π0 π1 (fun κ => (o κ).inst) (fun κ => (o κ).F1) h h' (ChargeC.inst_ok o hC hr ht hl) t t' he
    (ChargeC.en Θ o C _ a0 hσ)
/-- Non-vacuity of nest_theorem with reads on: the data of main_instance, two rounds, one valid word, y = 4. -/
theorem nest_instance {K : Type} [Fintype K] [Field K] [CharP K 2] [DecidableEq K] (Ω : Fin 1 → K) (hK : 2 ^ 21 ≤ Fintype.card K) :
    ∃ (U : Use (Toy.T Ω) (fun _ => ()) 0 Toy.β) (I : QueryEngine.One _) (N : NumU), I = U.one (2 ^ 22) (1 / 2 ^ 10) 1 (fun _ _ => 2) (fun _ _ => 2) ∧
      U.o ∧ U.M = Toy.M Ω ∧ U.Pay (fun _ _ => 2) (1 / 2 ^ 19) 2 ∧
      RestU (fun _ : Unit => 1) N (fun _ => I) (fun _ u => I.M.valid u = ∅) (fun _ _ => False)
        (fun _ => (I.eng N.r).priorV N.P N.Q N.n) ∧ 1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.main B + N.ph 4 / (1 - N.Q.δ) ≤ 2.004 * B + 1 / 50 := toyU1 Ω hK
/-- Non-vacuity with a named label, bad sets and Θ everything; by nest_F1, B = 1.0274(75ε + 384/N). -/
theorem nest_instance_named {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] (x : X)
    {S : Option X → Finset (Vl K k Rs)} {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2 ^ 20)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) :
    ∃ (I : QueryEngine.One _) (N : NumU), I = (NamedToy.U Y x S ε).one (4 / ε) (1 / 2 ^ 10) 1 (fun _ _ => 3) (fun _ _ => 3) ∧
      (NamedToy.U Y x S ε).Pay (fun _ _ => 3) (3 * ε) 3 ∧ (∀ u, I.M.valid u = ∅) ∧
      (S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ I.inst.p (fun _ => True) ∧
      RestU (fun _ : Unit => 1) N (fun _ => I) (fun _ u => I.M.valid u = ∅) (fun _ _ => False)
        (fun _ => (I.eng N.r).priorV N.P N.Q N.n) ∧ 1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.main B + N.ph 4 / (1 - N.Q.δ) ≤ 2.004 * B + 1 / 50 := toyU2 x ε0 ε1 hS

end EngineResults
