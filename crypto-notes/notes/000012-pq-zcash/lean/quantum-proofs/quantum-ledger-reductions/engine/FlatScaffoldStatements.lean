import QuantumEngine.ClassicalReplay
import QuantumEngine.ConcreteCompiler
import QuantumEngine.CommittedCallInstance
import QuantumEngine.VanishingGaps
import QuantumEngine.LateReadMainBound
import QuantumEngine.LateReadSingleInstances
import QuantumEngine.LateReadFirstRound
/-! The parts of the flat design that surround the engine: the validator's replay, the proof compiler, the history chain and block proofs.
Also the case of zero gaps, and the bounds late_bound_main and late_bound_flat for a read at a later round.
Definitions used: Replay, after, log, fl, Cmp, Check, data, Iop, Zid, Sys, Sole, Late, SY, up, std, E, inst, Ok, X0, nest, eng, OkU, SecondLt. -/
open Finset hiding dens
open QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
open Classical
section run
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
/-- Any program followed by a classical replay: the log is true and short, the tape holds the answers, budgets grow by m. -/
theorem replay (R : Replay W X Y Pt Val) (𝒯 : Two W X Y Pt Val) : (R.after 𝒯).True' R.log ∧
    (∀ a, (univ.filter fun x => R.log a x ≠ none).card ≤ R.m) ∧
    (∀ H g, (R.after 𝒯).real H g = QueryEngine.gr (𝒯.real H g) (R.run H g)) ∧
    (∀ H g w (i : Fin R.m), (R.run H g w).1 i = some (g (R.cad i (w, R.run H g w))) ∧
      (R.run H g w).2 i = some (H (R.nad i (w, R.run H g w)))) ∧
    ∀ {d} (f : 𝒯.Fl d) 𝒵 q qc Q, f.Bud 𝒵 q qc Q → (R.fl f).Bud 𝒵 q (qc + R.m) (Q + R.m) :=
  ⟨R.true' 𝒯, R.log_len, R.real_eq 𝒯, R.run_spec, fun _ _ _ _ _ => R.bud⟩
end run
/-- The clauses of Check, for any hashes: only the IOP's clauses are left. -/
alias compiler := Cmp.Iop.hyp
/-- With the chain of zid built and the cap idle; and with no block proof. -/
alias block_read_chain := Blk.rd_zid
alias block_read_plain := Zid.rd0_log
/-- The hypotheses of sound_bound from the oracle-free clause on listed proofs, and with no block proof. -/
alias seal_built := Sys.seal_ok
alias seal_plain := Replay.native_ok
/-- A block proof that meets Sys, for any list of shapes: its bad sets lie in ok0 and have density at most ϵ. -/
alias seal_instance := sys1_ok
/-- In it, each shape has a logged proof, one place is read at the step that the shape names, and false data have bad coins. -/
alias seal_shapes := sys1_shapes
/-- When the gaps and Find's chance are 0. -/
alias zero_entry := advIn_zero
alias zero_run := advRun_zero
alias zero_key := advK_zero
variable {σ : Sig}
/-- For main_bound and charged_bound.  Ψ is any bound on the mean of Γ. -/
theorem late_bound_main {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : QueryEngine.Num} {y Ψ T : ℝ}
    {M : Key → QueryEngine.Data σ} (L : ∀ κ, Late (M κ)) (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) {Θ bad : ∀ κ, (M κ).U → Prop}
    (o : ∀ κ, (L κ).Ok (S κ) (φ κ) ν.e ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) (nv : ∀ κ u, Θ κ u → (L κ).valid u = ∅)
    (g : ∑ κ, π κ * ((L κ).std (S κ)).ops.Gam (φ κ) ≤ Ψ) (h : SecondL π ν y (fun κ => (L κ).inst (S κ) (φ κ)) bad)
    (t : ν.Tail Key y T) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2 ≤ Ψ / ν.P.e1 + T ∧
    ∀ {ν' : QueryEngine.Num} {y' T' : ℝ} (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop) (hw : ∀ κ, (M κ).Msg → (M κ).Dg)
      (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg) (bad' : ∀ κ, (M κ).U → Prop),
      (∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) →
      SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad' → ν'.Tail Key y' T' →
      1.03 * ν.P.e1 ≤ ν'.P.e1 → ∑ κ, π κ * ‖pj (fun b => ∃ u, Θ κ u ∧ (M κ).occ u b) (φ κ)‖ ^ 2
        + ∑ κ, π κ * ‖pj (fun b => ∃ u, ¬ Θ κ u ∧ ((M κ).charge (N κ) (hw κ) (Brk κ)).occ u b) (φ κ)‖ ^ 2
        ≤ Ψ / ν.P.e1 + T + T' :=
  key_mean_bound_late π0 π1 L S φ o nv g h t
theorem late_entry {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {M : Key → QueryEngine.Data σ}
    (L : ∀ κ, Late (M κ)) (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) {e η B Cd Ch : ℝ} {cm Φ r n t lb}
    (o : ∀ κ, (L κ).Ok (S κ) (φ κ) e cm Φ r n t lb η) (n0 : 0 < n) (f1 : ∀ κ, ((L κ).std (S κ)).ops.F1 (φ κ) ≤ B)
    (a : AdvIn π (fun κ => ⟨_, ((L κ).std (S κ)).ops, φ κ⟩) cm r n Cd Ch) :
    (∀ κ Z i, ((L κ).std (S κ)).ops.c Z i = (S κ).ops.c Z i + if i = (L κ).io Z then 1 else 0) ∧
    (∀ κ, (((L κ).inst (S κ) (φ κ)).P.eng Φ (φ κ)).Ok (fun _ => (M κ).h) lb Φ.J Φ.ν Φ.ζ) ∧
    ∑ κ, π κ * ((L κ).std (S κ)).ops.Gam (φ κ) ≤ B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) :=
  ⟨fun κ => (o κ).c_eq, fun κ => (o κ).run.eng, gam_mean (fun κ => (o κ).base) π0 π1 n0 f1 a⟩
/-- The condition with reads meets Late.Ok at the first round, so the instances of main_bound with reads meet it. -/
alias late_first := Late.zero_ok
set_option synthInstance.maxSize 1024 in
/-- The same for the flat form and its charged_bound, with 4/|K| ≤ e₀. -/
theorem late_bound_flat {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : NumU}
    {I : Key → QueryEngine.One σ} {L : ∀ κ, Late (I κ).M} {bad : ∀ κ, (I κ).M.U → Prop} (h : SecondLt π ν L bad) {y T : ℝ}
    {Θ : ∀ κ, (I κ).M.U → Prop} (nv : ∀ κ u, Θ κ u → (L κ).valid u = ∅) {Ψ : ℝ}
    (g : ∑ κ, π κ * (I κ).inst.P.Gam (I κ).φ ≤ Ψ) (t : ν.Tail Key y T) :
    ∑ κ, π κ * (I κ).inst.p (Θ κ) ≤ 1.002 * Ψ / ν.Q.e + T ∧ ∀ {ν' : NumU} {y' T' : ℝ} (C : ∀ κ, ChargeU (I κ)) bad',
      SecondU π ν' (fun κ => (C κ).one) bad' → ν'.Tail Key y' T' → ν.Q.e ≤ ν'.Q.e →
      ∑ κ, π κ * (I κ).inst.p (Θ κ) + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ Θ κ u) ≤ 1.002 * Ψ / ν.Q.e + T + T' :=
  h.bound π0 π1 nv g t
/-- Its game of Fill is a collapsing game for h, and Find is a program. -/
alias late_programs := Late.OkU.programs

end EngineResults
