import Aggregate.Alone.Statement.Compile
import Aggregate.Outer.Proof.Compile
import Aggregate.Outer.Proof.Oracle.End
open Aggregate.Iop.CompileOuter

/-! # Compilation of the inner proof: the proof -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Alone
open Classical Aggregate.Iop.Oracle Aggregate.Iop.Oracle.Flow Aggregate.Bridge Aggregate.Outer
open scoped ENNReal

variable {C V Stmt : Type} [Fintype C] [Fintype V] [Nonempty V] (X : Compiled C V Stmt) {S : System C V} {N : Nums} {c : ℕ}

theorem classical_bound (hM : Meets S N) (hN : N.Ok) (hX : X.Fails c fun _ D => S.PP D) :
    X.system.Extracts fun n => (n + c) * N.κ + (N.β + 1) * (n + c) ^ 2 * N.r2 / 2 := by
  intro n P hP
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let _ : AddCommGroup V := (Fintype.equivFin V).addCommGroup
  have h1 : X.system.cheats (fun x w => ¬ X.rel x w) P ≤
      (wp ((P.bind fun y => X.verify y.1 y.2).serve orc fun _ => none) fun r => ind (S.PP r.2)).toReal := by
    unfold ProofSystem.cheats
    rw [chance_eq]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun _ => ind_le_one _)) ?_
    change wp (((P.serve orc fun _ => none).bind fun y : (Stmt × X.Pf) × Compressed.DB C V =>
      ((X.verify y.1.1 y.1.2).serve orc y.2).bind fun r =>
      .ret (r.1 ∧ ¬ X.rel y.1.1 (X.extract r.2 r.2 y.1.1 y.1.2)))) ind ≤ _
    rw [serve_bind, wp_bind, wp_bind]
    exact wp_mono _ fun y => step_le X.rel X.verify (fun R => X.extract R R) S.PP
      (fun x π R h1 h2 => hX.2 x π R R h1 (fun _ _ h => h) h2) y.1.1 y.1.2 y.2
  refine h1.trans ?_
  obtain ⟨P₀, hcap, hle⟩ := derandomize S.PP _ (n + c) (fun _ => none) (Aggregate.calls_bind hP fun y => hX.1 y.1 y.2)
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
  rw [ENNReal.toReal_ofReal (val_nonneg _ _ _), val_empty]
  have hz := define_zero _ _ Unit 0 S N (fun _ _ => N.κ) P₀ one 0 (n + c) hM hN hM.last hcap mass_one
  have hlk := lucky_le_calls (luck := fun _ _ => N.κ) hN.1 (fun _ _ => le_rfl) hcap mass_one
  push_cast at hz hlk
  linarith

theorem yBound_mono (N : Nums) (q d h : ℕ) {x x' a e : ℝ} (hx : x ≤ x') (ha : 0 < a) (he : 0 < e) :
    yBound N q d h x a e ^ 2 ≤ yBound N q d h x' a e ^ 2 := by
  unfold yBound amp r0
  gcongr

theorem quantum_bound (hM : Meets S N) (hN : N.Ok) (hX : X.Fails c fun _ D => S.PP D) [AddCommGroup V] {a e : ℝ}
    (ha : 0 < a) (he : 0 < e) :
    Quantum.QExtracts X.system X.extract fun q d n => yBound N q d (n + c) ((n + c) * N.κ) a e ^ 2 := by
  intro W _ K P ψ q d n hP hψ
  obtain ⟨P₀, hcap, hle⟩ := derandomizeQ (fun _ D => S.PP D)
    (fun x => x.1.2 ∧ ¬ X.rel x.1.1.1 (X.extract x.2.1 x.2.2 x.1.1.1 x.1.1.2))
    (Quantum.andThen (fun y => X.verify y.1 y.2) P) q d (n + c) (Quantum.start ψ) (fun _ => none)
    (caps_andThen (fun y => hX.1 y.1 y.2) P q d n hP.2) (Quantum.held_empty _)
    (leaves_mono (leaves_andThen _ P _ _) fun x h2 hw hf => by
      rw [eq_true hf.1] at h2
      exact hX.2 _ _ _ _ h2 hw hf.2)
  rw [Quantum.total_start hψ, ENNReal.ofReal_one, one_mul] at hle
  rw [chance_eq]
  have hlk := lucky_le_calls (luck := fun _ _ => N.κ) hN.1 (fun _ _ => le_rfl) hcap hψ
  have hc := lift_counts hM (define_rows _ _ _ N hM hN) hN (fun _ _ => N.κ) (fun _ D' j _ h => hM.last D' j h)
    q (n + c) a e ha he
  have hb := ((core_measured hc P₀ ψ hcap hψ).trans (Iop.OracleEnd.core_le_yBound hN q d (n + c) ha he _)).trans
    (yBound_mono N q d (n + c) hlk ha he)
  push_cast at hb
  refine le_trans (ENNReal.toReal_le_of_le_ofReal (measuredFrom_nonneg _ _ _ _) (le_trans (le_of_eq ?_) hle)) hb
  exact wp_bind _ _ _

theorem Proof.compile : Compile := fun _ _ _ _ _ _ _ _ X _ hM hN hX =>
  ⟨classical_bound X hM hN hX, fun _ _ ha he => quantum_bound X hM hN hX ha he⟩

end Aggregate.Alone
