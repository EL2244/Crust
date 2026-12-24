import Sylvanite.Spec.QuantumTry
import Sylvanite.Spec.Math.Quantum.ThinMore
import Sylvanite.Spec.Math.Quantum.Via
import Sylvanite.Spec.QuantumTree
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Math.Quantum.Peek
/-! The thin extractor as an online extractor. It keeps the rest of the proof system's oracle in a
table of its own; this form serves the analysis only. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum
open Sylvanite.Comp hiding pure

namespace ProofSys.Thin
variable {St Ctx Wit Q₂ Y : Type} {P : ProofSys St Ctx Wit} (E : P.Thin) {R₂ : Q₂ → Type}
  {RY : Y → Type} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  {M : Reg (P.Q ⊕ Q₂)}

abbrev TD (E : P.Thin) : E.T → Type := fun _ => E.D

variable (R₂) in
/-- The register with the database of the inner inputs. -/
@[reducible] noncomputable def reg (M : Reg (P.Q ⊕ Q₂)) : Reg Q₂ :=
  (M.on ((E.carve (R₂ := R₂)).dom M)).withDb E.TD M.D.toRight

/-- The query when the outer inputs of the proof system are answered by `H`. -/
noncomputable def mixedAt (H : ∀ q, P.R q) (q : Query (SumR P.R R₂) M) :
    Mixed E.TD (M.on ((E.carve (R₂ := R₂)).dom M)) R₂ M.D.toRight where
  q H₂ := (E.carve.mixed (E.carve.dom_dom M) q).q (joinH H H₂)
  rgt := (Mixed.ofSum q).rgt
  same _ _ := rfl
  dom := (Mixed.ofSum q).dom
  reads G H₂ H₂' w h := q.reads _ _ w fun c e => by
    rcases c with c | c
    · rfl
    · exact h c (by simp [Mixed.ofSum, e])
  keeps G H₂ w := congrArg (Option.bind · _) (q.keeps _ w)

/-- Reads of the outer inputs, reads and measurements of the inner ones. -/
abbrev TQ := P.Q ⊕ (E.T ⊕ (Part E.TD → E.Tab))
abbrev TR : E.TQ → Type := SumR P.R (SumR (fun _ => Option E.D) fun _ => E.Tab)
def tcall (x : E.TQ) : Comp E.TQ E.TR (E.TR x) := ask (R := E.TR) x

variable (R₂ Y RY M) in
abbrev CP := CProg E.Tab E.TD R₂ (M.on ((E.carve (R₂ := R₂)).dom M)) M.D.toRight (Q₂ ⊕ Y) (SumR R₂ RY)

/-- These calls when the outer inputs are answered by `H`. -/
noncomputable def tAt (H : ∀ q, P.R q) : ∀ x : E.TQ, Log E.T E.TD → E.CP Y R₂ RY M (E.TR x × Log E.T E.TD)
  | .inl q, L => pure (H q, L)
  | .inr (.inl t), L => peekC t L
  | .inr (.inr g), L => (·, L) <$> cop (.meas g L)

noncomputable abbrev own (q : P.Q) := E.tryOwn (fun q => E.tcall (.inl q)) (fun t => E.tcall (.inr (.inl t))) q
abbrev chk (st ctx π) := E.tryCheck (fun q => E.tcall (.inl q)) (fun t => E.tcall (.inr (.inl t)))
  (fun g => E.tcall (.inr (.inr g))) st ctx π

/-- One call, when the outer inputs are answered by `H`. -/
noncomputable def stepAt (H : ∀ q, P.R q) (ctx : St → Ctx) :
    ∀ x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y, Log E.T E.TD × Bool →
    Prog R₂ (E.reg R₂ M) (Q₂ ⊕ Y) (SumR R₂ RY)
      (SumR OpR (P.VR R₂ Y RY (Option Wit)) x × (Log E.T E.TD × Bool))
  | .inl (.act I), t => (·, t) <$> ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY))
      (.inl (.act (@Instr.onLeft _ _ _ _ _ _ (Classical.decEq _) _ (Reg.dec _) (Equiv.refl _) I)))
  | .inl (.query q), t => (·, t) <$> CProg.run (β := E.Tab) (do
      cop (.swap t.1 (E.mixedAt H q))
      cop (.oracle t.1 (E.mixedAt H q))
      cop (.swap t.1 (E.mixedAt H q)))
  | .inr (.inl (.inl q)), t => (fun o => (o.1.1, o.2, t.2 && o.1.2)) <$>
      CProg.run ((E.own q).sim (E.tAt H) t.1)
  | .inr (.inl (.inr q)), t => (·, t) <$>
      ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inl q))
  | .inr (.inr (.inl v)), t => (fun o => (o.1.join, o.2, t.2 && o.1.isSome)) <$>
      CProg.run ((E.chk v.1 (ctx v.1) v.2).sim (E.tAt H) t.1)
  | .inr (.inr (.inr y)), t => (·, t) <$>
      ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inr y))

/-- The calls with the outer inputs as an oracle. -/
noncomputable def tO : ∀ x : E.TQ, Log E.T E.TD →
    Comp ((Op R₂ (E.reg R₂ M) ⊕ (Q₂ ⊕ Y)) ⊕ P.Q) (SumR (SumR OpR (SumR R₂ RY)) P.R)
      (E.TR x × Log E.T E.TD)
  | .inl q, L => (·, L) <$> liftR (ask q)
  | x, L => liftL (E.tAt (fun _ => Classical.arbitrary _) x L).run

noncomputable def stepO (ctx : St → Ctx) :
    ∀ x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y, Log E.T E.TD × Bool →
    Comp ((Op R₂ (E.reg R₂ M) ⊕ (Q₂ ⊕ Y)) ⊕ P.Q) (SumR (SumR OpR (SumR R₂ RY)) P.R)
      (SumR OpR (P.VR R₂ Y RY (Option Wit)) x × (Log E.T E.TD × Bool))
  | .inl (.query q), t => liftR (readAll ask M.left.D.toList) >>= fun H =>
      liftL (E.stepAt H ctx (.inl (.query q)) t)
  | .inr (.inl (.inl q)), t => (fun o => (o.1.1, o.2, t.2 && o.1.2)) <$> (E.own q).sim E.tO t.1
  | .inr (.inr (.inl v)), t => (fun o => (o.1.join, o.2, t.2 && o.1.isSome)) <$>
      (E.chk v.1 (ctx v.1) v.2).sim E.tO t.1
  | x, t => liftL (E.stepAt (fun _ => Classical.arbitrary _) ctx x t)

/-- One call, with the table of the outer inputs. -/
noncomputable def step' (ctx : St → Ctx) :
    ∀ x : Op (SumR P.R R₂) M ⊕ P.VQ Q₂ Y, (Log E.T E.TD × Bool) × P.L →
    Prog R₂ (E.reg R₂ M) (Q₂ ⊕ Y) (SumR R₂ RY)
      (SumR OpR (P.VR R₂ Y RY (Option Wit)) x × ((Log E.T E.TD × Bool) × P.L))
  | .inr (.inl (.inr q)), t => (·, t) <$>
      ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inl q))
  | .inr (.inr (.inr y)), t => (·, t) <$>
      ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY)) (.inr (.inr y))
  | .inl (.act I), t => (·, t) <$> ask (Q := _ ⊕ (Q₂ ⊕ Y)) (R := SumR OpR (SumR R₂ RY))
      (.inl (.act (@Instr.onLeft _ _ _ _ _ _ (Classical.decEq _) _ (Reg.dec _) (Equiv.refl _) I)))
  | x, t => (fun o => (o.1.1, o.1.2, o.2)) <$> (E.stepO ctx x t.1).sim (keepL P.ro) t.2

variable (R₂ Y RY) in
/-- **The extractor.** -/
noncomputable def qext : P.QExt R₂ Y RY where
  reg := E.reg R₂
  τ := (Log E.T E.TD × Bool) × P.L
  init := (([], true), [])
  ok t := t.1.2
  step ctx _ := E.step' ctx

theorem onLeft_refl (A : Matrix M.W M.W ℂ) : @onLeft _ _ (E.reg R₂ M).W (Classical.decEq _)
    (Equiv.refl _) A = onDb (M := M.on ((E.carve (R₂ := R₂)).dom M)) E.TD A := by
  ext v w
  simp only [onLeft, onDb, Matrix.of_apply]
  congr

theorem commutes_at_query (H ctx) (q : Query (SumR P.R R₂) M) (t) {A} (h : (Op.query q).Commutes A) :
    (E.stepAt (RY := RY) H ctx (.inl (.query q)) t).Commutes (onDb (M := M.on _) E.TD A) := by
  have m : (E.mixedAt H q).Commutes A := ⟨fun _ => ⟨fun _ => h.1 _,
    fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩,
    fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩
  simp only [stepAt, CProg.run_bind]
  refine Prog.Commutes.map (.bind ?_ fun _ => .bind ?_ fun _ => ?_) _ <;> erw [CProg.run_cop]
  exacts [COp.swap_commutes m _, COp.oracle_commutes m _, COp.swap_commutes m _]

theorem keepL_liftL {X Z γ τ : Type} {RX : X → Type} {RZ : Z → Type}
    (h : ∀ z, τ → PMF (RZ z × τ)) (c : Comp X RX γ) (L) :
    (liftL c).sim (keepL h) L = (·, L) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

theorem commutes_tO {γ} (c : Comp E.TQ E.TR γ) (L L' A) : Prog.Commutes (onDb (M := M.on _) E.TD A)
    ((c.sim (E.tO (R₂ := R₂) (RY := RY) (M := M)) L).sim (keepL P.ro) L') := by
  rw [sim_sim]
  refine (Prog.Commutes.sim (fun x s => Prog.Commutes.map ?_ _) _ _).map _
  rcases x with q | t | e
  · exact .sample _ _ fun _ => .pure _
  · simp only [tO, keepL_liftL, tAt, peekC, CProg.run_map]
    exact ((AP.compile_commutes _ _).map _).map _
  · simp only [tO, keepL_liftL, tAt, CProg.run_map]
    erw [CProg.run_cop]; exact ((COp.meas_commutes e _).map _).map _

noncomputable def qext_physical : (E.qext Y R₂ RY).Physical where
  Z M := Db E.TD (M.on ((E.carve (R₂ := R₂)).dom M))
  decZ _ := Classical.decEq _
  e _ := Equiv.refl _
  z₀ _ _ := none
  init_eq _ _ := by simp only [qext, start]; congr
  act _ _ _ _ := rfl
  query ctx M q t A h := by
    erw [E.onLeft_refl]
    refine Prog.Commutes.map ?_ _
    simp only [stepO, sim_bind, keepL_liftL]
    refine Prog.Commutes.bind ?_ fun o => (E.commutes_at_query _ ctx q _ h).map _
    rw [liftR, sim_subst]
    exact .sim (fun _ _ => .sample _ _ fun _ => .pure _) _ _
  call ctx M x t A := by
    erw [E.onLeft_refl]
    rcases x with (q | q) | v | y
    · refine Prog.Commutes.map ?_ _
      simp only [stepO, sim_map]; exact (E.commutes_tO ..).map _
    · exact (Prog.Commutes.askCall _).map _
    · refine Prog.Commutes.map ?_ _
      simp only [stepO, sim_map]; exact (E.commutes_tO ..).map _
    · exact (Prog.Commutes.askCall _).map _

end ProofSys.Thin
end Sylvanite
