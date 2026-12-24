import Sylvanite.Spec.Uc.QMixSim
import Sylvanite.Spec.Uc.QSim
import Sylvanite.Spec.Math.Quantum.Phys
import Sylvanite.Spec.Lemmas.Math.Quantum.LocalMore
import Sylvanite.Spec.Math.Quantum.ChainImpl
/-! Parts from which the physical simulator for mixed keys is put together. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Matrix Sylvanite.Comp
variable {Q Q' Q'' P X Y Y' G : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {RP : P → Type}
  {RX : X → Type} {RY : Y → Type} {RY' : Y' → Type} {RG : G → Type}

/-- A transformer that may work on its own register before an instrument. -/
structure Wired (R : Q → Type) (R' : Q' → Type) (M : Reg Q) (X : Type) (RX : X → Type) (Y : Type)
    (RY : Y → Type) extends Phys R R' M X RX Y RY where
  wake : σ → Prog R' reg Y RY σ
  wake_local : ∀ s K, (wake s).Commutes (onLeft e K)

noncomputable def Wired.comp {M : Reg Q} (V : Wired R R' M X RX Y RY) (Ψ : Phys R' R'' V.reg Y RY Y' RY') :
    Wired R R'' M X RX Y' RY' :=
  { V.toPhys.comp Ψ with
    wake := fun s => (V.wake s.1).sim Ψ.step s.2
    wake_local := fun s K => by
      refine (V.toPhys.onLeft_comp Ψ K).symm ▸ Ψ.sim_local (V.wake_local s.1 K) _ }

/-! ### A transformer beside a second oracle that it leaves alone -/

section
variable [∀ q, Nonempty (R q)] [∀ q, Nonempty (R' q)] [∀ p, Nonempty (RP p)] {M : Reg (Q ⊕ P)}

def onRight (o : Option (Q ⊕ P)) : Bool := o.any Sum.isRight

/-- The query on the basis states that do not read the second oracle. -/
noncomputable def Query.first (q : Query (SumR R RP) M) : Query R M.left where
  at' w := (q.at' w).bind Sum.getLeft?
  σ H := q.onB (!onRight ·) (joinH H fun _ => Classical.arbitrary _)
  dom := (q.left fun _ => Classical.arbitrary _).dom
  reads H H' w h := q.onB_reads _ fun _ c e => by
    rcases c with c | c
    · exact h c (by simp [e])
    · rfl
  keeps H w := by rw [q.at_onB]

/-- The permutation of the other basis states. -/
noncomputable def Query.second (q : Query (SumR R RP) M) (H : ∀ p, RP p) : Equiv.Perm M.W :=
  q.onB onRight (joinH (fun _ => Classical.arbitrary _) H)

variable [DecidableEq Q'] [DecidableEq P] (Φ : Phys R R' M.left X RX Y RY)

@[reducible] def Phys.wide : Reg (Q' ⊕ P) where
  W := Φ.reg.W
  D := Φ.reg.D.disjSum M.D.toRight
  init := Φ.reg.init

def Phys.widen (q : Query R' Φ.reg) : Query (SumR R' RP) Φ.wide where
  at' w := (q.at' w).map .inl
  σ H := q.σ fun c => H (.inl c)
  dom w c h := by
    obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Finset.inl_mem_disjSum.2 (q.dom _ _ e)
  reads H H' w h := q.reads _ _ w fun c e => h _ (by simp [e])
  keeps H w := by rw [q.keeps]

noncomputable def Phys.rest (q : Query (SumR R RP) M) : Query (SumR R' RP) Φ.wide where
  at' w := ((q.at' (Φ.e w).1).bind Sum.getRight?).map .inr
  σ H := (Φ.e.trans ((q.second fun p => H (.inr p)).prodCongr (.refl _))).trans Φ.e.symm
  dom w c h := by
    rcases e : q.at' (Φ.e w).1 with _ | c' | c' <;> simp [e] at h
    subst h
    exact Finset.inr_mem_disjSum.2 (by simpa using q.dom _ _ e)
  reads H H' w h := congrArg (fun a => Φ.e.symm (a, (Φ.e w).2)) (q.onB_reads _ fun _ c e => by
    rcases c with c | c
    · rfl
    · exact h _ (by rw [show q.at' (Φ.e w).1 = _ from e]; rfl))
  keeps H w := by simp [Query.second, q.at_onB]

/-- A program of the transformer, on the wider oracle. -/
def Phys.lift {α} (c : Prog R' Φ.reg Y RY α) : Prog (SumR R' RP) Φ.wide (Y ⊕ G) (SumR RY RG) α :=
  c.subst fun
    | .inl (.act I) => ask (Q := Op _ Φ.wide ⊕ _) (R := SumR OpR (SumR RY RG)) (.inl (.act I))
    | .inl (.query q) => ask (Q := Op _ Φ.wide ⊕ _) (R := SumR OpR (SumR RY RG)) (.inl (.query (Φ.widen q)))
    | .inr y => ask (Q := Op _ Φ.wide ⊕ _) (R := SumR OpR (SumR RY RG)) (.inr (.inl y))

theorem Phys.lift_local {α} {c : Prog R' Φ.reg Y RY α} {K} (h : c.Commutes K) :
    Prog.Commutes (M := Φ.wide) K (Φ.lift (RP := RP) (RG := RG) c) := by
  induction h with
  | pure a => exact .pure _
  | op o k ho _ ih =>
    cases o with
    | act I => exact .op (M := Φ.wide) (.act I) _ ho ih
    | query q => exact .op (.query (Φ.widen q)) _ ⟨fun H => ho.1 _, fun v w e => congrArg (Option.map _) (ho.2 v w e)⟩ ih
  | call y k _ ih => exact .call _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

omit [∀ q, Nonempty (R q)] [∀ p, Nonempty (RP p)] [DecidableEq P] in
theorem Query.onB_commutes {q : Query (SumR R RP) M} {K} (h : (Op.query q).Commutes K) (p H v w) :
    K (q.onB p H v) (q.onB p H w) = K v w := by
  by_cases e : q.at' v = q.at' w
  · rw [q.onB_apply, q.onB_apply, e]; split_ifs
    exacts [h.1 .., rfl]
  · rw [not_not.1 (mt (h.2 v w) e), not_not.1 (mt (h.2 _ _) (by rwa [q.at_onB, q.at_onB]))]

variable (G RG) in
noncomputable def Phys.beside : Phys (SumR R RP) (SumR R' RP) M (X ⊕ G) (SumR RX RG) (Y ⊕ G) (SumR RY RG) where
  Z := Φ.Z
  reg := Φ.wide
  e := Φ.e
  z₀ := Φ.z₀
  init_eq := Φ.init_eq
  σ := Φ.σ
  init := Φ.init
  query q s := Φ.lift (Φ.query q.first s) >>= fun s => (fun _ => s) <$>
    ask (Q := Op _ Φ.wide ⊕ _) (R := SumR OpR (SumR RY RG)) (.inl (.query (Φ.rest q)))
  call
    | .inl x, s => Φ.lift (Φ.call x s)
    | .inr g, s => (·, s) <$> ask (Q := Op _ Φ.wide ⊕ _) (R := SumR OpR (SumR RY RG)) (.inr (.inr g))
  query_local q s K h := (Φ.lift_local (Φ.query_local q.first s K
      ⟨fun _ v w => Query.onB_commutes h (!onRight ·) _ v w, fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩)).bind
    fun _ => (Prog.Commutes.askOp (o := .query (Φ.rest q)) ⟨fun H v w => by
      simp [Phys.rest, onLeft, Query.second, Query.onB_commutes h], fun v w e => by
      have := h.2 _ _ fun e' => e (ite_eq_right_iff.2 fun _ => e')
      simp only [Phys.rest, this]⟩).map _
  call_local
    | .inl x, s, K => Φ.lift_local (Φ.call_local x s K)
    | .inr _, _, _ => (Prog.Commutes.askCall _).map _
end

theorem Prog.Commutes.liftR {M : Reg Q} {K α} (c : Comp Y RY α) :
    Prog.Commutes (R := R) (M := M) K (liftR c) := by
  induction c with
  | pure a => exact .pure _
  | query y k ih => exact .call _ _ ih
  | sample p k ih => exact .sample _ _ ih

/-! ### An oracle that is kept in a table -/

variable {Q₁ Q₂ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} [DecidableEq Q₁] [DecidableEq Q₂]
  [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

theorem onLeft_unit {W : Type} (K : Matrix W W ℂ) : onLeft (Equiv.prodUnique W Unit).symm K = K := by
  ext v w; simp [onLeft]

/-- The calls `X` name inputs `inp x` of the oracle, which is read as `S` says; `hash` reads `R₁`. -/
noncomputable def Local.phys (S : Local R R₁ R₂) (M : Reg Q) (inp : X → Q) (hash : ∀ q, Comp G RG (R₁ q)) :
    Phys R R₁ M (X ⊕ G) (SumR (fun x => R (inp x)) RG) G RG where
  Z := Unit
  reg := S.reg M
  e := (Equiv.prodUnique _ _).symm
  z₀ := ()
  init_eq _ := rfl
  σ := Log Q₂ R₂
  init := []
  query q L := .sample ((readAll ask (M.D.biUnion S.side).toList).run (ro (unif R₂)) L) fun o =>
    (fun _ => o.2) <$> ask (Q := Op R₁ (S.reg M) ⊕ G) (R := SumR OpR RG) (.inl (.query (S.query q o.1)))
  call
    | .inl x, L => liftR ((S.cl (inp x) L).subst hash)
    | .inr g, L => (·, L) <$> ask (Q := Op R₁ (S.reg M) ⊕ G) (R := SumR OpR RG) (.inr g)
  query_local q L K h := by
    rw [onLeft_unit]
    exact .sample _ _ fun o => (Prog.Commutes.askOp (M := S.reg M) (o := .query (S.query q o.1))
      ⟨fun _ => h.1 _, fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩).map _
  call_local
    | .inl _, _, _ => .liftR _
    | .inr _, _, _ => (Prog.Commutes.askCall _).map _

end Sylvanite.Quantum

namespace Sylvanite.Final.Uc
open Quantum Model
variable {Q O Ω C N Leak : Type} {R : Q → Type} {RΩ : Ω → Type} {RC : C → Type} {M : Reg Q}

/-- A simulator's classical calls. -/
abbrev YQ (Q : Type) := (Q ⊕ Point) ⊕ Triple

def _root_.Sylvanite.Quantum.Wired.qsim
    (V : Wired R (XR R O) M (Q ⊕ SimQ) (SumR R (SimQ.Ans Leak)) (YQ Q) (YR R O)) : QSim R O M Leak :=
  { V with }

/-- An engine as a quantum program, with a private oracle `Ω` and further calls `C`. -/
abbrev Open (R : Q → Type) (O : Type) (RΩ : Ω → Type) (RC : C → Type) (M : Reg Q) (Leak : Type) :=
  Wired R (SumR RΩ (XR R O)) M ((Q ⊕ SimQ) ⊕ Note) (SumR (SumR R (SimQ.Ans Leak)) fun _ => Unit)
    (C ⊕ YQ Q) (SumR RC (YR R O))

variable [DecidableEq Q] {S : Scheme Q R Leak} (D : Dummy S) {Q' Y : Type} {R' : Q' → Type} {RY : Y → Type}

/-- `Mix.simulator` in front of a physical engine. -/
noncomputable def Mix.wired (u : ℕ) (V : Wired R R' M ((Q ⊕ SimQ) ⊕ Note)
    (SumR (SumR R (SimQ.Ans Leak)) fun _ => Unit) Y RY) :
    Wired R R' M (Q ⊕ SimQ) (SumR R (SimQ.Ans Leak)) Y RY :=
  { V with
    σ := Mix.Booted D × V.σ
    init := ((none, {}), V.init)
    wake := fun s => (Mix.boot u s.1.1).sim V.call s.2 >>= fun o => ((some o.1, s.1.2), ·) <$> V.wake o.2
    query := fun q s => (Mix.boot u s.1.1).sim V.call s.2 >>= fun o =>
      ((some o.1, s.1.2), ·) <$> V.query (overQuery s.1.2.patch q) o.2
    call := fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> (Mix.fronted D u q s.1).sim V.call s.2
    wake_local := fun _ K => (Prog.Commutes.sim (V.call_local · · K) ..).bind fun _ => (V.wake_local _ K).map _
    query_local := fun q _ K h => (Prog.Commutes.sim (V.call_local · · K) ..).bind fun _ =>
      (V.query_local (overQuery _ q) _ K
        ⟨fun _ => h.1 _, fun v w e => congrArg (Option.filter _) (h.2 v w e)⟩).map _
    call_local := fun _ _ K => (Prog.Commutes.sim (V.call_local · · K) ..).map _ }

end Sylvanite.Final.Uc
