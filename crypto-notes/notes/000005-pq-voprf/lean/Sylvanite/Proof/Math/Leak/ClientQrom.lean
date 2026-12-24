import Sylvanite.Proof.Math.Leak.ClientNear
import Sylvanite.Proof.Math.Leak.ClientUnravel
import Sylvanite.Proof.Math.Quantum.ClientKeep
import Sylvanite.Proof.Math.Quantum.ClientDefs
import Sylvanite.Proof.Math.Quantum.ZkDefs
/-! `Near` and `Focus` in the quantum random-oracle model. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Leak
open Quantum Seeds Final
open Sylvanite.Comp hiding pure bind

section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α β : Type} {M : Reg Q}

theorem sim_hon (c : Comp Q R α) (L) :
    (Quantum.hon (M := M) c).sim co L = c.sim (fun q => co (M := M) (.inr (.ask q))) L := by
  simp only [Quantum.hon, inGame, reads, sim_subst, askP, sim_ask]

theorem qle_of_RC {ε TL TK} {c c' : Comp Q R α} (e : RC ε c c') :
    QLe (M := M) all ε TL TK (Quantum.hon c) (Quantum.hon c') := fun γ K _ g hg L ψ _ => by
  rw [cval_bind, cval_bind, sim_hon, sim_hon]
  exact wp_le_of_RC (R := R) (h := fun q => co (M := M) (.inr (.ask q)))
    (fun q L => co_sub (.inr (.ask q)) L) e (fun o φ => cval_le _ hg _ φ) L ψ

theorem qhon_bind (c : Comp Q R α) (k : α → Comp Q R β) :
    Quantum.hon (M := M) (c >>= k) = Quantum.hon c >>= fun a => Quantum.hon (k a) := by
  simp only [Quantum.hon, inGame, reads, subst_bind]

theorem qhon_cost {c : Comp Q R α} {n} (h : c.QBound n) :
    (Quantum.hon (M := M) c).Cost (wq all) n :=
  Cost.subst (w := fun _ => 1) (fun x => (Cost.ask _).mono (by
    cases x <;> simp only [wq, weight] <;> split_ifs <;> simp))
    (Cost.subst (w' := fun _ => 1) (fun _ => Cost.ask _) h)

variable (Q R) in
/-- Closeness before every quantum continuation, on every register. -/
def Near.qrom : Near Q R where
  rel δ TL TK c c' := ∀ M : Reg Q, QCC (M := M) all δ TL TK (Quantum.hon c) (Quantum.hon c')
  ofRC e _ := ⟨qle_of_RC e, qle_of_RC e.symm⟩
  trans e e' M := (e M).trans (e' M)
  mono e le h h' M := QCC.mono
    ⟨fun γ K hK g hg L ψ hs => (e M).1 γ K (fun a => (hK a).mono h') g hg L ψ (hs.mono h),
      fun γ K hK g hg L ψ hs => (e M).2 γ K (fun a => (hK a).mono h') g hg L ψ (hs.mono h)⟩ le
  left e hf M := by
    rw [qhon_bind, qhon_bind]; exact (e M).left fun a => qhon_cost (hf a)
  right hc e M := by
    rw [qhon_bind, qhon_bind]; exact QCC.right (qhon_cost hc) fun a => e a M
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

variable (C N) in
/-- The queries of the client's proofs among all queries. -/
def clPart : Emb N.cl.R (TR C N) where
  dec
    | .inr (.inl (.inr (.inl q))) => some ⟨q, .refl _⟩
    | _ => none
  inj := by
    rintro (q | (q | q | q) | q) (q' | (q' | q' | q') | q') a a' h h' e <;> cases h <;> cases h'
    cases e; rfl

noncomputable def Focus.qrom (M : Reg (TQ C N)) :
    Focus (qrom (TR C N) M) (Near.qrom N.cl.Q N.cl.R) where
  τ := Log (TQ C N) (TR C N)
  down := (clPart C N).keep.cl
  cost := (clPart C N).keep.cl_cost
  own c t := by
    induction c with
    | pure a => rfl
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
    | query q k ih =>
      refine (sim_query ..).trans ?_
      erw [(clPart C N).keep_cl (q := .inr (.inl (.inr (.inl q)))) (a := ⟨q, .refl _⟩) rfl]
      exact congrArg (Comp.query q) (funext ih)
  close hh hh' e _ _ _ _ hA hn hm hB s :=
    (clPart C N).keep.serve_close (clPart C N).keep_law hh hh' (fun g s L => e g s L _) hA hn hm hB s

end Sylvanite.Leak
