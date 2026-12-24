import Block.Proof.Core.Base
import Block.Sets.Statement
import Block.Sets.Proof.Core.Plan
import Common.Tools.Prog
import Common.Hops.Proof.LawVia
import Moulin.Proof.CoverAlgebra
/-! # Tools for the steps of the core's proof -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {α β : Type} (O : Table) (Q : Caps)

/-! ## Programs at a fixed table -/
/-- The pick on a given matrix and `μ`. -/
theorem fix_pick (p : Fin 8192 → Digits) (mu : Bytes) :
    fixed O (BlockSigner.pick U.D p (call <| Oracle.hash ·) mu) = PMF.pure (pickedAt O p mu) := by
  unfold BlockSigner.pick pickedAt; split_ifs
  · rfl
  rw [fix_bind, fix_each O _ (fun j => take 48 (O (.hash (BlockSigner.point p mu j)))) fun j => by rw [fix_map, fix_call, PMF.pure_map],
    PMF.pure_bind, fix_bind, fix_each O _ (fun j => sampleInBall (O (.hash (take 48 (O (.hash (BlockSigner.point p mu j))))))) fun j => by
      rw [fix_map, fix_call, PMF.pure_map], PMF.pure_bind, fix_pure]
theorem fix_pickOn {sid : ℕ} (key : Key) (msg : Bytes) (w : Digits) : fixed O (pickOn sid call key msg w) = PMF.pure (pickAt O sid key msg w) := by
  rw [pickOn, fix_bind, fix_call, PMF.pure_bind, fix_bind, fix_digest, PMF.pure_bind, pick, fix_pick]; rfl

/-! ## The simulator's programs on the signer -/
/-- A program of the simulator, run on the signer with the key `s` from the state `σ`. -/
def srv (s : Pair) (p : Boxed α) (σ : BlockSigner.State) : PMF (α × BlockSigner.State) :=
  fixed O (p.serve (BlockSigner.answer U.D U.R (signer Q) s) σ)
variable (s : Pair) (σ : BlockSigner.State)
theorem srv_pure (a : α) : srv O Q s (pure a) σ = PMF.pure (a, σ) := rfl
theorem srv_bind (p : Boxed α) (f : α → Boxed β) : srv O Q s (p >>= f) σ = (srv O Q s p σ).bind fun r => srv O Q s (f r.1) r.2 := by
  rw [srv, serve_seq, fix_bind]; rfl
theorem srv_map (f : α → β) (p : Boxed α) : srv O Q s (f <$> p) σ = (srv O Q s p σ).map fun r => (f r.1, r.2) := by
  rw [srv, serve_map, fix_map]; rfl
theorem srv_sample (p : PMF α) : srv O Q s (sample p) σ = p.map (·, σ) := by rw [srv, serve_sample, fix_map, fix_sample]
theorem srv_call (x : BlockSigner.Call) : srv O Q s (call x) σ = fixed O (BlockSigner.answer U.D U.R (signer Q) s x σ) := by
  rw [srv, serve_call]
theorem srv_via (z : Oracle) : srv O Q s (viaBox z) σ = PMF.pure (O z, σ) := rfl
theorem srv_each {n : ℕ} (f : Fin n → Boxed α) (v : Fin n → α) (h : ∀ i, srv O Q s (f i) σ = PMF.pure (v i, σ)) :
    srv O Q s (each n f) σ = PMF.pure (v, σ) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, σ)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, srv_bind, h, PMF.pure_bind, srv_bind, ih _ (fun i => v i.succ) fun i => h _, PMF.pure_bind, srv_pure]
    exact congrArg (fun x => PMF.pure (x, σ)) (Fin.cons_self_tail v)
theorem srv_pick (p : Fin 8192 → Digits) (mu : Bytes) :
    srv O Q s (BlockSigner.pick U.D p (viaBox <| .hash ·) mu) σ = PMF.pure (pickedAt O p mu, σ) := by
  unfold BlockSigner.pick pickedAt; split_ifs
  · rfl
  rw [srv_bind, srv_each O Q s σ _ _ fun j => by rw [srv_map, srv_via, PMF.pure_map], PMF.pure_bind,
    srv_bind, srv_each O Q s σ _ _ fun j => by rw [srv_map, srv_via, PMF.pure_map], PMF.pure_bind, srv_pure]
theorem srv_pickOn {sid : ℕ} (key : Key) (msg : Bytes) (w : Digits) :
    srv O Q s (pickOn sid viaBox key msg w) σ = PMF.pure (pickAt O sid key msg w, σ) := by
  rw [pickOn, srv_bind, srv_via, PMF.pure_bind, srv_bind, digest, srv_bind, srv_via, PMF.pure_bind, srv_bind, srv_via, PMF.pure_bind,
    srv_pure, PMF.pure_bind, pick, srv_pick, pickAt]
theorem srv_checkValue (ok : Prop) : srv O Q s (checkValue ok) σ = (if ok then PMF.pure 0 else unif F).map (·, σ) := by
  unfold checkValue; split_ifs
  · rw [srv_pure, PMF.pure_map]
  · rw [srv_sample]
theorem both_eq (x : Call) (J : Joint) : both O Q x J =
    (srv O Q J.s (simulate Q x (J.p, J.n)) J.box).map fun r => (r.1.1, ⟨r.1.2.1, r.1.2.2, J.s, r.2⟩) := rfl

/-! ## Agreement -/
/-- A bound against the mean over the noise holds against `after`. -/
theorem le_after {G : α × Public × Secrets → ℝ≥0∞} (h : Fair G) (ν sid) (r : α × Joint) :
    mean (unif (F × Noise)) (fun e => G (r.1, r.2.p, r.2.plus O e.1 (update ν sid e.2))) ≤ after O G ν sid r := by
  unfold after; split_ifs; exacts [mean_le_one _ fun _ => h.le _, le_rfl]
/-- A call that both sides refuse. -/
theorem couples_of_refused {x : Call} (J : Joint) (ν) {G : x.Reply × Public × Secrets → ℝ≥0∞} (h : Fair G) (a : x.Reply)
    (hr : ∀ u, real O Q x (J.p, u) = PMF.pure (a, J.p, u)) (hb : both O Q x J = PMF.pure (a, J)) :
    mean (unif (F × Noise)) (fun e => mean (real O Q x (J.p, J.plus O e.1 (update ν x.sid e.2))) G) ≤
      mean (both O Q x J) (after O G ν x.sid) + cost Q J.p x * unit := by
  simp only [hr, hb, mean_pure]
  exact (le_after O h ν x.sid (a, J)).trans le_self_add
end Block.Sets.Core
