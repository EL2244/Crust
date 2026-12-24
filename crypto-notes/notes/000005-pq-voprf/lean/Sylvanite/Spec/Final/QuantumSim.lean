import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Final.Poprf
/-!
POPRF simulators for quantum adversaries. Such a simulator is a quantum program on the adversary's
register joined with one of its own. It forwards the adversary's instruments unchanged. While it
answers a query it acts on the adversary's register only through the algebra that the query's
permutations and input measurement generate; for `Query.std` with XOR, that is reading the input
and shifting the answer. It can query the random function of a corrupt key in superposition. The
simulator sees which query is made and, through `wake`, when an instrument is applied but not
which. It is not bounded here, and is named in each theorem.
-/
open Matrix
namespace Sylvanite.Quantum
variable {Q Q' Y : Type} {R : Q → Type} {R' : Q' → Type} {RY : Y → Type} {M : Reg Q} {M' : Reg Q'}

/-- `K` commutes with the operation: with each Kraus operator, or with each permutation that the
query can apply and with the measurement of the input that it reads. -/
def Op.Commutes (K : Matrix M.W M.W ℂ) : Op R M → Prop
  | .act I => ∀ i, K * I.K i = I.K i * K
  | .query q => (∀ H v w, K (q.σ H v) (q.σ H w) = K v w) ∧ ∀ v w, K v w ≠ 0 → q.at' v = q.at' w

/-- `K` commutes with every operation of the program. -/
inductive Prog.Commutes (K : Matrix M.W M.W ℂ) {α : Type} : Prog R M Y RY α → Prop
  | pure (a) : Commutes K (.pure a)
  | op (o k) : o.Commutes K → (∀ r, Commutes K (k r)) → Commutes K (.query (.inl o) k)
  | call (y k) : (∀ r, Commutes K (k r)) → Commutes K (.query (.inr y) k)
  | sample {β : Type} (p : PMF β) (k) : (∀ b, Commutes K (k b)) → Commutes K (.sample p k)

theorem Prog.Commutes.bind {K : Matrix M.W M.W ℂ} {α β : Type} {c : Prog R M Y RY α}
    {f : α → Prog R M Y RY β} (h : c.Commutes K) (hf : ∀ a, (f a).Commutes K) :
    (c >>= f).Commutes K := by
  induction h with
  | pure a => exact hf a
  | op o k h _ ih => exact .op o _ h ih
  | call y k _ ih => exact .call y _ ih
  | sample p k _ ih => exact .sample p _ ih

theorem Prog.Commutes.map {K : Matrix M.W M.W ℂ} {α β : Type} {c : Prog R M Y RY α}
    (h : c.Commutes K) (f : α → β) : (f <$> c).Commutes K := h.bind fun _ => .pure _

/-- `K ⊗ 1` on a basis that is a product. -/
def onLeft {W Z W' : Type} [DecidableEq Z] (e : W' ≃ W × Z) (K : Matrix W W ℂ) : Matrix W' W' ℂ :=
  Matrix.of fun v w => if (e v).2 = (e w).2 then K (e v).1 (e w).1 else 0

/-- `I ⊗ 1`. -/
def Instr.onLeft {W Z W' : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Fintype W']
    [DecidableEq W'] (e : W' ≃ W × Z) (I : Instr W) : Instr W' where
  n := I.n
  K i := Quantum.onLeft e (I.K i)
  sum := by
    ext v w
    have h := congrFun (congrFun I.sum (e v).1) (e w).1
    simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, one_apply] at h ⊢
    simp only [← e.symm.sum_comp, Fintype.sum_prod_type, Quantum.onLeft, of_apply,
      Equiv.apply_symm_apply, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
    by_cases hz : (e v).2 = (e w).2
    · simp only [hz, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← ite_and, and_self, h]
      have : v = w ↔ (e v).1 = (e w).1 := ⟨fun h => h ▸ rfl, fun h => e.injective (Prod.ext h hz)⟩
      simp only [this]
    · have : v ≠ w := fun h => hz (h ▸ rfl)
      have h' : ∀ z, ¬ (z = (e w).2 ∧ z = (e v).2) := fun z h => hz (h.2.symm.trans h.1)
      simp [this, ← ite_and, h']

end Sylvanite.Quantum

namespace Sylvanite.Final
open Quantum Model
variable {Q Q' : Type} (R : Q → Type) (R' : Q' → Type)

/-- The simulator's own random oracle and the random function. -/
abbrev SimR : Q' ⊕ Triple → Type := SumR R' fun _ => Option Bytes

instance [∀ q, Nonempty (R' q)] (q : Q' ⊕ Triple) : Nonempty (SimR R' q) := by
  cases q <;> infer_instance

/-- A simulator for adversaries with register `M`. -/
structure QSim (M : Reg Q) (Leak : Type) where
  /-- The joint register is the adversary's times `Z`, and starts in a product state. -/
  Z : Type
  [finZ : Fintype Z] [decZ : DecidableEq Z]
  reg : Reg (Q' ⊕ Triple)
  e : reg.W ≃ M.W × Z
  z₀ : Z
  init_eq : ∀ w, reg.init.1 w = if (e w).2 = z₀ then M.init.1 (e w).1 else 0
  σ : Type
  init : σ
  /-- The keys whose random functions its superposition queries read, as they stood before the
  call. Naming a key that is not corrupt only spends tickets. -/
  corrupt : σ → List ℕ
  /-- Work on its own register before an instrument of the adversary. -/
  wake : σ → Prog (SimR R') reg (Q' ⊕ Triple) (SimR R') σ
  query : Query R M → σ → Prog (SimR R') reg (Q' ⊕ Triple) (SimR R') σ
  call : ∀ q : Q ⊕ SimQ, σ →
    Prog (SimR R') reg (Q' ⊕ Triple) (SimR R') (SumR R (SimQ.Ans Leak) q × σ)
  wake_local : ∀ s K, (wake s).Commutes (onLeft e K)
  query_local : ∀ q s K, (Op.query q).Commutes K → (query q s).Commutes (onLeft e K)
  call_local : ∀ q s K, (call q s).Commutes (onLeft e K)
attribute [instance] QSim.finZ QSim.decZ

/-- Counts superposition queries and classical reads of the random function. -/
abbrev wSpent {M : Reg (Q' ⊕ Triple)} : Op (SimR R') M ⊕ (Q' ⊕ Triple) → ℕ :=
  weight 1 (Sum.elim (fun _ => 0) fun _ => 1)

variable {R R'} in
/-- The simulator spends at most `a` for each hash query of the adversary and `c` for each call.
This bounds queries, not time. -/
structure QSim.Spends {M : Reg Q} {Leak : Type} (X : QSim R R' M Leak) (a c : ℕ) : Prop where
  wake : ∀ s, (X.wake s).Cost (wSpent R') 0
  query : ∀ q s, (X.query q s).Cost (wSpent R') a
  hash : ∀ q s, (X.call (.inl q) s).Cost (wSpent R') a
  call : ∀ q s, (X.call (.inr q) s).Cost (wSpent R') c

variable {R R'} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q']
  [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {M : Reg Q} {Leak : Type} (X : QSim R R' M Leak)

/-- A classical call of the simulator. -/
noncomputable def simAsk : ∀ q : Q' ⊕ Triple, (rom Q' R').Adv Triple (fun _ => Option Bytes) (SimR R' q)
  | .inl q => alone (hon (Comp.ask q))
  | .inr p => call (RG := fun _ => Option Bytes) p

/-- Runs a program of the simulator on the state `ψ`. A superposition query finds `none` at the
points of keys that are not in `cs`. -/
noncomputable def QSim.exec (cs : List ℕ) {α} (c : Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') α)
    (ψ : Ket X.reg.W) : (rom Q' R').Adv Triple (fun _ => Option Bytes) (α × Ket X.reg.W) :=
  (c.sim (step fun
    | .inl q => Comp.ask (R := SimR R') (.inl q)
    | .inr p => if p.1 ∈ cs then Comp.ask (R := SimR R') (.inr p) else pure none) ψ).subst simAsk

/-- The simulator in the sense of the POPRF game. -/
noncomputable def QSim.simulator : Simulator (qrom R M) (rom Q' R') Leak where
  σ := X.σ × Ket X.reg.W
  init := (X.init, X.reg.init)
  step
    | .inl (.inl (.act I)), s => X.exec (X.corrupt s.1) (X.wake s.1) s.2 >>= fun s =>
      (fun o => (o.1, s.1, o.2)) <$> Comp.coin ((I.onLeft X.e).born s.2)
    | .inl (.inl (.query q)), s => ((), ·) <$> X.exec (X.corrupt s.1) (X.query q s.1) s.2
    | .inl (.inr q), s =>
      (fun o => (o.1.1, o.1.2, o.2)) <$> X.exec (X.corrupt s.1) (X.call (.inl q) s.1) s.2
    | .inr q, s =>
      (fun o => (o.1.1, o.1.2, o.2)) <$> X.exec (X.corrupt s.1) (X.call (.inr q) s.1) s.2

end Sylvanite.Final
