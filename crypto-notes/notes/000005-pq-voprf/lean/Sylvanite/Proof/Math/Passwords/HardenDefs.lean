import Sylvanite.Proof.Math.Passwords.Thief
import Sylvanite.Proof.Math.Passwords.BridgeDefs
import Sylvanite.Proof.Math.Passwords.ToolsBytes
import Sylvanite.Proof.Math.Passwords.ToolsLazy
import Sylvanite.Proof.Math.Passwords.ToolsRename
import Sylvanite.Proof.Math.Passwords.ToolsFlat
import Sylvanite.Proof.Math.Passwords.Hide
/-!
Definitions for the thief's game in the ideal world: the budget, the names of cells by key, tag, costs and salt, the
inputs of the cells, the setting of laws and simulator costs, and bounds on the adversary.
-/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Uc Final.Model

/-- The budget: whether offline guesses count, the guesses, and the law's bound. -/
structure Par where
  offline : Bool
  (g g' : ℕ)
  p : ℝ≥0∞

abbrev OkS := { c : Stretch // c.ok }
/-- Reference, tag, costs, salt. -/
abbrev Nm := Bytes × Bytes × OkS × Bytes
/-- The point of the OPRF output, and the other fields of rw: the name and the input. -/
abbrev U₂ := Triple × (Nm × Bytes)
/-- Pad or tag, with the fields after the key. -/
abbrev Z := Bool × List Bytes
instance : DecidableEq Nm := inferInstance
instance : DecidableEq U₂ := inferInstance
instance : DecidableEq ((ℕ × Nm) × Z) := inferInstance
variable {O : Type} [Fintype O] [Nonempty O] (ef : Effect O) (ob : O → Bytes) (blank : O)
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (ver : Bool) (shape : Bytes → Option Shape) (rates : Rate × Rate)
  (π : Par)

def ins₁ (r : Nm × Bytes) (y : O) : Bytes :=
  domain ++ frame "rw" [r.1.1, r.1.2.1, r.1.2.2.1.1.bytes, r.1.2.2.2, r.2, ob y, hard r.1.2.2.1 r.1.2.2.2 (ob y)]
def ins₂ (z : Z) (b : Block) : Bytes :=
  domain ++ frame (if z.1 then "envelope tag" else "envelope pad") (first num(digestBytes) b :: z.2)

def isOwn : Point → Prop | (.own _, _) => True | _ => False
/-! ### The setting, offline counts and bounds -/
/-- The setting: the laws; no value of `ob` more likely than `2^-digestBits`; one output per request; and a
simulator that makes at most `a` queries per unit of weight `u` of an adversary's query and at most `c` per
other call. -/
structure Setting (L : Loss) (a c : ℕ) (u : M.E ⊕ Bytes → ℕ := Sum.elim M.cost fun _ => 1) : Prop where
  laws : Laws (ef.model blank) L
  reg : ∀ k, Pr (PMF.uniformOfFintype O) (ob · = k) ≤ 1 / 2 ^ num(digestBits)
  one : S.nOut = 1
  cost : ∀ q s, (X.step q s).Cost (Sum.elim (Sum.elim (ef.world ob blank).M.cost fun _ => 1) fun _ => 1)
    (Sum.elim (fun q => a * u q) (fun _ => c) q)

/-- For offline counts: the adversary is classical, and the simulator reads or buys at most one value of an
honest key's function per query of it and none on other calls. -/
def Counted : Prop := IsEmpty ef.E ∧ ∀ q s, (X.step q s).Cost
  (fun | .inl (.inr (.inr (.own _, _))) | .inr _ => 1 | _ => 0)
  (Sum.elim (Sum.elim M.cost fun _ => 1) (fun _ => 0) q)

/-- The corrupt keys after a call. -/
def corAfter : (M.E ⊕ Bytes) ⊕ Uc.SimQ → List ℕ → List ℕ
  | .inr (.corrupt i), c => i :: c
  | _, c => c

/-- The same when only values of corrupt keys count. `I t l` says that the state `t` knows the corrupt keys `l`. -/
def CountedS : Prop := IsEmpty ef.E ∧ ∃ I : X.σ → List ℕ → Prop, I X.init [] ∧ ∀ q t l, I t l →
  (X.step q t).All (fun o => I o.2 (corAfter q l)) ∧ (X.step q t).Cost
    (fun | .inl (.inr (.inr (.own _, _))) => 1 | .inr p => if p.1 ∈ corAfter q l then 1 else 0 | _ => 0)
    (Sum.elim (Sum.elim M.cost fun _ => 1) (fun _ => 0) q)

theorem Counted.strong (h : Counted ef ob blank X) : CountedS ef ob blank X :=
  ⟨h.1, fun _ _ => True, trivial, fun q t l _ => ⟨.triv _, (h.2 q t).mono_weight (by
    rintro ((e | _ | ⟨_ | _, _⟩) | p) <;> first | exact le_rfl | (dsimp only; split_ifs <;> simp))⟩⟩

/-- At most `qH` hash queries and `q` calls. -/
def Bounded {G α : Type} {RG : G → Type} (A : Adv M Leak G RG α) (qH q : ℕ)
    (u : M.E ⊕ Bytes → ℕ := Sum.elim M.cost fun _ => 1) : Prop :=
  A.Cost (Sum.elim u fun _ => 0) qH ∧ Calls A (Sum.elim (fun _ => 1) fun _ => 0) q

end Sylvanite.Pw.Harden
