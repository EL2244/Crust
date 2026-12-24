import Quantum.CellsDef
import Quantum.Stmt
/-! How often a family of algorithms uses the table of SampleInBall. -/
namespace Threshold.Quant
open Skel Skel.Q Classical
open E2E (Sb)
variable {X Y α : Type} {R : Reg X Y}

/-- For an involution π, the unitary that permutes the basis states by π. -/
noncomputable def perm (π : R.B → R.B) : Ins R Unit := insOf [()] fun _ b b' => if b' = π b then 1 else 0
/-- T' has the meaning of T on each table h of the oracle, from each state, in each game, and it keeps each budget of T. -/
def Same {Q A : Type} (T T' : QP R Q A α) : Prop := (∀ h v (σ : Type) (st : Step σ Q A) s g,
  ((T.born h v).run st s).E g = ((T'.born h v).run st s).E g) ∧ ∀ c cq n, T.Budget c cq n → T'.Budget c cq n
/-- F has the meaning of an algorithm that reads entries of the table sb, or calls it in superposition, at most k times along
each path. A call reads the entry at b for each basis state b and applies the involution σ that it selects; it costs two
standard queries of an entry of 256 bytes. -/
inductive Uses : Nat → (Sb → QP R X Y α) → Prop
  | ret {k} (x : α) : Uses k fun _ => .ret x
  | ask {k} (x : X) {f : Sb → Y → QP R X Y α} : (∀ y, Uses k (f · y)) → Uses k fun sb => .ask x (f sb)
  | coin {k} {β : Type} (d : Dist β) {f : Sb → β → QP R X Y α} : (∀ b, d.Supp b → Uses k (f · b)) → Uses k fun sb => .coin d (f sb)
  | meas {k} {β : Type} (I : Ins R β) {f : Sb → β → QP R X Y α} : (∀ o, Uses k (f · o)) → Uses k fun sb => .meas I (f sb)
  | qry {k} (u : Table X Y) {f : Sb → QP R X Y α} : Uses k f → Uses k fun sb => .qry u (f sb)
  | read {k} (c) {F : Sb → QP R X Y α} : (∀ s, Uses k fun sb => F (setAt sb c s)) → Uses (k + 1) F
  | call {k} (at' : R.B → Fin 48 → Fin 256) (σ : (Fin 256 → Fin 256) → R.B → R.B) {f : Sb → QP R X Y α} :
      (∀ s b, at' (σ s b) = at' b ∧ σ s (σ s b) = b) → Uses k f →
      Uses (k + 1) fun sb => .meas (perm fun b => σ (sb (at' b)) b) fun _ => f sb
  | same {k k'} {F F' : Sb → QP R X Y α} : Uses k' F' → k' ≤ k → (∀ sb, Same (F sb) (F' sb)) → Uses k F
end Threshold.Quant
