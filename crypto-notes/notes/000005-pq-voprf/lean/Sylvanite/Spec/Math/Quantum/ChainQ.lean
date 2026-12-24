import Sylvanite.Spec.Lemmas.Math.Quantum.ChainStepMore
import Sylvanite.Spec.Lemmas.Math.Quantum.SearchMore
/-! The verifier and the extractor on the linked, compressed oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α β : Type}

/-- Records the answers. -/
def logger (q : Q) (l : Log Q R) : Comp Q R (R q × Log Q R) := (fun r => (r, ⟨q, r⟩ :: l)) <$> ask q

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

def callX (x : XQ R M β) : GameX R M β (XR β x) := ask (Q := XQ R M β) (R := XR β) x

/-- A classical program that reads the oracle. -/
def readsX (p : Comp Q R α) : GameX R M β α := p.subst fun q => callX (.inl (.inr (.ask q)))

end Quantum

namespace Nizk
open Quantum
variable {St Wit Coins Msg Part Leaf X D Lk : Type} [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
  [DecidableEq D] [Fintype Lk] [Nonempty Lk] [DecidableEq (QL St Msg Leaf D Lk)]
  {P : Iop St Wit Coins Msg Part Leaf X} {Rel : St → Wit → Prop} {ε : ℕ → ℝ≥0∞} {a : ℕ}
variable (P Lk) in
/-- The verifier on the linked oracle. -/
def verL (v : St × Proof Msg Part D) : Comp (QL St Msg Leaf D Lk) (AL St Msg Leaf D X Lk) Bool :=
  if v.2.msgs.length = P.n then P.verify (Oracle.link romOracle) v.1 v.2 else pure false

theorem link_rel {m : Type → Type*} {n : Type → Type*} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    {S : Merkle.Sim m n} {O : Oracle m St (Lk × Msg) Leaf D (X × Lk)}
    {O' : Oracle n St (Lk × Msg) Leaf D (X × Lk)} (h : Oracle.Rel S O O') :
    Oracle.Rel S O.link O'.link := by
  refine ⟨fun q => ?_, fun q => ?_⟩
  · cases q with
    | absorb => exact S.bind (h.xof _) fun _ => h.hash _
    | _ => exact h.hash _
  · simp only [Oracle.link, map_eq_pure_bind]
    exact S.bind (h.xof _) fun _ => S.pure _

/-- What the extractor needs besides the oracle proof: rules for choosing among preimages, and the
test that a table must pass. -/
structure Rules (St Wit Leaf D : Type) where
  pn : Pick (D × D)
  pl : Pick Leaf
  test : St → Wit → Bool

variable (r : Rbr P Rel ε a) (K : Rules St Wit Leaf D) {M : Reg (QL St Msg Leaf D Lk)}

/-- The table extracted from a view, for the challenges recorded in `l`. -/
noncomputable def extOf (v : St × Proof Msg Part D) (l : NLog St (Lk × Msg) Leaf D (X × Lk))
    (p : PL St Msg Leaf D X Lk) : Wit :=
  r.ext v.1 (resolve K.pn K.pl p.H P.logN v.2.rt) v.2.msgs (chals (logOracle l).link v.1 v.2)

/-- Verifies, and on acceptance measures the extracted table. The result holds the verdict and
the table if it passes the test. -/
noncomputable def verX (v : St × Proof Msg Part D) :
    GameX (AL St Msg Leaf D X Lk) M Wit (Bool × Option Wit) :=
  readsX ((verL Lk P v).sim logger []) >>= fun o =>
    if o.1 then (fun w => (true, if K.test v.1 w then some w else none)) <$>
      callX (.inr (extOf r K v o.2))
    else pure (false, none)

end Nizk
end Sylvanite
