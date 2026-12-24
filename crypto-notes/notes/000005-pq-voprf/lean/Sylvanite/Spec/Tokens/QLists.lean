import Sylvanite.Spec.Tokens.Shipped
import Sylvanite.Spec.Final.QClaimsBeats
/-!
Forging tokens in the quantum model, with the reductions on lists. Not counted, besides what QuantumRed.lean and
QClaimsRedPrf.lean list: the classical work of the Rust issuer, origin and store (restarts too), of `home` and the
functions and tables that the adversary names, and the search of the ledger for the forgery.
-/
namespace Sylvanite.Tok
open Final Final.Model Final.Scheme Impl Impl.Tok Impl.Code
variable {P : Params} {C : Consts P} (k : Kind) (x : Numbers) (g : ℕ) (X : Quantum.Reg Bytes)

/-- Quantum model: without honest sessions or tokens given away, and with all queries. -/
def QLists {N : Proofs P C.hashes} {U : Thin C N} {Leak : Type} (r : U.Pair Leak)
    (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (Γ : Play (Qrom X) Leak) : Prop :=
  ∀ home A n, Within A (·.2.calls) (fun _ => []) n →
    r.Beats x g (namedForger S k home A) A n fun _ b => Γ.servers (forged S k home A) ≤ b

/-- The same for api.rs behind serve.rs. `B` relays the adversary's calls and hashes two contexts for each
redemption. -/
def QListsShip {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P}
    (D : Data C (proofs C.hashes c p)) (id : Aeneas.Std.U8) {U : Thin C (proofs C.hashes c p)}
    (r : U.Pair (Option Bool)) : Prop :=
  ServersShip (M := Qrom X) D id k (Slices.rom.extend ..) (fun home B n z =>
    r.Beats x g (namedForger (D.spec.mapLeak noAttempt) k home B) B n fun _ b =>
      z (fun s => s.panicked ∨ s.Over k) ≤ b) ∧
  ∀ Sk E F (A : (Qrom X).Adv (Served.SQ Sk E) (Served.SQ.Ans (Option Bool)) Unit),
    Forwards Used (naming (Served.relayed k F A)) A

end Sylvanite.Tok
