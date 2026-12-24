import Rime.BoundSessions.Proof.Bound.Statement.Terms
import Rime.BoundSessions.Proof.KeyGeneration.Spec
import Rime.Proof.Bound.Statement.Rows
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (HonestParty HiddenKey calls width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Bound
export Rime.Bound (Asks atop)
export Common.Hop (Flat Solver)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Function Shared.Games Common Rime.BoundSessions.Keygen Quantum
variable {I Q α I' Q' α' T : Type}
def Msis {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Solver ((toDealt T C' ld r).comp (Sess.toMsis T C')) Call.isOra (fun _ => true)
    (fun A => (Sess.toMsis T C').run ((toDealt T C' ld r).run A)) (fun s => (s.1.2.1.data, ())) (·.1.Fits ld) (width G)
    (atop G w 1 w) True
def RowsKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver ((Shell.toEuf T).comp (toSigner G.W.identity i)) Call.isOra (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) (fun _ => ((), ())) (fun _ => True) 1 (work G w) False) ∧
  (∀ c j i, Solver ((U.comp (toKem T c C' ld)).comp (toPair G.W.kem (G.n ^ 2) j i)) Call.isOra (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) (fun _ => ((), ())) (fun _ => True) 1 n False) ∧
  ∀ c i, Solver ((U.comp (toPrf T c C' ld)).comp (toKey G.W.prf i)) Call.isOra (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) (fun s => (s.1.2.data, ())) (·.1.Fits ld) 1 (2 * n + 1) False

def AsksKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n (N : ℕ) := work G w * (work G w + 2) * (N + 2) + 2
  (∀ i, Asks (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) Call.isOra (· + 4)) ∧
  (∀ c j i, Asks (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) Call.isOra n) ∧
  ∀ c i, Asks (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) Call.isOra n
def FlatKey {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Flat (toDealt T C' ld r).ν ∧ Flat (Shell.toEuf T).ν ∧ (∀ c, Flat (toKem T c C' ld).ν ∧ Flat (toPrf T c C' ld).ν) ∧
  Flat (Sess.toMsis T C').ν ∧ (∀ i : HiddenKey G, Flat (toKey G.W.prf i).ν) ∧ (∀ i : HonestParty G, Flat (toSigner G.W.identity i).ν) ∧
  (∀ j (i : Fin G.W.qRun), Flat (toPair G.W.kem (G.n ^ 2) j i).ν) ∧ ∀ F w, Flat (Core.toKey F w).ν ∧ Flat (Core.toSis F).ν
end Rime.BoundSessions.Bound
