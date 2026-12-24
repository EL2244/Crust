import Rime.Estimates.Proof.Statement.Rows
import Rime.Estimates.Repair.Proof.Statement.Terms
/-! # Suites 7 and 11: the solvers as quantum programs, on typed oracles

Rime.Estimates.Proof.Statement.Rows says what a row states and leaves out. The counts are loose and large. At 512
tries a lattice solver may make 2^37 to 2^52 calls of its own for each move at the rows of suite 7 and 2^32 to 2^40 at
those of suite 11, on the route tested, and three times as many on the route digested (computed). Proof.Costs counts
far fewer by kinds of moves. The solver of grid MLWE reads up to 8 Q_s K written points, which is 2^76 at 7 of 10, and
up to Q_c cells of commitments, beside up to Q_run (N + choose(N, T - 1)) seeds of pieces that runs showed. The program of slip has no row. Draws from exact laws cost nothing here. -/
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [M : Caps]
open Classical Function Shared.Games Common Rime.Estimates.Repair.Keygen Quantum
variable {I Q α I' Q' α' T : Type}
export Rime.Estimates.Bound (Reached Solver)
variable (p : Route)
/-- The own calls for a move of key generation's layers above a layer with c calls for a call and w' for a move. -/
def atop (G : Setting) (w c w' : ℕ) : ℕ := p.own G w * c + 2 * w'
export Rime.Estimates.Bound (Written Cells)
/-- The row of MSIS in run r, for a signer whose step makes at most w calls. -/
def Msis {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Solver ((p.S.toDealt T C' ld r).comp (Sess.toMsis T C')) Call.isOra (fun _ => true)
    (fun A => (Sess.toMsis T C').run ((p.S.toDealt T C' ld r).run A)) (fun s => (p.data T C' ld s.1.2.2, ())) (p.fits ld ·.1)
    (p.width G) (atop p G w 1 (max w (G.n * (G.n + 1)))) True p.codes
/-- The rows of the identity keys, of the keys of new seeds, and of ML-KEM-1024 and F in run r. The distinguisher of
ML-KEM-1024 in run r draws one seed for each of the qRun runs in its first step, and Statement.LateKeys has one with
the same advantage that draws each seed when it is first read. -/
def RowsKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let U₀ := Still.Keygen.upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver ((Shell.toEuf T).comp (toSigner G.W.identity i)) Call.isOra (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) (fun _ => ((), ())) (fun _ => True) 1 (work G w) False) ∧
  (∀ c i j, Solver ((Moves.toLasting T c).comp (toLast G.W.kem _ _ M.keys M.perKey i j)) Call.isOra (fun _ => false)
    (fun A => (toLast G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run A)) (fun _ => ((), ())) (fun _ => True) 1 n False) ∧
  (∀ c j i, Solver (((Moves.toStill T).comp (U₀.comp (toKem T c C' ld))).comp (toPair G.W.kem (G.n ^ 2) j i)) Call.isOra (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) (fun _ => ((), ())) (fun _ => True) 1 n False) ∧
  ∀ c i, Solver (((Moves.toStill T).comp (U₀.comp (toPrf T c C' ld))).comp (toKey G.W.prf i)) Call.isOra (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) (fun s => (s.1.2.2.data, ())) (·.1.Fits ld) 1 (2 * n + 1) False
/-- The rows of the problem that hides the piece, SelfTargetMSIS and MSIS in run r. -/
def RowsFlags {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (x : Choice) (r : ℕ) : Prop :=
  let T := Masked.signer ρ W; let w := Rest.Share.work ρ; let D := p.S.toDealt T C' ld r; let X := Shown.toShown C'
  let L := Rest.Share.toSums C'; let J := Rest.Core.Many.toIdeal C'; let F := Rest.Core.Many.frame ρ W x.tries
  let k := p.width (Masked.setting ρ W)
  let own (n : ℕ) := atop p (Masked.setting ρ W) w 2 (16 + (ρ.n + 2) * (w + 3 * ((ρ.K + 1) * n)))
  (∀ weak, Solver (D.comp (X.comp (L.comp (J.comp (Rest.Core.toGrid F (.claim weak)))))) Call.isOra (fun _ => false)
    (fun A => (Rest.Core.toGrid F (.claim weak)).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (p.data T C' ld s.1.2.2, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => p.fits ld d.1 ∧ Cells W.qC d.2.2.1 ∧ Written (8 * F.na) d.2.2.2.2) k (own (9 * (x.tries + 1))) True p.codes) ∧
  Solver (D.comp (X.comp (L.comp (J.comp (Rest.Core.toSis F))))) Call.isOra (fun _ => true)
    (fun A => (Rest.Core.toSis F).run (J.run (L.run (X.run (D.run A)))))
    (fun s => (p.data T C' ld s.1.2.2, (), s.2.2.1.cells, (), s.2.2.2.2.g, s.2.2.2.2.set))
    (fun d => p.fits ld d.1 ∧ Cells W.qC d.2.2.1 ∧ Written F.na d.2.2.2.2) k (own (16 * (x.tries + 1))) True p.codes ∧
  Msis p T w C' ld r

export Rime.Estimates.Bound (Asks)
/-- The counts of signatures under an identity key (2 N + 8), of decapsulations, of the ciphertexts that the program of
slip lists, and of uses of F. -/
def AsksKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n (N : ℕ) := work G w * (work G w + 2) * (N + 2) + 2
  (∀ i, Asks (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) Call.isOra (2 * · + 8)) ∧
  (∀ c i j, Asks (fun A => (toLast G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run A)) Call.isOra (fun _ => G.n * M.restores) ∧
    ∀ A x, ∀ l ∈ (fixed (fun _ => ()) ((toSlip G.W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting T c).run A) x)).support,
      l.length ≤ G.n * M.restores + M.perKey) ∧
  (∀ c j i, Asks (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) Call.isOra n) ∧
  ∀ c i, Asks (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) Call.isOra n
export Rime.Estimates.Bound (Flat)
/-- The private oracles of the layers of key generation and of the problems are uniform. -/
def FlatKey {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Flat (p.S.toDealt T C' ld r).ν ∧ Flat (Shell.toEuf T).ν ∧ (∀ c, Flat (toKem T c C' ld).ν ∧ Flat (toPrf T c C' ld).ν) ∧
  Flat (Sess.toMsis T C').ν ∧ (∀ i : HiddenKey G, Flat (toKey G.W.prf i).ν) ∧ (∀ i : HonestParty G, Flat (toSigner G.W.identity i).ν) ∧
  (∀ j (i : Fin G.W.qRun), Flat (toPair G.W.kem (G.n ^ 2) j i).ν) ∧
  (∀ c i j, Flat ((Moves.toLasting T c).comp (toLast G.W.kem _ _ M.keys M.perKey i j)).ν) ∧
  ∀ F w, Flat (Rest.Core.toGrid F w).ν ∧ Flat (Rest.Core.toSis F).ν
end Rime.Estimates.Repair.Bound
