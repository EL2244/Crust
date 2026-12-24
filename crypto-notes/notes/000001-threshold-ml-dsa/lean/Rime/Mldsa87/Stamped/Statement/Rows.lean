import Rime.Mldsa87.Proof.EndSpec
import Rime.Mldsa87.Proof.KeyGeneration.PrfSpec
import Rime.Mldsa87.Proof.KeyGeneration.ShellSpec
import Rime.Mldsa87.Stamped.Statement.Terms
import Rime.Proof.Bound.Statement.Rows
/-! # The stamped form: the solvers as quantum programs

A row names a solver's layer, the data that its routine for an oracle call reads, with their cap, its calls for a
call, and its own calls for a message. A row counts calls alone. It counts no gates, time or memory, and it prices
neither the first step of a solver nor the opening sampler, which a routine may run. So a row shows how a solver runs
around a quantum adversary, and does not show that the solver is feasible. Private random functions and lookups in
superposition are taken as given, and a call of a private table returns a whole entry. The rows have the form
Common.Hop.Solver, which Common calls the weaker one, since it asks nothing of the private functions. The counts of
own calls are loose. -/
noncomputable section
namespace Rime.Mldsa87.Bound
open Classical Function Shared.Games Common Rime.Mldsa87.Keygen Rime.Mldsa87.Stamped
open Common.Hop (Solver Flat)
open Rime.Bound (Asks)
/-- A bound on the own calls of one step of key generation's layer, over a layer with c calls for a call and w' calls for
a message. -/
def atop (G : Setting) (w c w' : ℕ) : ℕ := work G w * (work G w + width G + 1) * c + 2 * w'
/-- The rows of the identity keys, and of ML-KEM-1024 and F in run r, for a signer whose step makes at most w calls. -/
def RowsKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n := work G w * (work G w + 2)
  (∀ i, Solver ((Shell.toEuf T).comp (toSigner G.W.identity i)) Call.isOra (fun _ => false)
    (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) (fun _ => ((), ())) (fun _ => True) 1 (work G w) False) ∧
  (∀ c j i, Solver ((U.comp (toKem T c C' ld)).comp (toPair G.W.kem (G.n ^ 2) j i)) Call.isOra (fun _ => false)
    (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) (fun _ => ((), ())) (fun _ => True) 1 n False) ∧
  ∀ c i, Solver ((U.comp (toPrf T c C' ld)).comp (toKey G.W.prf i)) Call.isOra (fun _ => false)
    (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) (fun s => (s.1.2.data, ())) (·.1.Fits ld) 1 (2 * n + 1) False

/-- The layer answers an oracle call by at most j calls of the problem's own oracle, at each state. -/
def Probes {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool) (j : ℕ) : Prop :=
  ∀ s x, o x → Law.Calls (onBelow fun _ => true) (L.host x s) j
/-- A quantum program whose routines make k calls has the law of one in the usual model, with 2 k calls for a query and 2
k layers for a layer, for codes of all answers in one finite group. The laws agree over random tables, and at each
host that fixes these answers and keeps its state. No claim gives such a group for the entries of a row. -/
def Unrolled : Prop := ∀ (Q α V : Type) (R : Q → Type) [Fintype V] [AddCommGroup V] (P : Quantum.Attacker Unit Q R α)
  (m : Q → Bool) (k q d : ℕ) (enc : (x : Q) → R x → V), (∀ x, m x → Injective (enc x)) →
  P.Meets (fun _ => false) (Law.Plain m · k) q d 0 → ∃ (B : Quantum.Attacker Unit Q R α) (e : V ≃+ B.S.V),
    B.Meets (fun _ => false) (Quantum.Once m fun x r => e (enc x r)) (2 * k * q) (2 * k * d) 0 ∧
    Alike (B.tree ()).skel (P.tree ()).skel ∧
    (∀ (σ : Type) (host : ∀ y, σ → PMF (R y × σ)) t, Quantum.Still m host → lawWith host (B.shadow ()) t = lawWith host (P.shadow ()) t) ∧
    ∀ (ν : ∀ y, PMF (R y)) (K : α → Prog Q R Bool),
      lazy ν (B.shadow () >>= K) (fun _ => none) true = lazy ν (P.shadow () >>= K) (fun _ => none) true
section
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n)
  (O : Opener ρ Cn) (r : ℕ)
/-- The rows of MLWE at the widths of a piece and of SelfTargetMSIS, in run r. The second makes at most K + 1 calls of the
problem's hash for a call, a count that Unrolled does not carry to the usual model. Both hold for every opening
sampler. -/
def RowsEnd : Prop := let D := toDealt (signer ρ W) C' ld r; let L := Share.toBox C'; let J := Box.toIdeal C' O
  let E := Ideal.toKey W.qC O; let F := Ideal.toSis W.qC O; let k := keyed W (ρ.K + 9)
  let own := atop (setting ρ W) (signerWork ρ) (ρ.K + 9) ((Share.work ρ + 8 * ρ.K + 8) * (ρ.K + 8) + 4 * Ideal.work ρ)
  Solver (D.comp (L.comp (J.comp E))) Call.isOra (fun _ => false) (fun A => E.run (J.run (L.run (D.run A))))
    (fun s => (s.1.2.1.data, s.2.1.book, fun tk => (s.2.2.1.book.slots tk).isSome, s.2.2.2.slots))
    (fun d => d.1.Fits ld ∧ d.2.1.Small) k own False ∧
  Solver (D.comp (L.comp (J.comp F))) Call.isOra (fun _ => true) (fun A => F.run (J.run (L.run (D.run A))))
    (fun s => (s.1.2.1.data, s.2.1.book, fun tk => (s.2.2.1.book.slots tk).isSome, s.2.2.2.slots))
    (fun d => d.1.Fits ld ∧ d.2.1.Small) k own False ∧
  Probes (D.comp (L.comp (J.comp F))) Call.isOra (ρ.K + 1)
end

/-- Counts of signatures under an identity key, of decapsulations and of calls of F, by the messages. -/
def AsksKey {G : Setting} (T : Signer G) (w : ℕ) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  let U := upper C' ld T r; let n (N : ℕ) := work G w * (work G w + 2) * (N + 2) + 2
  (∀ i, Asks (fun A => (toSigner G.W.identity i).run ((Shell.toEuf T).run A)) Call.isOra (· + 4)) ∧
  (∀ c j i, Asks (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run (U.run A))) Call.isOra n) ∧
  ∀ c i, Asks (fun A => (toKey G.W.prf i).run ((toPrf T c C' ld).run (U.run A))) Call.isOra n
/-- The private tables of the layers of key generation have uniform laws on finite types. -/
def FlatKey {G : Setting} (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Prop :=
  Flat (toDealt T C' ld r).ν ∧ Flat (Shell.toEuf T).ν ∧ (∀ c, Flat (toKem T c C' ld).ν ∧ Flat (toPrf T c C' ld).ν) ∧
  (∀ i : HiddenKey G, Flat (toKey G.W.prf i).ν) ∧ (∀ i : HonestParty G, Flat (toSigner G.W.identity i).ν) ∧
  ∀ j (i : Fin G.W.qRun), Flat (toPair G.W.kem (G.n ^ 2) j i).ν
/-- The same for the layers below key generation. -/
def FlatRest {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (setting ρ W)) (O : Opener ρ Cn) : Prop :=
  Flat (Share.toBox C').ν ∧ Flat (Box.toTokens C').ν ∧ Flat (Box.toIdeal C' O).ν ∧
  (∀ M pre, Flat (Tokens.solver (n := W.qC) O M pre).ν) ∧ Flat (Ideal.toKey W.qC O).ν ∧ Flat (Ideal.toSis W.qC O).ν
end Rime.Mldsa87.Bound
