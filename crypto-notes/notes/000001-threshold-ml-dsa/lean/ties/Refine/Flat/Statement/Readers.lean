import Refine.Flat.Statement.Game
import Aggregate.Readers.Statement

/-! # The game on the code, against quantum adversaries on the model's hash

A reader B calls the model's hash q times in superposition, in d layers, and n times classically. It signs, corrupts
and submits by classical calls, it may hold advice, and SHAKE is a fixed function. One call gives all blocks of a value, up to 14 on held keys at 142 bits a round
and 27 in the other forms. By the digest B also reads the table of streams, t times in superposition and m times
classically, and its end names L places, at most 1,025 on held keys. The claims carry the
bounds of Aggregate.Readers to the code's game, with the same named reductions. That these are quantum programs and keep
their counts is Quantum.Tables.machines, areQuantum, requestsKept and priced, for forms that read named places alone.
Nothing is claimed for calls of SHA-512 on bytes in superposition, and no claim counts the code's calls of SHA-512.

The error has two free positive parameters a and e. At q = d = n = 2^64 its best value is about 2^-13 at 142 bits a round
(near a = 2^-22 and e = 2^-34) and 2^-74 at 203 bits. For d from 2^30 and n up to 2^96, it passes 1 near q d = 2^141 and
2^202. It passes 1 earlier at lower depth, and always by q or n = 2^127 and 2^191. One form by the digest pays it for each key, which reaches 1 at
U = 8,192 and q = d = 2^64, or at U = 1,024 and q = d = 2^96.

The costs. No gates are counted. A reduction that holds the database makes about (3 d + n) (3 q + 5 n) comparisons of
inputs of up to 2^24 bits, and decodes one list at 2^95 to 2^106 gates. By the digest each forger holds a keyed function
for the hash, at about 2 q^2 products of elements of 2^24.8 bits for n below q, and one for coins at about 4 t^2 products
for t reads, whose key is as large as the table from about t = 2^61. At q = d = 2^64 both kinds pass the 2^132 gates of a
quantum search among ML-DSA-65's challenges with no cap on depth, the keyed one from about q or n = 2^51. There a forger's term is no standard reading of EUF-CMA, and
that a forger gains nothing on SHAKE from its record is a heuristic. The model's smaller reductions on pseudorandom
functions (Aggregate.Statement.QuantumPseudo) are not carried here.

With a digest, the bound from EUF-CMA alone holds under a fixed table, which the forger holds whole, and Averaged has no
quantum form. On uniform streams the bounds take ring-LWE on samples in superposition, an assumption of its own on a list
of about 2^80 bytes. -/

noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate Refine.Aggregate Aggregate.Quantum.Tables

variable {Γ : Scheme} [Inhabited Γ.Sig] {Play : Type} (code : Sha → Play → Result (Option (List (Γ.PK × Bytes))))
  (ε : ℕ → ℕ → ℕ → ℝ) (c : ℕ)
/-- **With no digest, or by extraction under a fixed table.** The bound of PlainAt holds for the code's game, for each A
that is the shadow of a reader B up to the reading of its end. -/
def PlainOnCode {F : Form Γ (noDigest Γ.Sig)} [Fintype F.proof.In] [AddCommGroup F.proof.Out] (ext : Quantum.Extractor F.proof)
    (read : Play → F.Sub × F.proof.Pf) (sha : (F.proof.In → F.proof.Out) → Sha) : Prop :=
  Each nothing (.short F fun _ => [()]) ⟨PUnit, ⊤, 0⟩ c fun B b _ kc _ _ => ∀ A : OnCells F _ Play,
    A.model read = B.whole.shadow → onCells code (fun G _ => sha G) A ≤ ε b.q b.d b.n +
      ∑ u, Γ.euf .closed (forger nothing (B.recording b ext) (fun _ => ()) (· = u) u kc).shadow
/-- **By the digest, on a uniform table that B reads by counted calls.** The two bounds of DigestAt hold for the code's game.
The forgers hold keyed functions and no database. In the first bound the testers hold the database and decode one list. In
the second no reduction does, and the error is paid U times. -/
def DigestOnCode {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} [Fintype F.proof.In]
    [AddCommGroup F.proof.Out] (P : Lazy.Pointwise D) (names : F.Sub → List Place) (Λ : Solvers Place D.Entry)
    (ext : Quantum.Extractor F.proof) (addr : Γ.PK → Place) (wide : ℝ) (read : Play → F.Sub × F.proof.Pf)
    (sha : (F.proof.In → F.proof.Out) → D.Table → Sha) : Prop :=
  Each P (.short F names) Λ c fun {U _ _} _ _ _ B b ks kc hides kh => ∀ w₀ (A : OnCells F U Play), A.model read = B.whole.shadow →
    let terms R good := ∑ u, (hides (tester P R (fun pk => addr (pk u)) (· = u) good ks) +
      Γ.euf .closed (forger P (B.hashing kh w₀) (fun pk => addr (pk u)) (· = u) u kc).shadow + wide)
    onCells code sha A ≤ ε b.q b.d b.n + terms (B.recording b ext) F.proof.rel ∧
      onCells code sha A ≤ U * ε b.q b.d b.n + terms (B.hashing kh w₀) ⊤

end Refine.Flat
