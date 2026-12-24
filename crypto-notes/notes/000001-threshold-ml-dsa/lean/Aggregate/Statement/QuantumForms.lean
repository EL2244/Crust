import Aggregate.Statement.QuantumLattices
/-! # The bounds for readers, closed for one form

Each definition says that one bound of `Statement.QuantumTables` holds for a given form, at all readers, budgets and keyed
functions. `Closes` says what a form has to meet. With `N = 2 t + m + 2 L`, a tester's reduction reads
`width` samples for each of `t` slots in `e` layers and for each of `m + 2 L` classical reads. A reduction holds a database
of `q + n + c` entries, at about `(3 d + n) (3 q + 5 n)` comparisons, or a keyed function for `2 q + n + c` points, at about the square of
that count in products. Entries and factors are as wide as an input of the hash. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common _root_.Quantum Form Digest.Family
variable {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}

/-- The reductions from a test of the table to a lattice problem: their keyed functions, the number of points that these
serve, and the sum of their advantages. -/
structure Solvers (Place E : Type) where (Keys : Type 1) (Serve : Keys → ℕ → Prop) (sum : Keys → Test Place E → ℝ)
/-- For tables of matrices, of streams, and for no table. -/
def Solvers.family (p : Params) : Solvers Place (KeyMatrix p) := ⟨_, Keyed.Wise, familyQlwe p⟩
@[inherit_doc Solvers.family] def Solvers.streams (p : Params) {X : Type} [Fintype X] [Nonempty X] (write : X → KeyMatrix p → X) :
    Solvers Place X := ⟨_ × _, fun k N => k.1.Wise N ∧ k.2.Wise N, fun k => streamQlwe p write k.1 k.2⟩

variable (P : Lazy.Pointwise D) (Y : Layout F) (Λ : Solvers Place D.Entry) [Fintype F.proof.In] [AddCommGroup F.proof.Out]
  (ext : Extractor F.proof) (ε : ℕ → ℕ → ℕ → ℝ) (c : ℕ) (addr : Γ.PK → Place)
/-- The verifier makes at most `c` calls, and `claim` holds for each reader with its budget and fitting keyed functions. -/
def Each (claim : ∀ {U W K} [Fintype W] [LinearOrder F.proof.In] [Inhabited F.proof.Out], Reader U Y W K → Budget →
    Keyed (fun _ : Y.J => Y.Piece) → Keyed (Two (fun _ : Place => P.Coins) fun _ : Y.J => Y.Piece) →
    (Test Place D.Entry → ℝ) → Keyed (fun _ : F.proof.In => F.proof.Out) → Prop) : Prop :=
  (∀ x π, (F.proof.verify x π).Calls (fun _ => true) c) ∧
  ∀ U W K [Fintype W] [LinearOrder F.proof.In] [Inhabited F.proof.Out] (B : Reader U Y W K) b ks kc k kh, B.Meets b →
    let N := 2 * b.t + (b.m + 2 * b.L)
    ks.Wise N → kc.Wise N → Λ.Serve k N → kh.Wise (2 * b.q + (b.n + b.c)) → claim B b ks kc (Λ.sum k) kh
/-- Two layers: on registered keys, on unregistered keys, and with the digest in the clear. -/
def LayersAt : Prop := Each P Y Λ c fun B b ks kc hides _ => TwoLayer P B b ext ε ks kc hides addr
@[inherit_doc LayersAt] def PositionsAt : Prop := Each P Y Λ c fun B b ks kc hides _ => ByPosition P B b ext ε ks kc hides
@[inherit_doc LayersAt] def ShownAt : Prop :=
  Each P Y Λ c fun B b ks kc hides kh => ∀ w₀, ShownLayers P B b ext ε ks kc hides addr kh w₀
/-- One proof with the digest in the clear, with the error paid once or for each key. -/
def DigestAt (wide : ℝ) : Prop := Each P Y Λ c fun B b ks kc hides kh => ∀ w₀,
  PaidOnce P B b ext ε ks kc hides addr kh w₀ wide ∧ ForEachKey P B b ε ks kc hides addr kh w₀ wide
/-- One proof with no digest, whose set-up salt is read as one piece. -/
def PlainAt (F : Form Γ (noDigest Γ.Sig)) [Fintype F.proof.In] [AddCommGroup F.proof.Out] (ext : Extractor F.proof) : Prop :=
  Each nothing (.short F fun _ => [()]) ⟨PUnit, ⊤, 0⟩ c fun B b _ kc _ _ => NoDigest B b ext ε kc

/-- The reductions bound each test whose counts their keyed functions serve. -/
def Solves : Prop := ∀ k t e m (A : Test Place D.Entry), Λ.Serve k (2 * t + m) → A.Caps (fun _ => true) 1 t e m →
  Lazy.gap P.make (A.shadow ()) ≤ Λ.sum k A
variable (Place) in
/-- **They do** for the family on matrices and on streams, and for the module digest. -/
def Solved : Prop := (∀ p, Solves (Lazy.family p Place) (.family p) ∧
  ∀ S : Streams.Source (KeyMatrix p), Solves (Streams.pointwise S Place) (.streams p S.write)) ∧
  Solves (Lazy.streams Place) (.streams module Digest.plant)
/-- What a form has to meet. -/
structure Fit : Prop where
  lawful : P.Lawful
  near : Y.Local
  solves : Solves P Λ
  extracts : ∀ T s, QExtracts (F.at T s) ext ε
  calls : ∀ x π, (F.proof.verify x π).Calls (fun _ => true) c
/-- **A form that fits has the bounds.** -/
def Closes : Prop := Fit P Y Λ ext ε c → PositionsAt P Y Λ ext ε c ∧ ((∀ o e, F.place o e = addr e.1) →
  LayersAt P Y Λ ext ε c addr ∧ ((∀ o w w' e, F.digest o w e = F.digest o w' e) → ShownAt P Y Λ ext ε c addr ∧
    ∀ narrow wide, D.Binds narrow → D.wide narrow ≤ wide → F.Faithful → DigestAt P Y Λ ext ε c addr wide))
@[inherit_doc Closes]
def ClosesPlain (F : Form Γ (noDigest Γ.Sig)) [Fintype F.proof.In] [AddCommGroup F.proof.Out] (ext : Extractor F.proof) :
    Prop := (∀ T s, QExtracts (F.at T s) ext ε) → (∀ x π, (F.proof.verify x π).Calls (fun _ => true) c) → F.Faithful →
  PlainAt ε c F ext
end Aggregate.Quantum.Tables
