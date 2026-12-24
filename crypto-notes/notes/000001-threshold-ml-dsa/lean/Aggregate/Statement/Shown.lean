import Aggregate.Statement.Tabled
import Aggregate.Statement.Family
/-! # Digests in the clear, with the premise at each table

The specified one-proof verifiers bind the keys and compute the matrices, so their error is read at each table
(`Statement.Tabled`). The error is paid once if the tester also runs the extractor and the relation. If the digest stands
in the statement, the forger does not read the witness (`Unread`), so a quantum forger needs the adversary beside a random
function and no compressed oracle. Forms are free here, and the reductions run their fields, so a bound has content
only where these are efficient. The reductions draw the table whole, and `Statement.LazyShown` has the classical
bounds on demand. `Statement.QuantumTables` names the quantum reductions as quantum programs, with a
keyed function in place of the random one. A pseudorandom function in that place adds a term (`Statement.QuantumPseudo`). -/
noncomputable section
namespace Aggregate
open Classical Common Finset Fips204 Form Digest.Family
variable (Addr : Type) [Fintype Addr] (X : Xof) (b : Bound) (U n : ℕ) (ε : ℕ → ℝ)

/-- **One proof with the module digest,** with the error for each key and no use of the extractor, or paid once. -/
def ShownAtTables : Prop := ∀ (addr : Bytes → Addr) S (A : (shownForm X b addr S).Adversary U),
  (∀ x w, S.rel x w → ∃ digits, Signed X b x digits) → (∀ T s, ((shownForm X b addr S).at T s).Extracts ε) → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  (advantage A.machine ≤ U * ε n + ∑ u, (mlwe (tester A.machine (aim u) (· = u) ⊤) +
    (mldsa65 X b).euf .closed (forger A.machine (aim u) (· = u) u))) ∧
  advantage A.machine ≤ ε n + ∑ u, (mlwe (tester A.machine (aim u) (· = u) S.rel) +
    (mldsa65 X b).euf .closed (forger A.machine (aim u) (· = u) u))
/-- **One proof with a digest of the family,** for any faithful form. The last term is zero at `⊤`, for members with room and slack
(`FamilyBinds`), and `Statement.Tail` bounds it for the others. -/
def FamilyPaidOnce (p : Digest.Family.Params) : Prop :=
  ∀ (F : Form (mldsa65 X b) (familyDigest p Addr)) (A : F.Adversary U) (addr : Bytes → Addr) narrow,
  (∀ o e, F.place o e = addr e.1) → (familyDigest p Addr).Binds narrow → F.Faithful → (∀ T s, (F.at T s).Extracts ε) → Hashes A n →
  let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
  advantage A.machine ≤ ε n + ∑ u, (familyLwe p (tester A.machine (aim u) (· = u) F.proof.rel) +
    (mldsa65 X b).euf .closed (forger A.machine (aim u) (· = u) u) + (familyDigest p Addr).wide narrow)

/-- **The witness is not read.** If the digest ignores the witness, the forger and the tester at `⊤` are the same programs
when any fixed value stands in the place of the machine's witness. -/
def Unread {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) : Prop :=
  (∀ o w w' e, F.digest o w e = F.digest o w' e) → ∀ (M : F.Machine U) w₀ aim users u,
    let M' : F.Machine U := fun pk T s => (fun r => (r.1, r.2.1, w₀)) <$> M pk T s
    forger M aim users u = forger M' aim users u ∧ tester M aim users ⊤ = tester M' aim users ⊤

namespace Quantum
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D) (U : ℕ)
  [Fintype F.proof.In] [AddCommGroup F.proof.Out] (W : Type) [Fintype W] (K : ℕ) [Inhabited Γ.Sig]
/-- **Quantum adversaries, digest in the clear.** The forgers run the shadow. In the first bound, for two layers, the
tester and the player of the inner game, a heuristic, run beside the compressed oracle. Its built form is
two-layer Moraine near category 3 (`Aggregate.High`). For a faithful form the inner game is empty (second bound), and by soundness alone no
reduction keeps a record (third bound). -/
def Shown : Prop := ∀ (A : Adversary F U W K) (ext : Extractor F.proof) ε q d n (addr : Γ.PK → Place),
  (∀ o e, F.place o e = addr e.1) → (∀ o w w' e, F.digest o w e = F.digest o w' e) →
  (∀ T s, QExtracts (F.at T s) ext ε) → A.Meets q d n →
  let M := A.machine ext; let S := A.shadow.machine
  let aim (u : Fin U) (pk : Fin U → Γ.PK) := addr (pk u)
  let uf (u : Fin U) := Γ.euf .closed (forger S (aim u) (· = u) u)
  (advantage S ≤ ε q d n + ∑ u, (D.gap (tester M (aim u) (· = u) F.proof.rel) + uf u + inner (player M (aim u) (· = u)))) ∧
  ∀ narrow, D.Binds narrow → F.Faithful →
    (advantage S ≤ ε q d n + ∑ u, (D.gap (tester M (aim u) (· = u) F.proof.rel) + uf u + D.wide narrow)) ∧
    advantage S ≤ U * ε q d n + ∑ u, (D.gap (tester S (aim u) (· = u) ⊤) + uf u + D.wide narrow)
end Quantum
end Aggregate
