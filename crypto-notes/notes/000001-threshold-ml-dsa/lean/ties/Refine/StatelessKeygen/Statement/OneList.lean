import Refine.StatelessKeygen.Statement.Restart
/-!
# One list for a purpose (Lemma G5 of proofs/stateless-engine.md)

The claim is on the specification alone. Three honest parties take calls on any bytes, in any order. Each may restart on its last
write, note a loss or draw anew, any number of times. The run logs each commit that leaves an honest party. Signatures are ideal
in one respect: those that a party writes as commits, and those of the two lists in the claim, hold under an honest name only if the log
held them (Unforged). Then three commits stand on one digest of a list at most. The price of a forged signature, or of a collision in the
digest that a signature covers, is outside. So are a disk that is copied or set back with no report, a second process on one disk and a cut write.
Witness/OneList shows that a wiped disk with no report gives two lists.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical Function

/-- The parties, and the commits that have left honest ones: the signer and the digest of the list. -/
structure Lives where (party : ℕ → Party) (signed : List (ℕ × Bytes))
/-- The commit that a reply of party j gives: it is on the list of the view. -/
def Setting.committed (E : Setting) (j : ℕ) : Out Reply → List (ℕ × Bytes)
  | (.ok (.commit (some _) _), p) => (p.view.map fun v => (j, E.lambda v.list)).toList
  | _ => []
/-- Each signature of s that holds on Λ under another name than c stands in the log. -/
def Setting.Unforged (E : Setting) (c : ℕ) (log : List (ℕ × Bytes)) (Λ : Bytes) (s : Sigs) : Prop :=
  ∀ x ∈ s, x.1 ≠ c → E.Signed x.1 "commit" Λ x.2 → (x.1, Λ) ∈ log
/-- Three commits on Λ, with no forged one. -/
def Setting.Quorum (E : Setting) (c : ℕ) (log : List (ℕ × Bytes)) (Λ : Bytes) : Prop :=
  ∃ s, E.Enough 3 "commit" Λ s ∧ E.Unforged c log Λ s

variable (C : Calls) (u : Purpose) (sk : ℕ → Bytes) (c : ℕ)
/-- The runs with party c corrupt. If wipes holds, a party may also start again at draw 0 with no report. -/
inductive Runs (wipes : Prop) : Lives → Prop
  | start {party} : (∀ j < 4, j ≠ c → ∃ fresh, C.drawn j u (sk j) 0 fresh = .ok (party j)) → Runs wipes ⟨party, []⟩
  | answer {w j x rq y} : Runs wipes w → j < 4 → j ≠ c → Request.read x = some rq → y = (C.env u).request (w.party j) rq →
    (∀ m ∈ y.2.disk.commits, m ∈ (w.party j).disk.commits ∨ (C.env u).Unforged c w.signed ((C.env u).lambda m.1) m.2.2) →
    Runs wipes ⟨update w.party j y.2, (C.env u).committed j y ++ w.signed⟩
  | other {w j x p} : Runs wipes w → j < 4 → j ≠ c →
    p = ((C.env u).finish (w.party j) x).2 ∨ p = ((C.env u).nameCoordinator (w.party j) x).2 → Runs wipes ⟨update w.party j p, w.signed⟩
  | restore {w j x p} : Runs wipes w → j < 4 → j ≠ c → C.restore j u (sk j) x = .ok p → p.disk = (w.party j).disk →
    Runs wipes ⟨update w.party j p, w.signed⟩
  | loss {w j x p} : Runs wipes w → j < 4 → j ≠ c → C.afterLoss j u (sk j) x = .ok p ∨ (∃ d, C.redraw j u (sk j) d x = .ok p) →
    Runs wipes ⟨update w.party j p, w.signed⟩
  | wiped {w j x p} : wipes → Runs wipes w → j < 4 → j ≠ c → C.drawn j u (sk j) 0 x = .ok p → Runs wipes ⟨update w.party j p, w.signed⟩

/-- **One list.** -/
structure OneList : Prop where
  /-- A signature in a reply Commit is on the digest that the log takes. -/
  logged : ∀ (E : Setting) j p rq s o p', E.request p rq = (.ok (.commit (some s) o), p') →
    ∃ Λ, E.committed j (E.request p rq) = [(j, Λ)] ∧ E.sig p.sk p.disk.me "commit" Λ = .ok s
  /-- At most one digest has three commits. -/
  one : ∀ (C : Calls) u sk c w, c < 4 → (∀ j < 4, j ≠ c → C.Sound j u (sk j)) → Runs C u sk c False w →
    ∀ Λ Λ', (C.env u).Quorum c w.signed Λ → (C.env u).Quorum c w.signed Λ' → Λ = Λ'
  /-- The commits on an honest disk are such a quorum. With one and WritesOnce.cubes, the step Cubes replies on one digest alone if no disk is wiped. -/
  disks : ∀ (C : Calls) u sk c wipes w, Runs C u sk c wipes w → ∀ j < 4, j ≠ c → ∀ m ∈ (w.party j).disk.commits,
    (C.env u).Quorum c w.signed ((C.env u).lambda m.1)

end Refine.StatelessKeygen
