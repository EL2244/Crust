import Refine.Rime87.Statement.Outside
import Refine.Rime87.Abs.Poly
import Refine.Rime87.Proof.Served
/-! # How values of the crate read as values of the model

Polynomials are arrays of 256 words, vectors are lists of them, and the model holds vectors flat. These readings serve the
proofs. The statement does not depend on them. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed

abbrev Red (v : List Poly) : Prop := In 0 q v
/-- v holds the residues x. -/
def IsVq (n : ℕ) (v : List Poly) (x : Vec n Fq) : Prop := v.length = n ∧ Red v ∧ vq n v = x
/-- x holds y, with coefficients of size at most b. -/
def IsPair (b : ℕ) (x : arith.Pair) (y : Pair) : Prop :=
  Sized x ∧ pair x = y ∧ In (-b) (b + 1) x.one.val ∧ In (-b) (b + 1) x.two.val

/-- The word names the set S and nothing beyond it. -/
def IsSet {n : ℕ} (s : U16) (S : Finset (Fin n)) : Prop := s.val = Encoding.setNo S
def IsParty {n : ℕ} (j : U16) (i : Fin n) : Prop := j.val = i.val + 1
/-- The words name the parties, or the sets, of a list. -/
def AreParties {n : ℕ} (l : List U16) (x : List (Fin n)) : Prop := nats l = x.map (·.val + 1)
def AreSets {n : ℕ} (l : List U16) (x : List (Finset (Fin n))) : Prop := nats l = x.map Encoding.setNo

/-- The code's row holds the model's row of the mode, with sessions that are not bound. -/
structure IsRow (r : params.Row) (ρ : Row) : Prop where
  (mem : ρ ∈ served) (suite : r.suite = suiteName ρ) (bound : r.bound = false)
  (level : Is87 r.level) (t : r.t.val = ρ.t) (n : r.n.val = ρ.n)
  (piece : nats r.piece.val = match ρ.dist with | .gauss a b => [a, b] | .uniform => [0, 0])
  (attempts : r.attempts.val = ρ.K) (hidden : r.hidden.val = ρ.hidden) (tilt : r.tilt.val = ρ.tilt) (off : r.off.val = ρ.off)
  (filter : r.filter.val = 3042) (d : r.d.val = ρ.L)
  (places : ∃ x, r.places.val = [x] ∧ x.v.val = ρ.V ∧ x.ln_m.val = ρ.lnMZ ∧ x.nom.val = ρ.nom ∧ x.nb.val = ρ.nb)
  (estimate : ints r.estimate.val = [0, 0, 0, 0, 0, 0, 0]) (bases : r.bases.val = []) (wanted : r.wanted = decide (Form.mode = .wanted))
/-- The crate's name of the form. -/
def formName : params.Form := if Form.mode = .flags then .Flags else .Masked
@[simp] theorem formName_open : formName = .Open ↔ False := by unfold formName; split <;> simp
@[simp] theorem formName_stamped : formName = .Stamped ↔ False := by unfold formName; split <;> simp
@[simp] theorem formName_plain : formName = .Plain ↔ False := by unfold formName; split <;> simp
@[simp] theorem formName_flags : formName = .Flags ↔ Form.mode = .flags := by unfold formName; split <;> simp [*]
@[simp] theorem formName_masked : formName = .Masked ↔ Form.mode ≠ .flags := by unfold formName; split <;> simp [*]
theorem IsRow.form {r : params.Row} {ρ : Row} (hr : IsRow r ρ) : params.Row.form r = ok formName := by
  unfold params.Row.form; rw [hr.suite, suiteName, formName]; split_ifs <;> rfl
open Classical in
theorem form_eq (a b : params.Form) : params.Form.Insts.CoreCmpPartialEqForm.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [params.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, params.Form.read_discriminant]
/-- The input of a framed hash so far: its head, and the parts. -/
def IsFrame (f : frame.Framed) (head : String) (parts : List Bytes) : Prop := bytes f.input.val = Encoding.frame head parts
end Rime.Mldsa87.MaskedForm.Tie
