import Mathlib
/-! # Late release: a release follows a certificate

A log of votes in the order in which they were cast. Signatures are ideal: an honest party's vote stands in the log
only if it cast it, while corrupt parties add any votes. A finalize vote of view u, and a notarize or nullify vote of
view u + 1, carry the release of u. -/
namespace Seed.OwnKeys.Late
open Classical Finset

inductive Kind | notarize | nullify | finalize
/-- A nullify vote names no block, so its last field is not read. -/
structure Vote (N : ℕ) where
  (party : Fin N) (kind : Kind) (view block : ℕ)
variable {N : ℕ} (T : ℕ) (honest : Finset (Fin N))
/-- The parties that cast a vote of view u that P admits. -/
noncomputable def voters (log : List (Vote N)) (P : Vote N → Prop) (u : ℕ) : Finset (Fin N) :=
  univ.filter fun j => ∃ v ∈ log, v.party = j ∧ P v ∧ v.view = u
def Vote.For (c : Kind) (b : ℕ) (v : Vote N) : Prop := v.kind = c ∧ (c = .nullify ∨ v.block = b)
/-- T parties cast votes of one kind on one block of view u, or nullify it. -/
def Certified (log : List (Vote N)) (u : ℕ) : Prop := ∃ c b, T ≤ #(voters log (Vote.For c b) u)
/-- The rule of Simplex with one leader a view, who may equivocate, and no vote ahead: an honest finalize vote of u
follows a certificate of u, and an honest notarize or nullify vote of u + 1 follows a certificate of u or of u + 1. The
log grows at its head. -/
def Ruled : List (Vote N) → Prop
  | [] => True
  | v :: log => Ruled log ∧ (v.party ∈ honest → match v.kind with
      | .finalize => Certified T log v.view
      | _ => v.view = 0 ∨ Certified T log (v.view - 1) ∨ Certified T log v.view)
def Vote.Carries (v : Vote N) (u : ℕ) : Prop := match v.kind with | .finalize => v.view = u | _ => v.view = u + 1

/-- Order. With at most f corrupt parties and f < T, an honest vote that carries the release of u comes after votes of
T - f honest parties on u. -/
def Order : Prop := ∀ (N T f : ℕ) (honest : Finset (Fin N)) (v : Vote N) (log : List (Vote N)) (u : ℕ),
  #honestᶜ ≤ f → f < T → Ruled T honest (v :: log) → v.party ∈ honest → v.Carries u →
    T - f ≤ #(honest ∩ voters log (fun _ => True) u)
/-- The link to the secrecy game. While u has no certificate, the parties whose release of u is
known (the corrupt ones, and those with a vote that carries it) number at most f, below the threshold f + 1. -/
def Shut : Prop := ∀ (N T f : ℕ) (honest : Finset (Fin N)) (log : List (Vote N)) (u : ℕ),
  #honestᶜ ≤ f → f < T → Ruled T honest log → ¬ Certified T log u →
    #(honestᶜ ∪ univ.filter fun j => ∃ v ∈ log, v.party = j ∧ v.Carries u) < f + 1
/-- Counting. Any N - f signers hold f + 1 of 2f + 1 slots. -/
def Count : Prop := ∀ (N f : ℕ) (slots signers : Finset (Fin N)), #slots = 2 * f + 1 → N - f ≤ #signers →
  f + 1 ≤ #(slots ∩ signers)
end Seed.OwnKeys.Late
