import Sylvanite.Proof.Math.Passwords.WebTieBegin
import Sylvanite.Proof.Math.Passwords.WebTieFault
import Sylvanite.Proof.Math.Passwords.ToolsBytes
/-! Lists of related entries. -/
namespace Sylvanite.Pw.Web
open Final Harden Back
open Sylvanite.Comp hiding pure
variable {K St SK τ : Type} {h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)} {shape : Bytes → Option Shape} {b : Bool}

theorem prefix_get {α} {l l' : List α} (p : l <+: l') {n : ℕ} {a} (e : l[n]? = some a) : l'[n]? = some a := by
  obtain ⟨t, rfl⟩ := p
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem rel_get {α β} {P : α → β → Prop} {a e} (h : List.Forall₂ P a e) (i : ℕ) : Option.Rel P a[i]? e[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons x _ ih => cases i; exacts [.some x, ih _]

theorem rel_set {α β} {P : α → β → Prop} {a c} (h : List.Forall₂ P a c) (i : ℕ) {x y} (p : P x y) :
    List.Forall₂ P (a.set i x) (c.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons z t ih => cases i; exacts [.cons p t, .cons z (ih _)]

end Sylvanite.Pw.Web
