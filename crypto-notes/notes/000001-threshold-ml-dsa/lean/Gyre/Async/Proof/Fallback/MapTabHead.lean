import Gyre.Async.Proof.Signing.MapTabChain
import Gyre.Async.Statement.Game.Calls
open Common
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Gyre.Async.Luck.Deal Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]

theorem coord_cases (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (i : ℕ) (prev : List Shape) (t : ℕ) :
    let p := tripleAt (coordClaims c (inAll Fq L) s i prev) t
    (p.1 = 0 ∧ p.2.1 = 0) ∨ prev = [] ∧ ∃ k < s.chunks, ∃ q : Fin 3584, ∀ x : Val → V L,
        evL x p.1 = inAll Fq L q (x (.opn k)) ∧ evL x p.2.1 = inAll Fq L q (x (.opn k) - 1) := by
  by_cases hp : prev = []
  · subst hp
    exact (Whole.coord_cases c (inAll Fq L) s i t).imp_right fun h => ⟨rfl, h⟩
  · exact .inl (by simp [tripleAt, coordClaims, hp])

section Proved
variable (τ : Place (V L) → V L) (c : Ctx Fq (V L) ℕ) (s : Sid ℕ (V L)) (i : ℕ)
  (prev : List Shape) (N : List ℕ) (ro : List (List (Leaf ℕ (V L))))
def yForm (t : ℕ) : AForm Fq (V L) Val := (tripleAt (coordClaims c (inAll Fq L) s i prev) t).2.1
def dealChain : Calls (V L) := chain fun last v => τ (.deal s i (if last then 2 else 1) ⟨prev, N, ro, v, []⟩)
end Proved

variable {s : Sid ℕ (V L)} {i : ℕ}
  {H : Header ℕ (V L)} {ks : List (List (V L))} {sh : Share (V L)}
theorem mkHeader_parts (c : Ctx Fq (V L) ℕ) {prev : List Shape} {N : List ℕ} (h : H = c.mkHeader s i prev N ks sh) :
    c.masked s i prev N H.roots (c.dealTot s i prev N ks sh) = H.masked ∧ ∀ k < 3, H.shown.getD k [] =
      (List.range (s.f + 1)).map fun x => (c.forms s i prev N H.roots H.masked k).ev fun v => c.dealPt s i prev N ks sh v x := by
  subst h
  exact ⟨rfl, fun _ hk => Dealing.shown_mkHeader hk⟩
end Gyre.Async.Fallback
