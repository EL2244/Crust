import Gyre.Engine.Statement.Game
/-! # The program on sharings

For a good suite a batch's program runs on polynomials as it runs on shares (`Gyre.Adaptive.OnShares`). Proofs read these
definitions, and the reduction for adaptive corruption runs them. One run on polynomials costs about `2f + 1` runs on shares. -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {S : Type}

/-- `program` over any algebra. -/
def programIn [CommRing S] [Algebra Fq S] (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S) :
    Task p → Plan S
  | .keygen => if 2944 + 11544 ≤ n then keygen E τ else .stop
  | .sign name w B => if 2944 ≤ n then sign Γ H (name.rho, E name.rho) name.t s1 w (min B ((n - 2944) / Γ.len)) τ else .stop
/-- The kind of a node (0 sum, 3 show, 4 tell, 7 store), its values and its note. -/
def Plan.front : Plan S → ℕ × List S × Note
  | .sum v _ => (0, v, []) | .coin _ => (1, [], []) | .echo _ => (2, [], []) | .show v n _ => (3, v, n) | .tell v _ => (4, v, [])
  | .lock _ => (5, [], []) | .ask _ => (6, [], []) | .store .. => (7, [], []) | .stop => (8, [], [])
/-- The polynomial with these coefficients. -/
def Poly.poly (c : Poly p) : Fq[X] := ∑ k, monomial k.val (c k)
/-- The listed members outside `p.C` whose points `v` pass the test of the header `k`. Under adaptive corruption they include fallen
members. The challenge is not checked against `G` here, so the points may lie off degree `f` at a transcript that no member accepted. -/
def passing (M : Members p) (k : Header p) (v : Party p → Rows p Fq) : Finset (Party p) :=
  {j | j ∉ p.C ∧ (M j).isSome ∧ ∑ e, point j ^ e.val • k.sigma e = total k.gamma (v j)}
/-- Row `t` of dealer `i`: its own polynomial if the header has no points, and else the interpolation of the points that pass. -/
def rowPoly (ω : Coins p) (M : Members p) (h : Party p → Option (Header p)) (i : Party p) (t : Fin (p.rows + 16)) : Fq[X] :=
  match h i with
  | some k => match k.points with
    | some v => ∑ j ∈ passing M k v, C (v j t) * ∏ i ∈ (passing M k v).erase j, C (point j - point i)⁻¹ * (X - C (point i))
    | none => (trim k.rows (ω.of ((M i).getD 0)) t).poly
  | none => (trim 0 (ω.of ((M i).getD 0)) t).poly
/-- The sharing of the extracted value `x`. -/
def tapePoly (ω : Coins p) (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (x : ℕ) : Fq[X] :=
  ∑ i ∈ D, C (point i ^ (x % (#D - p.f))) * nth (rowPoly ω M h i) (x / (#D - p.f))
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
/-- The sharing of `s₁` under a name: what the key generation's program stores, run on polynomials. -/
def keyPoly (ω : Coins p) (name : Name p) : Vec 5 Fq[X] :=
  match name.view with
  | .dealt D h :: V => match ((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω name.members D h) (.keygen : Task p)).run V).1 with
    | .store _ _ s1 => s1
    | _ => 0
  | _ => 0
/-- The sharing of the key that a task uses. -/
def Task.keyPoly (ω : Coins p) : Task p → Vec 5 Fq[X] | .sign name .. => Engine.keyPoly Γ H E ω name | _ => 0
/-- The program on sharings after the transcript `V`. -/
def sharing (ω : Coins p) (sid : Sid p) : View p → Plan Fq[X] × Bool
  | .dealt D h :: V => (programIn Γ H E (size sid D) (sid.1.keyPoly Γ H E ω) (tapePoly ω sid.2 D h) sid.1).run V
  | _ => (.stop, false)
/-- The program with no values. For a good suite it has the shape of each run along the transcript. -/
def skeleton (sid : Sid p) : View p → Plan PUnit × Bool
  | .dealt D _ :: V => (programIn Γ H E (size sid D) 0 0 sid.1).run V
  | _ => (.stop, false)
end Gyre.Engine
