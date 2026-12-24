import Seed.Statement.Mac
/-! # The dealing and the openings: binding, hiding, decoding, extraction and squares

A dealer shares U values at degree d and adds k blinding polynomials. After a hash of its posts fixes the Hankel
weights g, it publishes the response Z = blind + Hankel(g) F, k polynomials of degree d, and each member checks its own
point against Z. These statements are about one dealing with g uniform; the protocol's hash makes g a random oracle's
answer, and a union over its calls and over the sets of d + 2 members (d + 1 beside the point 0 for sharings of zero) gives the bound on the event Split in
proofs/varve.md (section 1) and, at degree 2f, in proofs/varve-keys.md. -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The values y at the points of H lie on one polynomial of degree at most d. -/
def OnPoly (d : ℕ) (H : Finset F) (y : F → F) : Prop := ∃ P : F[X], P.natDegree ≤ d ∧ ∀ j ∈ H, P.eval j = y j

/-- Binding. Let the members of H hold points P j of U dealt values and B j of k blinds, fixed before g. If the points of
some value on H lie on no polynomial of degree at most d, then at most a share 1/|F|^k of the weights g let any response
Z of degree at most d pass every check on H. (At degree 2f with constant 0, put 0 in H with zero points.) -/
def Binding : Prop := ∀ (d k U : ℕ) (H : Finset F) (P : F → Fin U → F) (B : F → Fin k → F), 0 < U →
  (∃ i, ¬ OnPoly d H fun j => P j i) →
    share (fun g : Fin (k + U - 1) → F => ∃ Z : Fin k → F[X], (∀ c, (Z c).natDegree ≤ d) ∧
      ∀ j ∈ H, ∀ c, (Z c).eval j = B j c + hankel k g (P j) c) ≤ 1 / Fintype.card F ^ k

/-- Entry i + c of g, or zero past its end: the weights of row c of a Hankel matrix. -/
def weight {m : ℕ} (g : Fin m → F) (c i : ℕ) : F := if h : c + i < m then g ⟨c + i, h⟩ else 0

/-- A polynomial of degree at most d given by its constant and d further coefficients. -/
def poly {d} (c : F) (r : Fin d → F) : F[X] := C c + ∑ i : Fin d, C (r i) * X ^ (i.val + 1)

/-- Hiding. For a set W of at most d members (none at 0), the points at W of the dealt polynomials and of the blinds,
with the response Z, have one law whatever the dealt values x, when further coefficients and blinds are uniform. -/
def Hiding : Prop := ∀ (d k U : ℕ) (W : Finset F) (g : Fin (k + U - 1) → F) (x x' : Fin U → F), #W ≤ d → 0 ∉ W →
  ∀ E : (F → Fin U → F) → (F → Fin k → F) → (Fin k → F[X]) → Prop,
    share (fun z : (Fin U → Fin d → F) × (Fin k → F) × (Fin k → Fin d → F) =>
      E (fun j i => if j ∈ W then (poly (x i) (z.1 i)).eval j else 0)
        (fun j c => if j ∈ W then (poly (z.2.1 c) (z.2.2 c)).eval j else 0)
        fun c => poly (z.2.1 c) (z.2.2 c) + ∑ i : Fin U, C (weight g c.val i.val) * poly (x i) (z.1 i)) =
    share (fun z : (Fin U → Fin d → F) × (Fin k → F) × (Fin k → Fin d → F) =>
      E (fun j i => if j ∈ W then (poly (x' i) (z.1 i)).eval j else 0)
        (fun j c => if j ∈ W then (poly (z.2.1 c) (z.2.2 c)).eval j else 0)
        fun c => poly (z.2.1 c) (z.2.2 c) + ∑ i : Fin U, C (weight g c.val i.val) * poly (x' i) (z.1 i))

/-- Decoding. If at most f senders lie and the others send points of a polynomial P of degree at most f, then any
polynomial of degree at most f on which 2f + 1 senders lie is P. -/
def Decoding : Prop := ∀ (f : ℕ) (senders corrupt : Finset F) (y : F → F) (P Q : F[X]), #corrupt ≤ f → P.natDegree ≤ f →
  Q.natDegree ≤ f → (∀ j ∈ senders \ corrupt, y j = P.eval j) →
    2 * f + 1 ≤ #{j ∈ senders | Q.eval j = y j} → Q = P

/-- The Lagrange polynomial of the node -(l + 1) among the nodes -1, ..., -(f + 1). -/
def basis (f : ℕ) (l : Fin (f + 1)) : F[X] :=
  ∏ m ∈ univ.erase l, (X + C ((m.val : F) + 1)) * C (((m.val : F) + 1) - ((l.val : F) + 1))⁻¹

/-- Packed opening. A column holds f + 1 shared values v_l at the points -1, ..., -(f + 1): its sharing at member h is
the sum over l of basis l (Z) G_l(h), where G_l shares v_l. Member h sends member r this sum at Z = r, and r decodes it
at 0. So the members' results are the values at r of the polynomial V = sum of v_l basis l, which all decode as a
codeword, and V reads v_m at -(m + 1) when the nodes are distinct in F. The claim bounds no degree. -/
def Packing : Prop := ∀ (f : ℕ) (G : Fin (f + 1) → F[X]) (r : F),
  (∑ l : Fin (f + 1), C ((basis f l).eval r) * G l).eval 0 =
    (∑ l : Fin (f + 1), C ((G l).eval 0) * basis f l).eval r ∧
  ((∀ l m : Fin (f + 1), ((l.val : F) = m.val → l = m)) →
    ∀ m : Fin (f + 1), (∑ l : Fin (f + 1), C ((G l).eval 0) * basis f l).eval (-((m.val : F) + 1)) = (G m).eval 0)

/-- Extraction. From one value y_j of each counted dealer j in D, the values sum over j of j^i y_j for i < |D| - f are
uniform and independent, given the values of any f dealers (the corrupt ones), when the others are uniform. -/
def Extraction : Prop := ∀ (f : ℕ) (D corrupt : Finset F) (yc : F → F), corrupt ⊆ D → #corrupt ≤ f →
  ∀ E : (Fin (#D - f) → F) → Prop,
    share (fun y : D → F => E fun i => ∑ j : D, (j : F) ^ i.val * (if (j : F) ∈ corrupt then yc j else y j)) =
      share E

/-- The opening of a square shows a^2 alone. A is a polynomial of degree at most f with A(0) = a, and ζ one of degree
at most 2f with ζ(0) = 0, both uniform otherwise. Beside the points of A and ζ at a set W of at most f members (none at
0), the opened polynomial A^2 + ζ has one law for a and for -a. -/
def Squares : Prop := ∀ (f : ℕ) (W : Finset F) (a : F), #W ≤ f → 0 ∉ W →
  ∀ E : (F → F × F) → F[X] → Prop,
    share (fun z : (Fin f → F) × (Fin (2 * f) → F) =>
      E (fun j => if j ∈ W then ((poly a z.1).eval j, (poly 0 z.2).eval j) else (0, 0))
        (poly a z.1 ^ 2 + poly 0 z.2)) =
    share (fun z : (Fin f → F) × (Fin (2 * f) → F) =>
      E (fun j => if j ∈ W then ((poly (-a) z.1).eval j, (poly 0 z.2).eval j) else (0, 0))
        (poly (-a) z.1 ^ 2 + poly 0 z.2))

def Claim : Prop := Binding (F := F) ∧ Hiding (F := F) ∧ Decoding (F := F) ∧ Packing (F := F) ∧
  Extraction (F := F) ∧ Squares (F := F)
end Seed.Dealing
