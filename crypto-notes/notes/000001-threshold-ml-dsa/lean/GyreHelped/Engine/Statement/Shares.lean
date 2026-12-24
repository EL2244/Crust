import GyreHelped.Statement.Handoff
/-! # The shares of helped Gyre's engine: geometry, held values, programs

Helped Gyre prepares signing attempts on a committee of `M` helpers, of which at most `h` are corrupt. Each value of a batch
is a *packed* sharing: a polynomial over `ℤ/q` of degree at most `D₀ = h + κ - 1` whose values at `κ` *lane* points (the
*slots* of `proofs/gyre-helped.md`) are the values of `κ` attempts, one for each lane. Helper `j` (counted from 0) holds the point
`j + 1`, and lane `s` stands at `-s`; these points form an instance of `Handoff.Points` (`Geometry.points`, proved in
`GyreHelped.Engine.Proof.Shares.Points`). The coordinator is untrusted and carries every message.

**Held values.** A program is written once and read in several ways, as in the circuits of majority Gyre. It is generic in
the type `S` of what one holds of a shared value, a module over `ℤ/q` with a linear map `pub` that puts public lane values
into it. With `S = ℤ/q` and `pub` the value at a helper's point it is what that helper computes; with the lanes themselves
(`pub` the identity) it is the program run in the clear, all lanes side by side; with polynomials it is the sharing itself;
with vectors over helpers it is all helpers at once; and through a linear map that kills every polynomial of degree `D₀` (a
*residue*, with `pub = 0`) it shows how far a party's points are from fitting that degree.

**Shows.** A product of two shared values has a higher degree, so it cannot be held. A *show* asks the helpers for a sum of
products plus a part of low degree, each helper sends its value less a fresh *cover* (a random polynomial of degree `M - 1`
that is zero at every lane), and the coordinator sends back the lanes of the polynomial through all `M` values. A show here
is the list of its pairs and its low part, **kept unevaluated**: a linear map of held values sends a program to a program,
while it would not commute with the products. A *kept* show, whose value stays shared, is written by the program as the show
of its value less a fresh random sharing `r` from its tape, and its result is `r + pub o` for the opened lanes `o` (`kept`):
a sharing of degree `D₀` with the lanes of the show. Every show, kept or opened, is a relation that the batch check tests.

**Programs.** A circuit (`Circ`) asks rounds of shows and reads the opened lanes; it draws nothing, since its tape of random
sharings is an argument. A *plan* (`Plan`) is what one helper runs in a batch: dealings, rounds of shows, echoes, the taking of
a dealing, lists that open values at a degree, coins, sealed lists, and the end. `GyreHelped.Engine.Statement.Check`
builds the plan of a batch from a circuit. A plan reads its *inputs* (`Input`), the public answers that the coordinator
brings or that a hash gives. The game of the engine (`GyreHelped.Engine.Statement.Game`) decides which input a helper
accepts and what a coin is; this file only says what a plan does with an input.

**Maps.** The value at a helper's point, the lanes of a polynomial, and the interpolation of helpers' points at the lanes are
linear maps between held types, which respect `pub` where their degrees allow (`Check.Natural` uses this). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## The geometry -/

/-- A committee of `M` helpers, at most `h` of them corrupt, that prepares `κ` lanes at once. -/
structure Geometry where (M h κ : ℕ)
namespace Geometry
variable (g : Geometry)
/-- The degree of a sharing: `D₀ = h + κ - 1`. -/
def D₀ : ℕ := g.h + g.κ - 1
/-- The shape that the design asks for, with a wider range of `M` than its `2 ≤ M ≤ 128`: `1 ≤ κ ≤ h + 1` and `2 D₀ < M ≤ 1024`. Then the `M - h > D₀` honest helpers fix each
sharing, and a product of two sharings, of degree `2 D₀`, still lies below the `M` points. -/
def Ok : Prop := 1 ≤ g.κ ∧ g.κ ≤ g.h + 1 ∧ 2 * g.D₀ < g.M ∧ g.M ≤ 1024
end Geometry

/-- The point of helper `j`: `j + 1`. -/
def helperPt {M : ℕ} (j : Fin M) : Fq := ((j.val + 1 : ℕ) : Fq)
/-- The point of lane `s`: `-s`. -/
def lanePt {κ : ℕ} (s : Fin κ) : Fq := -((s.val : ℕ) : Fq)

/-! ## Held values and public values -/

/-- The polynomial of degree below `κ` that is 1 at lane `s` and 0 at the other lanes. -/
def laneBasis {κ : ℕ} (s : Fin κ) : Fq[X] := ∏ t ∈ univ.erase s, C (lanePt s - lanePt t)⁻¹ * (X - C (lanePt t))
/-- The polynomial of degree below `κ` through the lane values `ℓ`: the public value of a sharing. -/
def lanePoly (κ : ℕ) : (Fin κ → Fq) →ₗ[Fq] Fq[X] := ∑ s : Fin κ, (LinearMap.proj s).smulRight (laneBasis s)
/-- The value at `x` of a polynomial. -/
def evalAt (x : Fq) : Fq[X] →ₗ[Fq] Fq := Polynomial.leval x
/-- The lanes of a polynomial. -/
def toLanes (κ : ℕ) : Fq[X] →ₗ[Fq] (Fin κ → Fq) := LinearMap.pi fun s => evalAt (lanePt s)
/-- The points of a polynomial at all `M` helpers. -/
def toHelpers (M : ℕ) : Fq[X] →ₗ[Fq] (Fin M → Fq) := LinearMap.pi fun j => evalAt (helperPt j)
/-- The public value at `x`: the value there of the polynomial of degree below `κ` through the lanes. With `x` a helper's
point, this is what that helper holds of a public value. -/
def At (κ : ℕ) (x : Fq) : (Fin κ → Fq) →ₗ[Fq] Fq := evalAt x ∘ₗ lanePoly κ
/-- What all `M` helpers hold of public lane values. -/
def atHelpers (M κ : ℕ) : (Fin κ → Fq) →ₗ[Fq] (Fin M → Fq) := toHelpers M ∘ₗ lanePoly κ
/-- The Lagrange weight of helper `a` among the helpers `J`, at the point `x`. -/
def helperWeight {M : ℕ} (J : Finset (Fin M)) (a : Fin M) (x : Fq) : Fq :=
  ∏ b ∈ J.erase a, (x - helperPt b) * (helperPt a - helperPt b)⁻¹
/-- The lanes of the polynomial of degree below `|J|` through the points of the helpers `J`. When the points of `J` fit a
sharing of degree below `|J|`, these are its lanes; for `J` a set of `D₀ + 1` honest helpers this reads the sharing through the
honest points alone, whatever the corrupt helpers hold. -/
def throughLanes {M : ℕ} (κ : ℕ) (J : Finset (Fin M)) : (Fin M → Fq) →ₗ[Fq] (Fin κ → Fq) :=
  LinearMap.pi fun s => ∑ a ∈ J, helperWeight J a (lanePt s) • LinearMap.proj a
/-- The points of helpers `v` lie, on the helpers `J`, on a polynomial of degree at most `d`. -/
def FitsOn {M : ℕ} (J : Finset (Fin M)) (d : ℕ) (v : Fin M → Fq) : Prop :=
  ∃ P : Fq[X], P.natDegree ≤ d ∧ ∀ j ∈ J, P.eval (helperPt j) = v j
/-- The first `d + 1` helpers of `J`, by index. -/
def firstOf {M : ℕ} (J : Finset (Fin M)) (d : ℕ) : Finset (Fin M) := J.filter fun a => #(J.filter (· < a)) ≤ d
/-- The *residue* on the helpers `J` at degree `d`: at each helper of `J`, its point less that of the polynomial of degree at
most `d` through the first `d + 1` helpers of `J`. It reads the points of `J` alone, so with `J` a set of honest helpers it is
fixed by honest points. It is zero exactly when the points fit degree `d` on `J` (if `J` has more than `d` members), and it
kills every public value when `κ ≤ d + 1`. -/
def residue {M : ℕ} (J : Finset (Fin M)) (d : ℕ) : (Fin M → Fq) →ₗ[Fq] (J → Fq) :=
  LinearMap.pi fun a : J => LinearMap.proj a.1 - ∑ b ∈ firstOf J d, helperWeight (firstOf J d) b (helperPt a.1) • LinearMap.proj b

/-- **Maps.** Let the `M` helpers and `κ` lanes have distinct points (`M + κ ≤ q`), and let `J` be a set of helpers. If `J` has
at least `κ` members, the interpolation through `J` at the lanes gives back the lanes of a public value that the helpers hold. If
`J` has more than `d` members, the residue on `J` at degree `d` is zero exactly on points that fit degree `d` on `J`, and it kills
every public value when `κ ≤ d + 1`. -/
def Maps : Prop := ∀ (M κ : ℕ) (J : Finset (Fin M)) (d : ℕ), M + κ ≤ q →
  (κ ≤ #J → throughLanes κ J ∘ₗ atHelpers M κ = LinearMap.id) ∧
  (d < #J → ∀ v, residue J d v = 0 ↔ FitsOn J d v) ∧
  (d < #J → κ ≤ d + 1 → residue J d ∘ₗ atHelpers M κ = 0)

/-! ## Shows -/

/-- A show: `∑ x y + lin`, a sum of products of held values and a held part of low degree, kept unevaluated. -/
structure Show (S : Type) where (pairs : List (S × S)) (lin : S)
/-- A show read through a map of held values. -/
def Show.map {S S' : Type} (f : S → S') (x : Show S) : Show S' := ⟨x.pairs.map (Prod.map f f), f x.lin⟩
/-- The value of a show, where held values can be multiplied: at a helper's point, on lanes, on polynomials. -/
def Show.value {S : Type} [CommRing S] (x : Show S) : S := (x.pairs.map fun p => p.1 * p.2).sum + x.lin
/-- The result of a kept show whose mask is `r`, after the lanes `o` opened: a sharing of degree `D₀` with the lanes of the
show's value. -/
def kept {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S) (r : S) (o : Fin κ → Fq) : S :=
  r + pub o

/-! ## Circuits -/

/-- A circuit on held values `S` with `κ` lanes: it asks for a round of shows and reads the opened lanes of each, or ends with a
result. -/
inductive Circ (κ : ℕ) (S α : Type)
  | ret (a : α)
  | ask (v : List (Show S)) (k : List (Fin κ → Fq) → Circ κ S α)
namespace Circ
variable {κ : ℕ} {S S' α β : Type}
def bind : Circ κ S α → (α → Circ κ S β) → Circ κ S β
  | ret a, f => f a
  | ask v k, f => ask v fun o => (k o).bind f
instance : Monad (Circ κ S) := { pure := .ret, bind := Circ.bind }
/-- A circuit read through a map of held values and a map of results. -/
def map (f : S → S') (g : α → β) : Circ κ S α → Circ κ S' β
  | ret a => ret (g a)
  | ask v k => ask (v.map (Show.map f)) fun o => (k o).map f g
/-- The run in the clear on lanes, where each show opens its true lanes: the shows of each round, and the result. -/
def run : Circ κ (Fin κ → Fq) α → List (List (Show (Fin κ → Fq))) × α
  | ret a => ([], a)
  | ask v k => (v :: (k (v.map Show.value)).run.1, (k (v.map Show.value)).run.2)
end Circ

/-! ## Plans -/

/-- Sixteen values: an element of the field of coins (`Check`), or what one holds of one. -/
abbrev Ext (S : Type) := Fin 16 → S
/-- What a coin is for: the coin of the check's joining (`coin 0`) or of a fold (`coin (f + 1)`), the degree test's coin, or
the coin of key generation's test of form. -/
inductive Tag | coin (i : ℕ) | degree | form
  deriving DecidableEq

/-- What one helper runs in a batch, on held values `S`, with a result of type `α` at the end. -/
inductive Plan (κ : ℕ) (S α : Type)
  /-- The helper deals its part of `randoms` random sharings of degree `D₀` and of `covers` covers, `⌈n/(M - h)⌉` dealings for `n` outputs, which a take
  extracts from the dealings of all helpers. -/
  | deal (randoms covers : ℕ) (k : Plan κ S α)
  /-- A round of shows. The helper sends each value less the next cover; the coordinator sends back the lanes of each. -/
  | show (v : List (Show S)) (k : List (Fin κ → Fq) → Plan κ S α)
  /-- An echo: the helper sends each other helper a MAC on its digest of all common data, and goes on once it has tested all
  of theirs. -/
  | echo (k : Plan κ S α)
  /-- The helper takes the sharings that the helpers dealt it, which fill its tape. -/
  | take (k : Plan κ S α)
  /-- A list: the helper opens each value, which must fit its degree. It sends its points, the coordinator sends all `M`
  lists to all, and the plan reads the polynomial through each value's points. -/
  | list (v : List (S × ℕ)) (k : List Fq[X] → Plan κ S α)
  /-- A coin for the tag, hashed from the batch, the tag and the helper's inputs so far with the coins struck out
  (`Input.hashed`). -/
  | coin (tag : Tag) (k : Ext Fq → Plan κ S α)
  /-- A sealed list: as a list, and the helper sends its list to each other helper under one MAC on the points and its digest,
  so that the list is also an echo. -/
  | sealed (v : List (S × ℕ)) (k : List Fq[X] → Plan κ S α)
  /-- The end of a batch that the helper passed, with its outputs. -/
  | pass (a : α)
  | stop

/-- A public answer that a plan reads. -/
inductive Input (κ : ℕ)
  /-- The helper's dealing has gone out. -/
  | dealt
  /-- The opened lanes of a round of shows. -/
  | shown (o : List (Fin κ → Fq))
  | echoed
  | taken
  /-- The polynomials of a list. -/
  | listed (ps : List Fq[X])
  | coin (r : Ext Fq)
  /-- The polynomials of a sealed list. -/
  | sealed (ps : List Fq[X])

/-- The inputs that a coin's hash reads: all inputs so far but the coins, which are the hash's own outputs. -/
def Input.hashed {κ : ℕ} (V : List (Input κ)) : List (Input κ) := V.filter fun | .coin _ => false | _ => true

namespace Plan
variable {κ : ℕ} {S S' α β : Type}
/-- A plan read through a map of held values and a map of results. -/
def map (f : S → S') (g : α → β) : Plan κ S α → Plan κ S' β
  | .deal r c k => .deal r c (k.map f g)
  | .show v k => .show (v.map (Show.map f)) fun o => (k o).map f g
  | .echo k => .echo (k.map f g)
  | .take k => .take (k.map f g)
  | .list v k => .list (v.map (Prod.map f id)) fun ps => (k ps).map f g
  | .coin t k => .coin t fun r => (k r).map f g
  | .sealed v k => .sealed (v.map (Prod.map f id)) fun ps => (k ps).map f g
  | .pass a => .pass (g a)
  | .stop => .stop
/-- The plan, and then `k` on its result once it passes. -/
def bind (c : Plan κ S α) (k : α → Plan κ S β) : Plan κ S β :=
  match c with
  | .deal r c' k' => .deal r c' (k'.bind k)
  | .show v k' => .show v fun o => (k' o).bind k
  | .echo k' => .echo (k'.bind k)
  | .take k' => .take (k'.bind k)
  | .list v k' => .list v fun ps => (k' ps).bind k
  | .coin t k' => .coin t fun r => (k' r).bind k
  | .sealed v k' => .sealed v fun ps => (k' ps).bind k
  | .pass a => k a
  | .stop => .stop
/-- The plan after one input. An input of another kind, or a list of answers of the wrong length, ends it. -/
def after : Plan κ S α → Input κ → Plan κ S α
  | .deal _ _ k, .dealt => k
  | .show v k, .shown o => if o.length = v.length then k o else .stop
  | .echo k, .echoed => k
  | .take k, .taken => k
  | .list v k, .listed ps => if ps.length = v.length then k ps else .stop
  | .coin _ k, .coin r => k r
  | .sealed v k, .sealed ps => if ps.length = v.length then k ps else .stop
  | _, _ => .stop
/-- The plan after a list of inputs. -/
def run (c : Plan κ S α) (V : List (Input κ)) : Plan κ S α := V.foldl after c
/-- The plan has ended in a pass. -/
def Passed : Plan κ S α → Prop | .pass _ => True | _ => False
/-- The plan has stopped. -/
def Stopped : Plan κ S α → Prop | .stop => True | _ => False
end Plan
end GyreHelped.Engine
