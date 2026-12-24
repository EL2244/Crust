import Refine.GlazeLevers.Statement.Program
import Refine.GlazeLasting.Statement.Lanes
/-! # The lanes and claims of a call (section 3 of specs/glaze-lasting-levers.md, over section 7 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLevers
open Rust Classical Finset
open Common (Bytes)
open Glaze (F Four Hash stream draws)
open Glaze.Argument (sample)
open GlazeLasting (Terms nonzero)
open GlazeLasting.Check (Claim)
open _root_.Glaze.Lasting (root)

/-- The words psi and omega of lane l on the view. -/
def words (H : Hash) (L : Layout) (view : Bytes) (l : ℕ) : Option (List F × List F) := do
  let f := stream H "glaze-lasting/lane" [view, le 1 l]
  let (psi, i) ← draws (sample f) (L.masks + 1) 0
  let (omega, _) ← draws (nonzero f) L.sources i
  pure (psi, omega.map (↑))
namespace Layout
variable (L : Layout)
/-- pl: the masks that are odd take the first spare slots, and then the sources and the other masks take the next ones, rising. -/
def place (odd : ℕ → Prop) (s : ℕ) : ℕ :=
  let first (i : ℕ) : Prop := L.sources ≤ i ∧ odd (i - L.sources)
  if first s then Nat.count odd (s - L.sources) else Nat.count odd L.masks + Nat.count (¬ first ·) s
/-- The factors c_st, cross by cross, from the factors g of the crosses. Outside a unit c is zero. -/
def factors (g w omega : ℕ → F) : ℕ × ℕ → F := L.crosses.zipIdx.foldl (init := 0) fun c ((s, t, _), x) =>
  Function.update c (s, t) ((g x - 2 * ∑ r ∈ range s, w r * c (r, s) * c (r, t)) / (2 * (w s * omega s)))
def reduced (g w omega : ℕ → F) (s : ℕ) : F := w s * omega s ^ 2 + ∑ r ∈ range s, w r * L.factors g w omega (r, s) ^ 2
def form (g w omega : ℕ → F) (s : ℕ) : Terms := (s, omega s) :: (L.crosses.filter (·.1 = s)).map fun x => (x.2.1, L.factors g w omega (s, x.2.1))
end Layout

/-- One lane: the form and the place of each source and mask, the factors of Lf on these and on u, and its constant C. -/
structure Lane where
  forms : List Terms
  place : List ℕ
  linear : List F
  constant : F
instance : Inhabited Lane := ⟨⟨[], [], [], 0⟩⟩
namespace Lane
variable (L : Layout) (f : List (ℕ → F)) (psi omega q t : ℕ → F)
/-- The weighted sum of the formulas f at atom x, the factor 7 or 1, and F(x). -/
def sum (x : ℕ) : F := ∑ j ∈ range (L.masks + 1), psi j * f[j]! x
def times : F := if L.masks / 2 < Nat.count (fun j => ¬ IsSquare (sum L f psi (L.one + 1 + j))) L.masks then 7 else 1
def factor (x : ℕ) : F := times L f psi * sum L f psi x
/-- pl, w and psi'. -/
def spot : ℕ → ℕ := L.place fun j => ¬ IsSquare (factor L f psi (L.one + 1 + j))
def weight (s : ℕ) : F := L.weight (spot L f psi s)
def onSquare : ℕ → F := L.reduced (fun x => factor L f psi (L.crossed + x)) (weight L f psi) omega
/-- The lane on the formulas, the words and the opened values. -/
def of : Lane :=
  ⟨(List.range L.sources).map (L.form (fun x => factor L f psi (L.crossed + x)) (weight L f psi) omega) ++ (List.range L.masks).map fun j =>
      let x := factor L f psi (L.one + 1 + j); [(L.sources + j, root (if IsSquare x then x else x / 7))],
    (List.range L.squares).map (spot L f psi), (List.range (L.squares + 1)).map (-factor L f psi ·),
    times L f psi * ∑ j ∈ range (L.masks + 1), psi j * t j - factor L f psi L.one + ∑ s ∈ range L.sources, onSquare L f psi omega s * q s⟩
end Lane
structure Lanes where
  (coin group : ℕ)
  lanes : List Lane
namespace Lanes
/-- The five lanes for coin k of the pool and a group, on the record of its block and the view V1. -/
def of (H : Hash) (L : Layout) (far : ℕ) (ρ : Record) (k group : ℕ) (view : Bytes) : Option Lanes :=
  (fun x => ⟨k, group, x⟩) <$> (List.range 5).mapM fun l => (words H L view l).map fun x =>
    Lane.of L (L.formulas far (ρ.q L k) (ρ.t L k)) (x.1[·]!) (x.2[·]!) (ρ.q L k) (ρ.t L k)
variable (y : Lanes) (L : Layout)
/-- The terms of each difference on slots, by lane and value. -/
def differences : List Terms := (List.range 5).flatMap fun l => (List.range L.squares).map fun s =>
  (L.spare y.group l y.lanes[l]!.place[s]!, -1) :: y.lanes[l]!.forms[s]!.map fun x => (L.source y.coin x.1, x.2)
/-- The own shares of the differences, with no pad. -/
def shares (slots : List F) : List F := (y.differences L).map fun d => (d.map fun x => x.2 * slots[x.1]!).sum
/-- The equation of lane l, on the spare sums of the pool and the returned differences df. -/
def equation (spare df : List F) (l : ℕ) : Claim :=
  let x := y.lanes[l]!; let d (s : ℕ) := df[l * L.squares + s]!; let w (s : ℕ) := L.weight x.place[s]!
  ⟨(List.range (L.squares + 1)).map (fun s => (L.source y.coin s, x.linear[s]!)) ++
      (List.range L.squares).map (fun s => (L.spare y.group l x.place[s]!, -(2 * w s * d s))) ++ [(L.spare y.group l L.squares, -1)],
    spare[5 * y.group + l]! - x.constant + ∑ s ∈ range L.squares, w s * d s ^ 2⟩
def claims (spare df : List F) (lambda link : Four) : List Claim :=
  (y.differences L).zipIdx.map (fun (d, x) => ⟨d, df[x]!⟩) ++
  (List.ofFn fun j : Fin 4 => ⟨[(L.mu (y.coin / L.per) j, 1), (L.source y.coin L.squares, lambda j)], link j⟩) ++
  (List.range 5).map (y.equation L spare df)
/-- Coin and group lie in the pool, and each of the five lanes has its lengths, places and values. -/
def Fits : Prop := y.coin < L.coins ∧ y.group < L.groups ∧ y.lanes.length = 5 ∧ ∀ x ∈ y.lanes, x.forms.length = L.squares ∧ x.place.length = L.squares ∧
  x.linear.length = L.squares + 1 ∧ (∀ i ∈ x.place, i < L.squares) ∧ ∀ f ∈ x.forms, f.length ≤ 64 ∧ ∀ z ∈ f, z.1 < L.squares
end Lanes

end Refine.GlazeLevers
