import Refine.GlazeLasting.Statement.Program
/-! # The lanes and claims of a call (section 7 of specs/glaze-lasting.md)

Places, factors and weights are those of the model Glaze.Lasting, on the formulas of the called coin. -/
noncomputable section
namespace Refine.GlazeLasting
open Rust Classical
open Common (Bytes)
open Glaze (F Four Hash Flow stream firstKept draws)
open Glaze.Argument (sample)
open Check (Claim)
open _root_.Glaze.Lasting (Sq Draw)

namespace Layout
variable (L : Layout)
abbrev Model := Glaze.Lasting.Coin Moulin.P L.sources L.masks 1 (L.masks + 1)
/-- The number of a source or a mask among the atoms, and all of them in this order. -/
def number : Sq L.sources L.masks → ℕ | .inl i => i | .inr m => L.sources + m
def all : List (Sq L.sources L.masks) := (List.finRange _).map .inl ++ (List.finRange _).map .inr
/-- The model's coin with the formulas f. -/
def coin (f : List (ℕ → F)) : L.Model :=
  ⟨fun o m => f[o.val]! (L.one + 1 + m), fun o s => f[o.val]! (L.number s), fun o _ => f[o.val]! L.squares, fun o => f[o.val]! L.one⟩
end Layout

/-- A word that is not zero. -/
def nonzero (f : Flow) : ℕ → Option (Fˣ × ℕ) := firstKept 6 (fun x =>
  let v := number x % 2 ^ 44; if h : v < Moulin.P ∧ (v : F) ≠ 0 then some (.mk0 v h.2) else none) f
/-- The words of lane l on the view. -/
def words (H : Hash) (L : Layout) (view : Bytes) (l : ℕ) : Option (Draw Moulin.P L.sources (L.masks + 1)) := do
  let f := stream H "glaze-lasting/lane" [view, le 1 l]
  let (psi, i) ← draws (sample f) (L.masks + 1) 0
  let (omega, _) ← draws (nonzero f) L.sources i
  pure (fun o => psi[o.val]!, fun s => omega[s.val]!)

/-- One lane: sc and pl by source and mask, the factors of Lf on these and on u, and its constant C. -/
structure Lane where
  scale : List F
  place : List ℕ
  linear : List F
  constant : F
instance : Inhabited Lane := ⟨⟨[], [], [], 0⟩⟩
def Lane.of (L : Layout) (κ : L.Model) (ρ : Draw Moulin.P L.sources (L.masks + 1)) (q t : ℕ → F) : Lane :=
  ⟨L.all.map (κ.sc 7 ρ), L.all.map (κ.place 7 ρ),
    L.all.map (fun s => -∑ o, κ.ψ 7 ρ (.inr o) * κ.lin o s) ++ [-∑ o, κ.ψ 7 ρ (.inr o) * κ.plain o 0],
    κ.Lf 7 ρ (Sum.elim (q ·) (t ·)) 0 0⟩
structure Lanes where
  (coin group : ℕ)
  lanes : List Lane
namespace Lanes
/-- The five lanes for coin k and a group, on the view V1. -/
def of (H : Hash) (L : Layout) (far : ℕ) (ρ : Record) (k group : ℕ) (view : Bytes) : Option Lanes :=
  let κ := L.coin (L.formulas far (ρ.q L k) (ρ.t L k))
  (fun x => ⟨k, group, x⟩) <$> (List.range 5).mapM fun l => (words H L view l).map fun w => Lane.of L κ w (ρ.q L k) (ρ.t L k)
variable (y : Lanes) (L : Layout)
/-- The own shares of the differences, with no pad. -/
def shares (slots : List F) : List F := (List.range 5).flatMap fun l => (List.range L.squares).map fun s =>
  y.lanes[l]!.scale[s]! * slots[L.source y.coin s]! - slots[L.spare y.group l y.lanes[l]!.place[s]!]!
/-- The equation of lane l, on the returned differences df. -/
def equation (ρ : Record) (df : List F) (l : ℕ) : Claim :=
  let x := y.lanes[l]!; let d (s : ℕ) := df[l * L.squares + s]!; let w (s : ℕ) := L.weight x.place[s]!
  ⟨(List.range (L.squares + 1)).map (fun s => (L.source y.coin s, x.linear[s]!)) ++
      (List.range L.squares).map (fun s => (L.spare y.group l x.place[s]!, -(2 * w s * d s))) ++ [(L.spare y.group l L.squares, -1)],
    ρ.spare[5 * y.group + l]! - x.constant + ∑ s ∈ Finset.range L.squares, w s * d s ^ 2⟩
def claims (ρ : Record) (df : List F) (lambda link : Four) : List Claim :=
  ((List.range 5).flatMap fun l => (List.range L.squares).map fun s =>
    ⟨[(L.source y.coin s, y.lanes[l]!.scale[s]!), (L.spare y.group l y.lanes[l]!.place[s]!, -1)], df[l * L.squares + s]!⟩) ++
  (List.ofFn fun j : Fin 4 => ⟨[(L.mu (y.coin / L.per) j, 1), (L.plain y.coin, lambda j)], link j⟩) ++
  (List.range 5).map (y.equation L ρ df)
/-- Coin and group lie in the pool, and each of the five lanes has its lengths and places. -/
def Fits : Prop := y.coin < L.coins ∧ y.group < L.groups ∧ y.lanes.length = 5 ∧ ∀ x ∈ y.lanes,
  x.scale.length = L.squares ∧ x.place.length = L.squares ∧ x.linear.length = L.squares + 1 ∧ ∀ i ∈ x.place, i < L.squares
end Lanes

end Refine.GlazeLasting
