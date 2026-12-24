import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Proof.EndPlantDefs
import Shared.Circuit.Base1
open Rime.Constants Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

def dRead (ω : Whole) (s : Slots ρ T) (y : Bytes) : Y ρ T Cn Out :=
  if y.length = 64 then pure (ω.2 (toB64 y)) else if y.length = 1088 then
    (named ω.1 s (toDig y)).elim (deep (.old (.f y))) fun a =>
      if Lat.Good ρ.V a.2.A then deep (.seed (ω, a.2, a.1, toDig y)) >>= fun sd => deep (.coins (ω, a.2, a.1, toDig y)) >>= fun co =>
        (spot a.2 co (pointsOf a.2 (toDig y) (fun k => (sd k).2) (fun k => (sd k).1)) y).elim (deep (.old (.f y)))
          fun k => deep (.own (ω, a.2, a.1, toDig y) k)
      else deep (.old (.f y))
  else deep (.old (.f y))
def dHit (ω : Whole) (s : Slots ρ T) (y : Bytes) : Y ρ T Cn Bool :=
  if y.length = 1088 then (named ω.1 s (toDig y)).elim (pure false) fun a =>
      if Lat.Good ρ.V a.2.A then deep (.seed (ω, a.2, a.1, toDig y)) >>= fun sd => deep (.coins (ω, a.2, a.1, toDig y)) >>= fun co =>
        pure (decide (spot a.2 co (pointsOf a.2 (toDig y) (fun k => (sd k).2) (fun k => (sd k).1)) y ≠ none))
      else pure false
  else pure false
def midSrc (c : Bool) (ω : Whole) : Src ρ T (Deep ρ T) (Deep.Ans Cn) where
  γ h := pure (ω.1 h)
  read := dRead ω
  hit := dHit ω
  u d tk mu := (fun s k => (s k).1) <$> deep (.seed (ω, d, tk, mu))
  offs d tk mu := (fun s k => (s k).2) <$> deep (.seed (ω, d, tk, mu))
  coins d tk mu := deep (.coins (ω, d, tk, mu))
  halt d tk mu l := deep (.coins (ω, d, tk, mu)) >>= fun co => (each ρ.K fun k => deep (.own (ω, d, tk, mu) k)) >>= fun o =>
    sample (each ρ.K fun _ => coin O.φ) >>= fun f' =>
      (if c ∧ l then deep (.fail (ω, d, tk, mu)) else sample (each ρ.K fun _ => coin O.φ)) >>= fun fl =>
        pure (decide (l ∧ ∃ k, if (chalW ω d co o k).isSome then fl k = true else f' k = true))
  sums d tk mu p := deep (.seed (ω, d, tk, mu)) >>= fun sd => each ρ.K fun k => (p k).elim (pure none) fun y =>
    (fun Z => some (value d y.c Z)) <$>
      if c then deep (.zed (ω, d, tk, mu) k (sd k).1 y.c) else sample (d.law O k (sd k).1 y.c)
  opens _ _ := pure ()
  stops := True
def midHost (c : Bool) (x : Call ρ T) (s : Whole × State ρ T) : Y ρ T Cn (x.Reply × Whole × State ρ T) :=
  (fun r => (r.1, (s.1, r.2))) <$> engine O (midSrc O c s.1) x s.2
variable (T) in
def mid (c real guard : Bool) (w : Win) : Game (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) :=
  .on (Deep.law O) (startOf T real guard) (midHost O c) fun o s => close (midSrc O c s.1) w o s.2

variable (g : (z : Deep ρ T) → z.Ans Cn)
def tabsM (ω : Whole) (c : Bool) : Tabs ρ T where
  γ h := ω.1 h
  base y := if y.length = 64 then ω.2 (toB64 y) else g (.old (.f y))
  u d tk mu k := (g (.seed (ω, d, tk, mu)) k).1
  offs d tk mu k := (g (.seed (ω, d, tk, mu)) k).2
  coins d tk mu := g (.coins (ω, d, tk, mu))
  own d tk mu k := g (.own (ω, d, tk, mu) k)
  may d := Lat.Good ρ.V d.A
  plants := True
  stops := True
  halt d tk mu l := (each ρ.K fun _ => coin O.φ).bind fun f' =>
    (if c ∧ l then PMF.pure (g (.fail (ω, d, tk, mu))) else each ρ.K fun _ => coin O.φ).map fun fl =>
      decide (l ∧ ∃ k, if (chalW ω d (g (.coins (ω, d, tk, mu))) (fun k => g (.own (ω, d, tk, mu) k)) k).isSome then
        fl k = true else f' k = true)
  sums d tk mu p := each ρ.K fun k => (p k).elim (pure none) fun y => (fun Z => some (value d y.c Z)) <$>
    if c then PMF.pure (g (.zed (ω, d, tk, mu) k (g (.seed (ω, d, tk, mu)) k).1 y.c))
    else d.law O k (g (.seed (ω, d, tk, mu)) k).1 y.c
end Rime.Mldsa87.Ideal
